//! A segment of the [block archive](crate::archive) without its old signatures.
//!
//! About 98% of a payment is its signature, which a node needs only until it has checked it. A thin
//! segment `thin00000.dat` takes the place of `blk00000.dat`. It holds the same blocks, but in some of
//! them a number of places are left out. Every block keeps the position that it had, so whatever
//! refers to it stays right. [`BlockArchive::thin_out`](crate::archive::BlockArchive::thin_out)
//! writes one.
//!
//! # Format, version 1
//!
//! All integers are little-endian and every checksum is CRC-32C.
//!
//! ```text
//! thin segment = header (84 bytes), entries back to back, directory
//!   0  magic "PQRBTHIN"
//!   8  format version, u32
//!  12  segment number, u32
//!  16  genesis ID of the network, 32 bytes
//!  48  the 8 bytes at 48 in the header of the whole segment: how the segment before it ends
//!  56  length in bytes of the whole segment, u32
//!  60  last checksum in the whole segment, u32
//!  64  length in bytes of every place that is left out, u32
//!  68  number of entries, u32
//!  72  where the directory starts, u64
//!  80  checksum of bytes 0..80
//!
//! entry
//!   0  offset of the block's record in the whole segment, u32
//!   4  length n of the whole block in bytes, u32
//!   8  checksum at the end of that record, u32
//!  12  number c of places left out, u32
//!  16  where each of them starts in the whole block, c times u32, ascending
//!      the rest of the block
//!      checksum of: segment number u32, the length of a place left out u32 (at 64 in the header),
//!                   all bytes of the entry before this
//!
//! directory = for each entry, ascending: offset in the whole segment u32, offset in this file u64
//! ```
//!
//! The directory has no checksum. A damaged one leads to an entry with another offset or to none.

use crate::archive::{corrupt, read_u32, Position, SegmentEnd, MAX_BLOCK_BYTES};
use crate::crc32c::crc32c;
use crate::error::StoreError;
use crate::fs::ArchiveFs;

const FORMAT_VERSION: u32 = 1;
const MAGIC: &[u8; 8] = b"PQRBTHIN";
pub(crate) const HEADER: usize = 84;
const ENTRY_HEAD: usize = 16;
const DIRECTORY_ROW: usize = 12;
const CHECKSUM: usize = 4;
/// The search in the directory reads this many rows in one go at the end.
const ROWS_AT_ONCE: u32 = 256;
/// Entries are collected up to this size before they are written.
const WRITE_BYTES: usize = 1 << 20;

pub(crate) fn name(segment: u32) -> String {
    format!("thin{segment:05}.dat")
}

pub(crate) fn parse_name(file: &str) -> Option<u32> {
    let segment = file.strip_prefix("thin")?.strip_suffix(".dat")?;
    let segment = segment.parse().ok()?;
    (name(segment) == file).then_some(segment)
}

/// What a thin segment says of itself.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Header {
    pub genesis_id: [u8; 32],
    /// The end of the segment before this one.
    pub previous: SegmentEnd,
    /// The end of the whole segment.
    pub end: SegmentEnd,
    cut_bytes: u32,
    entries: u32,
    directory: u64,
}

impl Header {
    fn encode(&self, segment: u32) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        out.extend(FORMAT_VERSION.to_le_bytes());
        out.extend(segment.to_le_bytes());
        out.extend(self.genesis_id);
        for end in [self.previous, self.end] {
            out.extend(end.len.to_le_bytes());
            out.extend(end.checksum.to_le_bytes());
        }
        out.extend(self.cut_bytes.to_le_bytes());
        out.extend(self.entries.to_le_bytes());
        out.extend(self.directory.to_le_bytes());
        out.extend(crc32c(&[&out]).to_le_bytes());
        out
    }

    pub fn read(fs: &impl ArchiveFs, segment: u32) -> Result<Header, StoreError> {
        let at = Position { segment, offset: 0 };
        let file = name(segment);
        let len = fs.len(&file)?;
        let mut bytes = [0; HEADER];
        if len < HEADER as u64 {
            return Err(corrupt(at, "the thin segment's header is cut short"));
        }
        fs.read_at(&file, 0, &mut bytes)?;
        if &bytes[..8] != MAGIC || read_u32(&bytes, 80) != crc32c(&[&bytes[..80]]) {
            return Err(corrupt(at, "the thin segment's header is damaged"));
        }
        let version = read_u32(&bytes, 8);
        if version != FORMAT_VERSION {
            return Err(StoreError::UnsupportedVersion { at, version });
        }
        if read_u32(&bytes, 12) != segment {
            return Err(corrupt(at, "the file holds another segment"));
        }
        let end = |at| SegmentEnd {
            len: read_u32(&bytes, at),
            checksum: read_u32(&bytes, at + 4),
        };
        let header = Header {
            genesis_id: std::array::from_fn(|i| bytes[16 + i]),
            previous: end(48),
            end: end(56),
            cut_bytes: read_u32(&bytes, 64),
            entries: read_u32(&bytes, 68),
            directory: read_u64(&bytes, 72),
        };
        let rows = u64::from(header.entries) * DIRECTORY_ROW as u64;
        if header.directory.checked_add(rows) != Some(len) {
            return Err(corrupt(at, "the thin segment has the wrong length"));
        }
        Ok(header)
    }
}

/// A block of a thin segment. The places left out are zero.
pub(crate) struct Entry {
    pub block: Vec<u8>,
    /// The checksum at the end of its record in the whole segment.
    pub checksum: u32,
    pub is_whole: bool,
}

/// What an entry says before the bytes of its block.
struct Head {
    /// Where the entry starts in the file.
    start: u64,
    bytes: Vec<u8>,
    block_len: usize,
    /// How many of its bytes are here.
    kept: usize,
    cuts: Vec<usize>,
    cut_bytes: usize,
}

impl Head {
    /// Finds the entry of the block whose record was at `at`.
    fn find(fs: &impl ArchiveFs, at: Position) -> Result<Head, StoreError> {
        let file = name(at.segment);
        let header = &Header::read(fs, at.segment)?;
        let place = |row: u32| header.directory + u64::from(row) * DIRECTORY_ROW as u64;
        let (mut low, mut high) = (0, header.entries);
        while high - low > ROWS_AT_ONCE {
            let middle = low + (high - low) / 2;
            let mut offset = [0; 4];
            fs.read_at(&file, place(middle), &mut offset)?;
            match u64::from(read_u32(&offset, 0)) > at.offset {
                true => high = middle,
                false => low = middle,
            }
        }
        let mut rows = vec![0; (high - low) as usize * DIRECTORY_ROW];
        fs.read_at(&file, place(low), &mut rows)?;
        let mut rows = rows.chunks_exact(DIRECTORY_ROW);
        let row = rows.find(|row| u64::from(read_u32(row, 0)) == at.offset);
        let row = row.ok_or(corrupt(at, "no block of the thin segment was here"))?;
        Head::read(fs, header, at, read_u64(row, 4))
    }

    /// The entry at `start` in the file, which must be of the block whose record was at `at`.
    fn read(
        fs: &impl ArchiveFs,
        header: &Header,
        at: Position,
        start: u64,
    ) -> Result<Head, StoreError> {
        let file = name(at.segment);
        let damaged = || corrupt(at, "the block in the thin segment is damaged");
        // What an entry may fill. A damaged length must not ask for more memory than that.
        let left = header.directory.checked_sub(start).ok_or(damaged())?;
        if left < ENTRY_HEAD as u64 {
            return Err(damaged());
        }
        let mut bytes = vec![0; ENTRY_HEAD];
        fs.read_at(&file, start, &mut bytes)?;
        let block_len = read_u32(&bytes, 4) as usize;
        let count = read_u32(&bytes, 12) as usize;
        let cut_bytes = header.cut_bytes as usize;
        let is_possible = u64::from(read_u32(&bytes, 0)) == at.offset
            && block_len <= MAX_BLOCK_BYTES
            && count
                .checked_mul(cut_bytes.max(1))
                .is_some_and(|cut| cut <= block_len);
        if !is_possible || left < (ENTRY_HEAD + 4 * count) as u64 {
            return Err(damaged());
        }
        bytes.resize(ENTRY_HEAD + 4 * count, 0);
        fs.read_at(&file, start + ENTRY_HEAD as u64, &mut bytes[ENTRY_HEAD..])?;
        let cuts = bytes[ENTRY_HEAD..].chunks_exact(4);
        let cuts: Vec<_> = cuts.map(|cut| read_u32(cut, 0) as usize).collect();
        if !fits(&cuts, cut_bytes, block_len) {
            return Err(damaged());
        }
        let kept = block_len - count * cut_bytes;
        if left < (bytes.len() + kept + CHECKSUM) as u64 {
            return Err(damaged());
        }
        Ok(Head {
            start,
            bytes,
            block_len,
            kept,
            cuts,
            cut_bytes,
        })
    }

    /// Where the bytes of the block start in the file.
    fn body(&self) -> u64 {
        self.start + self.bytes.len() as u64
    }
}

/// Whether these places of `cut_bytes` each lie in a block of `block_len` bytes, one after the other.
fn fits(cuts: &[usize], cut_bytes: usize, block_len: usize) -> bool {
    let mut free = 0;
    cuts.iter().all(|&cut| {
        let is_free = cut >= free;
        free = cut.saturating_add(cut_bytes);
        is_free && free <= block_len
    })
}

/// The block whose record was at `at`.
pub(crate) fn read(fs: &impl ArchiveFs, at: Position) -> Result<Entry, StoreError> {
    finish(fs, at, Head::find(fs, at)?)
}

/// Reads the rest of an entry and checks all of it.
fn finish(fs: &impl ArchiveFs, at: Position, head: Head) -> Result<Entry, StoreError> {
    let kept = head.kept;
    let mut rest = vec![0; kept + CHECKSUM];
    fs.read_at(&name(at.segment), head.body(), &mut rest)?;
    let checksum = read_u32(&rest, kept);
    rest.truncate(kept);
    if checksum != entry_checksum(at.segment, head.cut_bytes as u32, &[&head.bytes, &rest]) {
        return Err(corrupt(at, "the block in the thin segment is damaged"));
    }
    let mut block = Vec::with_capacity(head.block_len);
    let mut kept = &rest[..];
    for &cut in &head.cuts {
        let (before, after) = kept.split_at(cut - block.len());
        block.extend_from_slice(before);
        block.resize(block.len() + head.cut_bytes, 0);
        kept = after;
    }
    block.extend_from_slice(kept);
    Ok(Entry {
        block,
        checksum: read_u32(&head.bytes, 8),
        is_whole: head.cuts.is_empty(),
    })
}

/// `entry` is all its bytes before the checksum.
fn entry_checksum(segment: u32, cut_bytes: u32, entry: &[&[u8]]) -> u32 {
    let (segment, cut_bytes) = (segment.to_le_bytes(), cut_bytes.to_le_bytes());
    let mut parts = vec![&segment[..], &cut_bytes];
    parts.extend(entry);
    crc32c(&parts)
}

/// Reads all blocks of a thin segment in their order, without a search for each.
pub(crate) struct InOrder {
    segment: u32,
    header: Header,
    directory: Vec<u8>,
    next: usize,
}

impl InOrder {
    pub fn open(fs: &impl ArchiveFs, segment: u32) -> Result<InOrder, StoreError> {
        let header = Header::read(fs, segment)?;
        // `Header::read` compared this with the length of the file.
        let mut directory = vec![0; header.entries as usize * DIRECTORY_ROW];
        fs.read_at(&name(segment), header.directory, &mut directory)?;
        Ok(InOrder {
            segment,
            header,
            directory,
            next: 0,
        })
    }

    pub fn header(&self) -> &Header {
        &self.header
    }

    /// The next block and where its record was, or `None` after the last one.
    pub fn next(&mut self, fs: &impl ArchiveFs) -> Result<Option<(Position, Entry)>, StoreError> {
        let Some(row) = self.directory.chunks_exact(DIRECTORY_ROW).nth(self.next) else {
            return Ok(None);
        };
        self.next += 1;
        let at = Position {
            segment: self.segment,
            offset: read_u32(row, 0).into(),
        };
        let head = Head::read(fs, &self.header, at, read_u64(row, 4))?;
        Ok(Some((at, finish(fs, at, head)?)))
    }
}

/// Fills `part` with the bytes of the block from `offset` on. Fails if any of them was left out.
/// [`read`] must have checked the block.
pub(crate) fn read_part(
    fs: &impl ArchiveFs,
    at: Position,
    offset: u64,
    part: &mut [u8],
) -> Result<(), StoreError> {
    let head = Head::find(fs, at)?;
    let gone = || corrupt(at, "the signatures of this block are not kept");
    let from = usize::try_from(offset).map_err(|_| gone())?;
    let to = from
        .checked_add(part.len())
        .filter(|to| *to <= head.block_len);
    let to = to.ok_or(corrupt(at, "the block is shorter than that"))?;
    let before = head.cuts.iter().take_while(|&&cut| cut < from).count();
    // The place left out before this part must end before it, and the next one start after it.
    let is_free = match before.checked_sub(1).map(|last| head.cuts[last]) {
        Some(cut) => cut + head.cut_bytes <= from,
        None => true,
    };
    if !is_free || head.cuts.get(before).is_some_and(|&cut| cut < to) {
        return Err(gone());
    }
    let place = head.body() + (from - before * head.cut_bytes) as u64;
    Ok(fs.read_at(&name(at.segment), place, part)?)
}

/// Writes a thin segment. Nothing in it is durable before [`Writer::finish`] returns.
pub(crate) struct Writer {
    segment: u32,
    cut_bytes: u32,
    /// Where `waiting` goes in the file.
    end: u64,
    waiting: Vec<u8>,
    directory: Vec<u8>,
    entries: u32,
}

impl Writer {
    /// Starts anew if an earlier try left something.
    pub fn create(
        fs: &mut impl ArchiveFs,
        segment: u32,
        cut_bytes: u32,
    ) -> Result<Writer, StoreError> {
        let file = name(segment);
        if fs.list()?.contains(&file) {
            fs.set_len(&file, 0)?;
        } else {
            fs.create(&file)?;
        }
        Ok(Writer {
            segment,
            cut_bytes,
            end: HEADER as u64,
            waiting: Vec::new(),
            directory: Vec::new(),
            entries: 0,
        })
    }

    /// Adds the block whose record is at `offset` in the whole segment and ends with `checksum`.
    /// `cuts` says where the places to leave out start.
    pub fn add(
        &mut self,
        fs: &mut impl ArchiveFs,
        offset: u32,
        checksum: u32,
        block: &[u8],
        cuts: &[u32],
    ) -> Result<(), StoreError> {
        let cut_bytes = self.cut_bytes as usize;
        let places: Vec<_> = cuts.iter().map(|&cut| cut as usize).collect();
        if !fits(&places, cut_bytes, block.len()) {
            let at = Position {
                segment: self.segment,
                offset: offset.into(),
            };
            return Err(corrupt(at, "the signatures are not where the rules say"));
        }
        let place = self.end + self.waiting.len() as u64;
        self.directory.extend(offset.to_le_bytes());
        self.directory.extend(place.to_le_bytes());
        self.entries += 1;

        let start = self.waiting.len();
        for number in [offset, block.len() as u32, checksum, cuts.len() as u32] {
            self.waiting.extend(number.to_le_bytes());
        }
        self.waiting
            .extend(cuts.iter().flat_map(|cut| cut.to_le_bytes()));
        let mut from = 0;
        for cut in places {
            self.waiting.extend_from_slice(&block[from..cut]);
            from = cut + cut_bytes;
        }
        self.waiting.extend_from_slice(&block[from..]);
        let checksum = entry_checksum(self.segment, self.cut_bytes, &[&self.waiting[start..]]);
        self.waiting.extend(checksum.to_le_bytes());
        if self.waiting.len() >= WRITE_BYTES {
            self.flush(fs)?;
        }
        Ok(())
    }

    fn flush(&mut self, fs: &mut impl ArchiveFs) -> Result<(), StoreError> {
        fs.write_at(&name(self.segment), self.end, &self.waiting)?;
        self.end += self.waiting.len() as u64;
        self.waiting.clear();
        Ok(())
    }

    /// Writes the rest and makes the file and its name durable.
    pub fn finish(
        mut self,
        fs: &mut impl ArchiveFs,
        genesis_id: [u8; 32],
        previous: SegmentEnd,
        end: SegmentEnd,
    ) -> Result<(), StoreError> {
        let header = Header {
            genesis_id,
            previous,
            end,
            cut_bytes: self.cut_bytes,
            entries: self.entries,
            directory: self.end + self.waiting.len() as u64,
        };
        let directory = std::mem::take(&mut self.directory);
        self.waiting.extend(directory);
        self.flush(fs)?;
        let file = name(self.segment);
        fs.write_at(&file, 0, &header.encode(self.segment))?;
        fs.sync_file(&file)?;
        Ok(fs.sync_dir()?)
    }
}

fn read_u64(bytes: &[u8], at: usize) -> u64 {
    u64::from(read_u32(bytes, at)) | u64::from(read_u32(bytes, at + 4)) << 32
}
