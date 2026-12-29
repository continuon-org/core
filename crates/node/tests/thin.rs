//! Archive segments without their old signatures, under power cuts, I/O errors and damage (#86).

mod common;

use common::{Cut, Fault, SimDisk, Skip, CUTS};
use node::archive::{BlockArchive, Position, Record, RecordMark};
use node::error::StoreError;
use node::fs::{ArchiveFs, DirFs};
use std::io;

const GENESIS_ID: [u8; 32] = [7; 32];
/// The blocks fill three segments of two, two and one.
const SEGMENT_BYTES: u64 = 200;
/// Length of what is left out here. A real signature has 7,856 bytes.
const CUT: u32 = 10;

fn open(disk: &SimDisk, durable: Option<RecordMark>) -> Result<BlockArchive<SimDisk>, StoreError> {
    BlockArchive::open(disk.clone(), GENESIS_ID, SEGMENT_BYTES, durable)
}

/// Five blocks with the places to leave out: none, one in the middle, two at the start with nothing
/// between them, one at the end, and none.
fn blocks() -> [(Vec<u8>, Vec<u32>); 5] {
    [
        (40, vec![]),
        (50, vec![20]),
        (45, vec![0, 10]),
        (30, vec![20]),
        (60, vec![]),
    ]
    .map(|(len, cuts)| ((1..=len).collect(), cuts))
}

/// The block as it must be read when its places are left out.
fn without(block: &[u8], cuts: &[u32]) -> Vec<u8> {
    let is_cut = |i: usize| cuts.iter().any(|&c| (c..c + CUT).contains(&(i as u32)));
    let bytes = block.iter().enumerate();
    bytes.map(|(i, &b)| if is_cut(i) { 0 } else { b }).collect()
}

/// An archive of all blocks and their marks.
fn whole(disk: &SimDisk) -> Vec<RecordMark> {
    let mut archive = open(disk, None).unwrap();
    let marks: Vec<_> = blocks()
        .iter()
        .map(|(block, _)| archive.append(block).unwrap())
        .collect();
    let segments: Vec<_> = marks.iter().map(|mark| mark.start.segment).collect();
    assert_eq!(segments, [0, 0, 1, 1, 2]);
    marks
}

/// Makes the first two segments thin, one after the other, as far as the disk allows.
fn thin_out(disk: &SimDisk, marks: &[RecordMark]) -> Result<(), StoreError> {
    let mut archive = open(disk, marks.last().copied())?;
    while let Some(segment) = archive.first_whole(2) {
        archive.thin_out(segment, CUT, |record| {
            let which = marks.iter().position(|mark| *mark == record.mark).unwrap();
            assert_eq!(record.block, blocks()[which].0);
            Ok(blocks()[which].1.clone())
        })?;
    }
    Ok(())
}

fn thinned() -> (SimDisk, Vec<RecordMark>) {
    let disk = SimDisk::new(Fault::Never);
    let marks = whole(&disk);
    thin_out(&disk, &marks).unwrap();
    (disk, marks)
}

/// Every block must be there with its old mark, whole or without what may go. Returns how many blocks
/// lack something.
fn check(archive: &BlockArchive<impl ArchiveFs>, marks: &[RecordMark]) -> Result<usize, String> {
    let (mut at, mut thin) = (Position::START, 0);
    for ((block, cuts), mark) in blocks().iter().zip(marks) {
        let record = archive.read(at).map_err(|e| e.to_string())?;
        let record = record.ok_or(format!("the archive ends at {at}"))?;
        let expected = match record.is_whole {
            true => block.clone(),
            false => without(block, cuts),
        };
        if (record.mark, &record.block) != (*mark, &expected) {
            return Err(format!("another block at {at}"));
        }
        thin += usize::from(!record.is_whole);
        at = mark.end;
    }
    match archive.read(at) {
        Ok(None) => Ok(thin),
        other => Err(format!("after the end: {:?}", other.map(|_| ()))),
    }
}

/// The disk after an interruption: nothing is lost, and the work can be finished.
fn check_recovery(disk: &SimDisk, marks: &[RecordMark]) -> Result<(), String> {
    for durable in [None, marks.last().copied()] {
        let disk = disk.after_kill(Fault::Never);
        let archive = open(&disk, durable).map_err(|e| format!("open: {e}"))?;
        check(&archive, marks)?;
        drop(archive);
        thin_out(&disk, marks).map_err(|e| format!("again: {e}"))?;
        let mut archive = open(&disk, durable).map_err(|e| format!("reopen: {e}"))?;
        if check(&archive, marks)? != 3 {
            return Err("not all places are gone".into());
        }
        let names: Vec<_> = disk.contents().into_keys().collect();
        if names != ["blk00002.dat", "thin00000.dat", "thin00001.dat"] {
            return Err(format!("files {names:?}"));
        }
        archive.append(&[9]).map_err(|e| format!("append: {e}"))?;
    }
    Ok(())
}

fn cut_power_everywhere(skip: Skip) -> Result<usize, String> {
    let start = SimDisk::skipping(skip, Fault::Never);
    let marks = whole(&start);
    // Whatever a skipped sync left open is not what this tests.
    let start = start.after_power_cut(Cut::Everything, true, Fault::Never);
    for at in 0.. {
        let disk = start.after_kill(Fault::PowerOff(at));
        let done = thin_out(&disk, &marks).is_ok();
        let places = |e| format!("operation {at}: {e}");
        check_recovery(&disk, &marks).map_err(places)?;
        for cut in CUTS {
            for keep_names in [false, true] {
                let after = disk.after_power_cut(cut, keep_names, Fault::Never);
                check_recovery(&after, &marks).map_err(places)?;
            }
        }
        if done {
            return Ok(at);
        }
    }
    unreachable!()
}

#[test]
fn survives_a_power_cut_at_every_operation() {
    let operations = cut_power_everywhere(Skip::Nothing).unwrap();
    // For each of the two segments: create, blocks, header, two syncs, remove. Opening syncs too.
    assert!(operations >= 12, "{operations}");
}

/// Without these the test above could pass because the simulated disk is too kind.
#[test]
fn power_cut_test_notices_missing_syncs() {
    for skip in [Skip::FileSyncs, Skip::DirSyncs] {
        assert!(cut_power_everywhere(skip).is_err(), "{skip:?}");
    }
}

/// An error leaves the open archive whole too, and the next try works.
#[test]
fn an_io_error_at_every_operation_loses_nothing() {
    let start = SimDisk::new(Fault::Never);
    let marks = whole(&start);
    let mut failed = 0;
    for at in 0.. {
        let disk = start.after_kill(Fault::Never);
        let mut archive = open(&disk, None).unwrap();
        let before = disk.changes_made();
        drop(archive);
        let disk = start.after_kill(Fault::Once(before + at));
        archive = open(&disk, None).unwrap();
        let cuts = [vec![], vec![20]];
        let thin = |archive: &mut BlockArchive<SimDisk>| {
            let mut cuts = cuts.iter().cloned();
            archive.thin_out(0, CUT, |_| Ok(cuts.next().unwrap()))
        };
        let result = thin(&mut archive);
        check(&archive, &marks).unwrap();
        check_recovery(&disk, &marks).unwrap();
        if result.is_ok() {
            break;
        }
        failed += 1;
        // If only the removal of the whole file failed, the thin one is in use already.
        if archive.first_whole(2) == Some(0) {
            thin(&mut archive).unwrap();
        }
        assert_eq!(check(&archive, &marks), Ok(1));
        archive.append(&[9]).unwrap();
    }
    assert!(failed >= 6, "{failed}");
}

/// Bytes worked out from the format description by a separate Python script, which has its own
/// bit-by-bit CRC-32C.
#[test]
fn format_matches_fixed_bytes() {
    let expected = concat!(
        "505152425448494e01000000010000000707070707070707070707070707070707070707",
        "070707070707070707070707be000000862c4c73af00000023c88ee00a00000002000000",
        "b500000000000000944ab8803c0000002d0000005be753e102000000000000000a000000",
        "15161718191a1b1c1d1e1f202122232425262728292a2b2c2dabbff3eb7d0000001e0000",
        "0023c88ee001000000140000000102030405060708090a0b0c0d0e0f10111213143b369d",
        "623c00000054000000000000007d0000008900000000000000",
    );
    let bytes: Vec<_> = (0..expected.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&expected[i..i + 2], 16).unwrap())
        .collect();
    let (disk, _) = thinned();
    assert_eq!(disk.contents()["thin00001.dat"], bytes);
}

/// Damages every byte of the thin files in turn. Reading everything must notice it, and must never
/// give a wrong block.
#[test]
fn reports_every_damaged_byte() {
    let (disk, marks) = thinned();
    let files = disk.contents();
    let mut reads = 0;
    for name in ["thin00000.dat", "thin00001.dat"] {
        for offset in 0..files[name].len() {
            for flip in [0x01, 0x80, 0xff] {
                let mut damaged = files.clone();
                damaged.get_mut(name).unwrap()[offset] ^= flip;
                let files: Vec<_> = damaged.iter().map(|(n, b)| (n.as_str(), &b[..])).collect();
                let archive = open(&SimDisk::holding(&files), marks.last().copied());
                let read = archive.map(|archive| {
                    marks.iter().try_for_each(|mark| {
                        let record = archive.read(mark.start)?.unwrap();
                        let which = marks.iter().position(|m| m == mark).unwrap();
                        let (block, cuts) = &blocks()[which];
                        assert_eq!(record.block, without(block, cuts), "{name} {offset}");
                        // Walking to the next segment checks how it is linked to this one.
                        archive.read(mark.end).map(|_| ())
                    })
                });
                let error = read.and_then(|read| read).expect_err(name);
                let is_known = matches!(
                    error,
                    StoreError::Corrupt { .. }
                        | StoreError::UnsupportedVersion { .. }
                        | StoreError::WrongNetwork { .. }
                );
                assert!(is_known, "{name} {offset}: {error}");
                reads += 1;
            }
        }
    }
    assert!(reads > 1000, "{reads}");
}

/// Rows of the directory that name each other's place lead to an error, not to the other block.
#[test]
fn reports_a_place_that_holds_another_block() {
    let (disk, marks) = thinned();
    let mut files = disk.contents();
    let file = files.get_mut("thin00000.dat").unwrap();
    // Two rows of 12 bytes at the end, each with the place in its last 8 bytes.
    let rows = file.len() - 24;
    for i in 4..12 {
        file.swap(rows + i, rows + 12 + i);
    }
    let files: Vec<_> = files.iter().map(|(n, b)| (n.as_str(), &b[..])).collect();
    let archive = open(&SimDisk::holding(&files), marks.last().copied()).unwrap();
    for mark in &marks[..2] {
        let read = archive.read(mark.start);
        assert!(matches!(read, Err(StoreError::Corrupt { .. })));
    }
}

/// An earlier try can have left more than the new one writes, because fewer signatures went then.
#[test]
fn replaces_a_longer_file_of_an_earlier_try() {
    let disk = SimDisk::new(Fault::Never);
    let marks = whole(&disk);
    let mut files = disk.contents();
    files.insert("thin00000.dat".into(), vec![0xee; 1_000]);
    let files: Vec<_> = files.iter().map(|(n, b)| (n.as_str(), &b[..])).collect();
    check_recovery(&SimDisk::holding(&files), &marks).unwrap();
}

/// A cut file is damaged too, wherever it ends.
#[test]
fn reports_a_file_cut_short() {
    let (disk, marks) = thinned();
    let files = disk.contents();
    for len in 0..files["thin00001.dat"].len() {
        let mut short = files.clone();
        short.get_mut("thin00001.dat").unwrap().truncate(len);
        let files: Vec<_> = short.iter().map(|(n, b)| (n.as_str(), &b[..])).collect();
        let archive = open(&SimDisk::holding(&files), marks.last().copied());
        let checked = archive.map_err(|e| e.to_string());
        let error = checked.and_then(|a| check(&a, &marks)).unwrap_err();
        assert!(error.contains("thin segment"), "{len}: {error}");
    }
}

/// What is left can be read in parts, and nothing else.
#[test]
fn reads_parts_of_what_is_left() {
    let (disk, marks) = thinned();
    let archive = open(&disk, None).unwrap();
    for ((block, cuts), mark) in blocks().iter().zip(marks) {
        for from in 0..=block.len() {
            for to in from..=block.len() + 1 {
                let mut part = vec![0xee; to - from];
                let read = archive.read_part(mark.start, from as u64, &mut part);
                let is_left = |i: usize| !cuts.iter().any(|&c| (c..c + CUT).contains(&(i as u32)));
                let is_whole_segment = mark.start.segment == 2;
                if to > block.len() {
                    // A whole record does not know this. Its caller asks for the length first.
                    assert!(read.is_err() || is_whole_segment, "{from}..{to}");
                } else if (from..to).all(is_left) {
                    if from < to {
                        read.unwrap();
                    }
                    assert!(from == to || part == block[from..to], "{from}..{to}");
                } else {
                    assert!(read.is_err(), "{from}..{to}");
                }
            }
        }
    }
}

/// A disk that stores one byte of the thin file wrongly and reports no error.
struct BadByte(SimDisk, u64);

impl ArchiveFs for BadByte {
    fn list(&self) -> io::Result<Vec<String>> {
        self.0.list()
    }
    fn len(&self, name: &str) -> io::Result<u64> {
        ArchiveFs::len(&self.0, name)
    }
    fn read_at(&self, name: &str, offset: u64, buf: &mut [u8]) -> io::Result<()> {
        self.0.read_at(name, offset, buf)
    }
    fn create(&mut self, name: &str) -> io::Result<()> {
        self.0.create(name)
    }
    fn write_at(&mut self, name: &str, offset: u64, data: &[u8]) -> io::Result<()> {
        let mut data = data.to_vec();
        let bad = self.1.checked_sub(offset).map(|at| at as usize);
        if let Some(byte) = bad.and_then(|at| data.get_mut(at)) {
            *byte ^= u8::from(name.starts_with("thin"));
        }
        self.0.write_at(name, offset, &data)
    }
    fn set_len(&mut self, name: &str, len: u64) -> io::Result<()> {
        ArchiveFs::set_len(&mut self.0, name, len)
    }
    fn remove(&mut self, name: &str) -> io::Result<()> {
        ArchiveFs::remove(&mut self.0, name)
    }
    fn sync_file(&mut self, name: &str) -> io::Result<()> {
        self.0.sync_file(name)
    }
    fn sync_dir(&mut self) -> io::Result<()> {
        self.0.sync_dir()
    }
}

/// The whole file is the only good copy then, so it must stay.
#[test]
fn keeps_the_whole_file_if_the_thin_one_was_stored_wrongly() {
    let (good, _) = thinned();
    for bad in 0..good.contents()["thin00000.dat"].len() as u64 {
        let disk = SimDisk::new(Fault::Never);
        let marks = whole(&disk);
        let before = disk.contents();
        let fs = BadByte(disk.clone(), bad);
        let mut archive = BlockArchive::open(fs, GENESIS_ID, SEGMENT_BYTES, None).unwrap();
        let cuts = |record: &Record| {
            let which = marks.iter().position(|mark| *mark == record.mark).unwrap();
            Ok(blocks()[which].1.clone())
        };
        assert!(archive.thin_out(0, CUT, cuts).is_err(), "byte {bad}");
        assert_eq!(check(&archive, &marks), Ok(0), "byte {bad}");
        assert_eq!(disk.contents(), before, "byte {bad}");
    }
}

/// The length of a place left out stands only in the header, and each block's checksum covers it.
#[test]
fn reports_another_length_of_the_places_left_out() {
    let (disk, marks) = thinned();
    for length in (0..60).filter(|&length| length != CUT) {
        let mut files = disk.contents();
        let file = files.get_mut("thin00000.dat").unwrap();
        file[64..68].copy_from_slice(&length.to_le_bytes());
        let checksum = crc32c(&file[..80]);
        file[80..84].copy_from_slice(&checksum.to_le_bytes());
        let files: Vec<_> = files.iter().map(|(n, b)| (n.as_str(), &b[..])).collect();
        let archive = open(&SimDisk::holding(&files), marks.last().copied()).unwrap();
        for mark in &marks[..2] {
            let read = archive.read(mark.start);
            assert!(matches!(read, Err(StoreError::Corrupt { .. })), "{length}");
        }
    }
}

/// CRC-32C bit by bit, not the program's own.
fn crc32c(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(u32::MAX, |crc, &byte| {
        (0..8).fold(crc ^ u32::from(byte), |crc, _| {
            (crc >> 1) ^ (0x82f6_3b78 * (crc & 1))
        })
    })
}

#[test]
fn refuses_what_cannot_be_left_out() {
    let disk = SimDisk::new(Fault::Never);
    let marks = whole(&disk);
    let mut archive = open(&disk, None).unwrap();
    // The first block has 40 bytes.
    for cuts in [vec![31], vec![5, 14], vec![9, 5], vec![u32::MAX]] {
        let error = archive.thin_out(0, CUT, |_| Ok(cuts.clone())).unwrap_err();
        assert!(matches!(error, StoreError::Corrupt { .. }), "{error}");
    }
    // The last segment is still being written, and there is none after it.
    for segment in [2, 3] {
        assert!(archive.thin_out(segment, CUT, |_| Ok(vec![])).is_err());
    }
    assert_eq!(check(&archive, &marks), Ok(0));
    archive.thin_out(0, CUT, |_| Ok(vec![])).unwrap();
    assert!(archive.thin_out(0, CUT, |_| Ok(vec![])).is_err());
    assert_eq!(archive.first_whole(9), Some(1));
    assert_eq!(archive.first_whole(1), None);
    assert_eq!(check(&archive, &marks), Ok(0));
}

/// Thin segments are linked to their neighbours like whole ones, and a mark still names one record.
#[test]
fn refuses_a_segment_or_a_mark_that_does_not_belong() {
    let (disk, marks) = thinned();
    let files = disk.contents();
    let refuses = |files: &[(&str, &[u8])]| {
        let archive = open(&SimDisk::holding(files), marks.last().copied());
        archive.is_err() || check(&archive.unwrap(), &marks).is_err()
    };

    // The other segment's file, one that is missing, and thin ones only.
    let [first, second, last] =
        ["thin00000.dat", "thin00001.dat", "blk00002.dat"].map(|name| &files[name][..]);
    assert!(refuses(&[
        ("thin00000.dat", first),
        ("thin00001.dat", first),
        ("blk00002.dat", last),
    ]));
    assert!(refuses(&[
        ("thin00001.dat", second),
        ("blk00002.dat", last)
    ]));
    assert!(refuses(&[
        ("thin00000.dat", first),
        ("thin00001.dat", second)
    ]));

    // The same blocks after another first one.
    let other = SimDisk::new(Fault::Never);
    let mut archive = open(&other, None).unwrap();
    archive.append(&[8; 40]).unwrap();
    for (block, _) in &blocks()[1..] {
        archive.append(block).unwrap();
    }
    let files: [(&str, &[u8]); 3] = [
        ("blk00000.dat", &other.contents()["blk00000.dat"]),
        ("thin00001.dat", second),
        ("blk00002.dat", last),
    ];
    assert!(open(&SimDisk::holding(&files), None).is_err());

    // An older mark in a thin segment.
    assert!(open(&disk, Some(marks[1])).is_ok());
    for wrong in [
        RecordMark {
            checksum: marks[1].checksum ^ 1,
            ..marks[1]
        },
        RecordMark {
            start: marks[0].start,
            ..marks[1]
        },
        RecordMark {
            end: marks[2].end,
            ..marks[1]
        },
    ] {
        assert!(open(&disk, Some(wrong)).is_err());
    }
}

#[test]
fn works_on_a_real_directory() {
    let dir = std::env::temp_dir().join(format!("node-thin-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let open =
        || BlockArchive::open(DirFs::open(&dir).unwrap(), GENESIS_ID, 100_000, None).unwrap();
    // More blocks in a segment than the directory search reads in one go.
    let mut archive = open();
    let marks: Vec<_> = (0..6_000u32)
        .map(|i| archive.append(&[i.to_le_bytes(); 6].concat()).unwrap())
        .collect();
    let segments = marks.last().unwrap().start.segment;
    assert!(segments >= 2);
    while let Some(segment) = archive.first_whole(u32::MAX) {
        archive.thin_out(segment, 10, |_| Ok(vec![8])).unwrap();
    }
    drop(archive);
    let mut archive = open();
    for (i, mark) in (0u32..).zip(&marks) {
        let record = archive.read(mark.start).unwrap().unwrap();
        let mut block = [i.to_le_bytes(); 6].concat();
        if mark.start.segment < segments {
            block[8..18].fill(0);
        }
        assert_eq!((record.mark, record.block), (*mark, block));
    }
    archive.append(b"more").unwrap();
    assert!(!dir.join("blk00000.dat").exists());
    drop(archive);
    std::fs::remove_dir_all(&dir).unwrap();
}
