//! Bitcoin transaction serialization: strict parsing, the non-witness
//! serialization and txids.

use alloc::vec::Vec;
use sha2::{Digest, Sha256};

use crate::rules::{OutPoint, TxOut, Txid};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxIn {
    pub prevout: OutPoint,
    pub script_sig: Vec<u8>,
    pub sequence: u32,
    pub witness: Vec<Vec<u8>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tx {
    pub version: u32,
    pub inputs: Vec<TxIn>,
    pub outputs: Vec<TxOut>,
    pub locktime: u32,
}

/// Why bytes are not a well-formed serialization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseError {
    Truncated,
    NonMinimalCompactSize,
    TrailingBytes,
    /// A witness marker with flag other than 1, or witness data that is all empty.
    BadWitness,
    /// Witness serialization where only the non-witness form is allowed.
    WitnessNotAllowed,
}

/// A cursor over a byte slice. Every read checks the remaining length.
pub struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    pub fn new(buf: &'a [u8]) -> Self {
        Reader { buf, pos: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }

    pub fn is_empty(&self) -> bool {
        self.remaining() == 0
    }

    pub fn peek(&self, n: usize) -> Option<&'a [u8]> {
        self.buf.get(self.pos..self.pos.checked_add(n)?)
    }

    pub fn take(&mut self, n: usize) -> Result<&'a [u8], ParseError> {
        let s = self.peek(n).ok_or(ParseError::Truncated)?;
        self.pos += n;
        Ok(s)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], ParseError> {
        self.take(N)?.try_into().map_err(|_| ParseError::Truncated)
    }

    pub fn u8(&mut self) -> Result<u8, ParseError> {
        let [b] = self.array()?;
        Ok(b)
    }

    pub fn u32(&mut self) -> Result<u32, ParseError> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    pub fn u64(&mut self) -> Result<u64, ParseError> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    pub fn array32(&mut self) -> Result<[u8; 32], ParseError> {
        self.array()
    }

    /// A minimally encoded CompactSize.
    pub fn compact(&mut self) -> Result<u64, ParseError> {
        let (n, min) = match self.u8()? {
            0xfd => (u16::from_le_bytes([self.u8()?, self.u8()?]) as u64, 0xfd),
            0xfe => (self.u32()? as u64, 0x1_0000),
            0xff => (self.u64()?, 0x1_0000_0000),
            b => return Ok(b as u64),
        };
        if n < min {
            return Err(ParseError::NonMinimalCompactSize);
        }
        Ok(n)
    }

    /// A count of items of at least `min_item` bytes each: a count that could not
    /// fit in the remaining bytes is truncation, so no allocation follows a forged count.
    pub fn count(&mut self, min_item: usize) -> Result<usize, ParseError> {
        let n = self.compact()?;
        if n > (self.remaining() / min_item.max(1)) as u64 {
            return Err(ParseError::Truncated);
        }
        Ok(n as usize)
    }

    /// CompactSize length then that many bytes.
    pub fn var_bytes(&mut self) -> Result<&'a [u8], ParseError> {
        let n = self.compact()?;
        if n > self.remaining() as u64 {
            return Err(ParseError::Truncated);
        }
        self.take(n as usize)
    }
}

pub fn write_compact(out: &mut Vec<u8>, n: u64) {
    if n < 0xfd {
        out.push(n as u8);
    } else if n <= 0xffff {
        out.push(0xfd);
        out.extend_from_slice(&(n as u16).to_le_bytes());
    } else if n <= 0xffff_ffff {
        out.push(0xfe);
        out.extend_from_slice(&(n as u32).to_le_bytes());
    } else {
        out.push(0xff);
        out.extend_from_slice(&n.to_le_bytes());
    }
}

pub fn write_var_bytes(out: &mut Vec<u8>, b: &[u8]) {
    write_compact(out, b.len() as u64);
    out.extend_from_slice(b);
}

pub fn read_txout(r: &mut Reader) -> Result<TxOut, ParseError> {
    let value = r.u64()?;
    let script = r.var_bytes()?.to_vec();
    Ok(TxOut { value, script })
}

pub fn write_txout(out: &mut Vec<u8>, t: &TxOut) {
    out.extend_from_slice(&t.value.to_le_bytes());
    write_var_bytes(out, &t.script);
}

/// Parse exactly one transaction filling all of `bytes`. With `allow_witness`
/// the BIP 144 witness serialization is accepted; without it a marker byte is
/// read as an input count of zero, as BIP 174 requires for the unsigned transaction.
pub fn parse_tx(bytes: &[u8], allow_witness: bool) -> Result<Tx, ParseError> {
    let mut r = Reader::new(bytes);
    let version = r.u32()?;
    let mut segwit = false;
    if allow_witness && r.peek(1) == Some(&[0x00]) {
        r.u8()?;
        if r.u8()? != 0x01 {
            return Err(ParseError::BadWitness);
        }
        segwit = true;
    }
    // An input is at least 41 bytes, an output at least 9.
    let n_in = r.count(41)?;
    let mut inputs = Vec::with_capacity(n_in);
    for _ in 0..n_in {
        let txid = r.array32()?;
        let vout = r.u32()?;
        let script_sig = r.var_bytes()?.to_vec();
        let sequence = r.u32()?;
        inputs.push(TxIn {
            prevout: OutPoint { txid, vout },
            script_sig,
            sequence,
            witness: Vec::new(),
        });
    }
    let n_out = r.count(9)?;
    let mut outputs = Vec::with_capacity(n_out);
    for _ in 0..n_out {
        outputs.push(read_txout(&mut r)?);
    }
    if segwit {
        if inputs.is_empty() {
            return Err(ParseError::BadWitness);
        }
        for i in inputs.iter_mut() {
            let n = r.count(1)?;
            for _ in 0..n {
                i.witness.push(r.var_bytes()?.to_vec());
            }
        }
        // Bitcoin Core rejects a witness serialization whose witnesses are all empty.
        if inputs.iter().all(|i| i.witness.is_empty()) {
            return Err(ParseError::BadWitness);
        }
    }
    let locktime = r.u32()?;
    if !r.is_empty() {
        return Err(ParseError::TrailingBytes);
    }
    Ok(Tx {
        version,
        inputs,
        outputs,
        locktime,
    })
}

impl Tx {
    /// The non-witness serialization, which the txid hashes.
    pub fn serialize_no_witness(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.version.to_le_bytes());
        self.write_inputs_and_outputs(&mut out);
        out.extend_from_slice(&self.locktime.to_le_bytes());
        out
    }

    fn write_inputs_and_outputs(&self, out: &mut Vec<u8>) {
        write_compact(out, self.inputs.len() as u64);
        for i in &self.inputs {
            out.extend_from_slice(&i.prevout.txid);
            out.extend_from_slice(&i.prevout.vout.to_le_bytes());
            write_var_bytes(out, &i.script_sig);
            out.extend_from_slice(&i.sequence.to_le_bytes());
        }
        write_compact(out, self.outputs.len() as u64);
        for o in &self.outputs {
            write_txout(out, o);
        }
    }

    /// The network serialization: BIP 144 witness form when any input has a
    /// witness, otherwise the non-witness form.
    pub fn serialize(&self) -> Vec<u8> {
        if !self.has_witness() {
            return self.serialize_no_witness();
        }
        let mut out = Vec::new();
        out.extend_from_slice(&self.version.to_le_bytes());
        out.extend_from_slice(&[0x00, 0x01]);
        self.write_inputs_and_outputs(&mut out);
        for i in &self.inputs {
            write_compact(&mut out, i.witness.len() as u64);
            for item in &i.witness {
                write_var_bytes(&mut out, item);
            }
        }
        out.extend_from_slice(&self.locktime.to_le_bytes());
        out
    }

    /// The txid in internal byte order (the order outpoints use; displayed reversed).
    pub fn txid(&self) -> Txid {
        sha256d(&self.serialize_no_witness())
    }

    pub fn has_witness(&self) -> bool {
        self.inputs.iter().any(|i| !i.witness.is_empty())
    }
}

pub fn sha256d(b: &[u8]) -> [u8; 32] {
    let once = Sha256::digest(b);
    Sha256::digest(once).into()
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// `write_compact` followed by `Reader::compact` is an exact round-trip for every `u64`
    /// and consumes the entire minimal encoding (1, 3, 5, or 9 bytes).
    #[kani::proof]
    fn compact_write_read_round_trip() {
        let val: u64 = kani::any();
        let mut encoded = Vec::with_capacity(9);
        write_compact(&mut encoded, val);
        let expected_len = if val < 0xfd {
            1
        } else if val <= 0xffff {
            3
        } else if val <= 0xffff_ffff {
            5
        } else {
            9
        };
        assert_eq!(encoded.len(), expected_len);

        let mut r = Reader::new(&encoded);
        assert_eq!(r.compact(), Ok(val));
        assert!(r.is_empty());
    }

    /// Over arbitrary `[u8; 10]` prefix slices, `Reader::compact` accepts iff the consumed
    /// prefix equals `write_compact(val)`, rejecting truncated and non-minimal encodings
    /// without panicking.
    #[kani::proof]
    fn compact_read_accepts_iff_canonical_prefix() {
        let bytes: [u8; 10] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= bytes.len());
        let Some(slice) = bytes.get(..len) else {
            return;
        };

        let mut r = Reader::new(slice);
        match r.compact() {
            Ok(val) => {
                let consumed = slice.len() - r.remaining();
                let mut canonical = Vec::with_capacity(9);
                write_compact(&mut canonical, val);
                assert_eq!(slice.get(..consumed), Some(canonical.as_slice()));
            }
            Err(err) => {
                assert!(matches!(
                    err,
                    ParseError::Truncated | ParseError::NonMinimalCompactSize
                ));
                let candidate: u64 = kani::any();
                let mut canonical = Vec::with_capacity(9);
                write_compact(&mut canonical, candidate);
                if let Some(prefix) = slice.get(..canonical.len()) {
                    assert_ne!(prefix, canonical.as_slice());
                }
            }
        }
    }

    /// `Reader::count(min_item)` never panics (even for `min_item == 0`) and never returns
    /// `Ok(n)` exceeding `remaining / min_item.max(1)`.
    #[kani::proof]
    fn count_never_exceeds_remaining_items() {
        let mut buf = [0u8; 520];
        let prefix: [u8; 10] = kani::any();
        if let Some(head) = buf.get_mut(..10) {
            head.copy_from_slice(&prefix);
        }
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let min_item: usize = kani::any();
        let Some(slice) = buf.get(..len) else {
            return;
        };

        let mut r = Reader::new(slice);
        let initial_remaining = r.remaining();
        match r.count(min_item) {
            Ok(n) => {
                let step = min_item.max(1);
                assert!(n <= r.remaining() / step);
                assert!(n <= initial_remaining / step);
                assert!(n
                    .checked_mul(step)
                    .is_some_and(|needed| needed <= r.remaining()));
            }
            Err(err) => {
                assert!(matches!(
                    err,
                    ParseError::Truncated | ParseError::NonMinimalCompactSize
                ));
            }
        }
    }
}
