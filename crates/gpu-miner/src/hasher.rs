//! What the engine needs of a card, and the checks of its answers.

use core_types::block::pow_hash;
use core_types::codec::{BlockHeader, Wire, HEADER_BYTES};
use core_types::u256::U256;
use node::rules::{blake3, sha3};

pub type Header = [u8; HEADER_BYTES];

/// Something that searches. The engine calls it from one thread only.
pub trait Hasher {
    /// All counters among the `count` from `first` whose hash meets the target, in their order. The
    /// counter is written into the last 8 bytes of the nonce.
    fn search(
        &mut self,
        header: &Header,
        target: &[u8; 32],
        first: u64,
        count: u32,
    ) -> Result<Vec<u64>, String>;

    /// Compares it with the CPU. The engine calls this once, before the first search.
    fn check(&mut self) -> Result<(), String>;
}

impl Hasher for pow_gpu::Miner {
    fn search(
        &mut self,
        header: &Header,
        target: &[u8; 32],
        first: u64,
        count: u32,
    ) -> Result<Vec<u64>, String> {
        pow_gpu::Miner::search(self, header, target, first, count).map_err(|e| e.to_string())
    }

    fn check(&mut self) -> Result<(), String> {
        let checked = pow_gpu::self_check(self);
        checked.map(|_| ()).map_err(|e| e.to_string())
    }
}

/// The nonce that a counter stands for in this header.
pub fn nonce_at(header: &Header, counter: u64) -> [u8; 32] {
    let mut nonce = [0; 32];
    nonce.copy_from_slice(&header[..32]);
    nonce[24..].copy_from_slice(&counter.to_le_bytes());
    nonce
}

/// The hash as the node computes it, with the same code. `None` if the header does not decode.
pub fn hash_at(header: &Header, counter: u64) -> Option<U256> {
    let mut decoded = BlockHeader::decode(header).ok()?;
    decoded.nonce = nonce_at(header, counter);
    Some(U256::from_be_bytes(&pow_hash(&sha3, &blake3, &decoded)))
}

/// Hashes in one [`probe`].
pub const PROBE: u32 = 4096;

/// About one hash in 16 meets this.
const PROBE_TARGET: [u8; 32] = {
    let mut target = [0xff; 32];
    target[0] = 0x0f;
    target
};

/// Compares one short search with the CPU. A card that stops finding hashes gives no other sign: real
/// targets are met so rarely that finding nothing looks normal.
pub fn probe(hasher: &mut dyn Hasher, header: &Header, first: u64) -> Result<(), String> {
    let found = hasher.search(header, &PROBE_TARGET, first, PROBE)?;
    let goal = U256::from_be_bytes(&PROBE_TARGET);
    let counters = (0..u64::from(PROBE)).map(|i| first.wrapping_add(i));
    let good = counters.filter(|at| hash_at(header, *at).is_some_and(|hash| hash <= goal));
    if good.eq(found.iter().copied()) {
        return Ok(());
    }
    Err("the card's answers differ from the CPU's. Lower its clock, or do not mine with it".into())
}
