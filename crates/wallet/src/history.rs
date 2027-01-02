//! What a scan has read so far (`docs/wallet-format.md` §8), so that the next one can go on from
//! there. It holds no secret key.
//!
//! It is what the blocks up to one height say about a number of keys on each branch, and nothing
//! else. What the wallet owns is worked out from that each time, for the gap that is asked for.

use crate::file::Wallet;
use crate::keys::{Branch, KeyPath};
use crate::scan::{Coin, Found, Unused, GAP};
use crate::tagged_sha3;
use core_types::codec::{
    block_id, txid, BaseTx, Block, CodecError, OutPoint, Reader, SchemeId, Spendable, Transaction,
    TxOut, Wire,
};
use core_types::Hash32;
use shake::digest::{ExtendableOutput, Update, XofReader};
use shake::Shake256;
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::panic::resume_unwind;

/// The last blocks whose IDs are kept. If all of them are replaced, the next scan starts again.
const KEPT_IDS: usize = 100;

const BRANCHES: [(SchemeId, Branch); 4] = [
    (SchemeId::Shake128s, Branch::Receive),
    (SchemeId::Shake128s, Branch::Change),
    (SchemeId::Sha2_128s, Branch::Receive),
    (SchemeId::Sha2_128s, Branch::Change),
];

fn number(path: &KeyPath) -> usize {
    let same = |branch: &(SchemeId, Branch)| *branch == (path.scheme, path.branch);
    BRANCHES.iter().position(same).unwrap_or_default()
}

/// The keys that are looked for: the first ones of each branch.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Keys {
    digests: [Vec<Hash32>; 4],
    paths: HashMap<Hash32, KeyPath>,
}

impl Keys {
    fn push(&mut self, branch: usize, digest: Hash32) {
        let (scheme, half) = BRANCHES[branch];
        // An index has 32 bits, so there are never more keys than that.
        let index = self.digests[branch].len() as u32;
        let path = KeyPath {
            scheme,
            branch: half,
            index,
        };
        self.digests[branch].push(digest);
        self.paths.insert(digest, path);
    }

    /// Makes keys until each branch has `gap` of them after the first `used`. Returns whether some
    /// were missing. Then it makes more than needed, because new keys have to be looked for in the
    /// whole chain, and that should be rare.
    fn cover(
        &mut self,
        used: [u32; 4],
        gap: u32,
        digest: &(impl Fn(&KeyPath) -> Hash32 + Sync),
    ) -> bool {
        let mut paths = Vec::new();
        for (branch, used) in used.into_iter().enumerate() {
            let have = self.digests[branch].len() as u32;
            let need = used.saturating_add(gap);
            if have < need {
                let (scheme, half) = BRANCHES[branch];
                let end = need.saturating_add(used.max(GAP));
                paths.extend((have..end).map(|index| KeyPath {
                    scheme,
                    branch: half,
                    index,
                }));
            }
        }
        // Most blocks need no new key, and starting threads for nothing takes longer than the block.
        if paths.is_empty() {
            return false;
        }
        for (path, digest) in paths.iter().zip(derive(&paths, digest)) {
            self.push(number(path), digest);
        }
        true
    }
}

/// The locking digests of these keys, made on all cores.
fn derive(paths: &[KeyPath], digest: &(impl Fn(&KeyPath) -> Hash32 + Sync)) -> Vec<Hash32> {
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut done: Vec<(usize, Hash32)> = std::thread::scope(|scope| {
        let thread = |first| {
            // Keys of one scheme take several times longer, so each thread gets some of both.
            let share = paths.iter().enumerate().skip(first).step_by(cores);
            scope.spawn(move || {
                share
                    .map(|(at, path)| (at, digest(path)))
                    .collect::<Vec<_>>()
            })
        };
        let threads: Vec<_> = (0..cores).map(thread).collect();
        // Going on after a panic would leave out keys.
        let done = threads.into_iter().map(|thread| thread.join());
        let done = done.map(|keys| keys.unwrap_or_else(|panic| resume_unwind(panic)));
        done.flatten().collect()
    });
    done.sort_by_key(|(at, _)| *at);
    done.into_iter().map(|(_, digest)| digest).collect()
}

/// An output to one of the keys, and the height of the block that spends it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Output {
    coin: Coin,
    spent: Option<u64>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Outputs {
    all: HashMap<OutPoint, Output>,
    /// On each branch, the number of keys up to the last one that is paid.
    used: [u32; 4],
}

impl Outputs {
    fn insert(&mut self, output: Output) {
        let path = output.coin.path;
        let used = &mut self.used[number(&path)];
        *used = path.index.saturating_add(1).max(*used);
        // A waiting transaction can be in a block by now, and its coins spent again.
        self.all.entry(output.coin.at).or_insert(output);
    }

    /// Marks the outputs that `txs` spend and adds the new ones to `keys`.
    fn apply(
        &mut self,
        hash: &impl Fn(u8, &[u8]) -> Hash32,
        keys: &Keys,
        height: u64,
        txs: &[Transaction],
    ) {
        for tx in txs {
            let (inputs, new, is_coinbase) = match tx.base() {
                BaseTx::Coinbase(coinbase) => (&[][..], coinbase.outputs(), true),
                BaseTx::Spend(spend) => (spend.inputs.as_slice(), spend.outputs.as_slice(), false),
            };
            for input in inputs {
                if let Some(output) = self.all.get_mut(&input.prevout) {
                    output.spent.get_or_insert(height);
                }
            }
            // Made for the first of our outputs. It is a hash of the whole transaction, and there can be
            // hundreds of them.
            let mut id = None;
            for (vout, output) in (0..).zip(new) {
                let TxOut::Spendable(output) = output else {
                    continue;
                };
                let Some(path) = keys.paths.get(&output.locking_digest) else {
                    continue;
                };
                let at = OutPoint {
                    txid: *id.get_or_insert_with(|| txid(hash, tx.base())),
                    vout,
                };
                let coin = Coin {
                    at,
                    output: *output,
                    path: *path,
                    height,
                    is_coinbase,
                };
                self.insert(Output { coin, spent: None });
            }
        }
    }

    /// Forgets the blocks after `height`.
    fn rewind(&mut self, height: u64) {
        let old = std::mem::take(self);
        for Output { coin, spent } in old.all.into_values() {
            if coin.height <= height {
                let spent = spent.filter(|spent| *spent <= height);
                self.insert(Output { coin, spent });
            }
        }
    }
}

/// What a wallet that looks `gap` keys ahead finds in `outputs`.
fn found(outputs: &Outputs, height: u64, gap: u32) -> Found {
    let mut indexes: [BTreeSet<u32>; 4] = Default::default();
    for Output { coin, .. } in outputs.all.values() {
        indexes[number(&coin.path)].insert(coin.path.index);
    }
    let mut unused = Unused::default();
    // `outputs` can also have some that are out of reach, for example after a larger gap.
    let mut ends = [gap; 4];
    for ((end, indexes), (scheme, branch)) in ends.iter_mut().zip(indexes).zip(BRANCHES) {
        let next = unused.at(scheme, branch);
        for index in indexes {
            if index >= *end {
                break;
            }
            *end = index.saturating_add(1).saturating_add(gap);
            if index < next.saturating_add(GAP) {
                *next = index.saturating_add(1);
            }
        }
    }
    let unspent = outputs.all.values().filter(|output| output.spent.is_none());
    let coins = unspent.map(|output| output.coin);
    let mut coins: Vec<_> = coins
        .filter(|coin| coin.path.index < ends[number(&coin.path)])
        .collect();
    coins.sort_by_key(|coin| (coin.height, coin.at.txid, coin.at.vout));
    Found {
        coins,
        height,
        unused,
    }
}

/// What the blocks up to a height hold for the first keys of each branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct History {
    keys: Keys,
    /// The last blocks up to `height`, at least one.
    ids: VecDeque<Hash32>,
    height: u64,
    /// Also the spent ones, because their keys stay used, and a reorganization can bring them back.
    outputs: Outputs,
}

/// Display-only information from a saved wallet scan. It is neither a current balance
/// nor a result for a particular discovery gap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SavedBalance {
    pub height: u64,
    pub tip: Hash32,
    /// The count of contiguous searched keys: shake receive, shake change, sha2 receive, sha2 change.
    pub checked_keys: [usize; 4],
    pub unspent_atoms: u64,
    pub unspent_outputs: usize,
}

impl History {
    /// Nothing but the first block, which pays nobody (§4.2 of the specification).
    pub(crate) fn new(genesis_id: &Hash32) -> Self {
        History {
            keys: Keys::default(),
            ids: VecDeque::from([*genesis_id]),
            height: 0,
            outputs: Outputs::default(),
        }
    }

    /// Forgets all blocks but the first. The keys stay.
    pub(crate) fn restart(&mut self, genesis_id: &Hash32) {
        self.ids = VecDeque::from([*genesis_id]);
        self.height = 0;
        self.outputs = Outputs::default();
    }

    pub(crate) fn height(&self) -> u64 {
        self.height
    }

    pub(crate) fn last_id(&self) -> Option<&Hash32> {
        self.ids.back()
    }

    /// The heights at which a scan may go on, the last block first, and the IDs of these blocks.
    /// The steps between them get longer.
    pub(crate) fn points(&self) -> Vec<(u64, Hash32)> {
        let mut points = Vec::new();
        let mut back = 0;
        for (n, id) in self.ids.iter().rev().enumerate() {
            if n == back || n + 1 == self.ids.len() {
                points.push((self.height.saturating_sub(n as u64), *id));
                back = 2 * n + 1;
            }
        }
        points
    }

    /// Forgets the blocks after `height`, which is one of [`Self::points`].
    pub(crate) fn rewind(&mut self, height: u64) {
        while self.height > height && self.ids.len() > 1 {
            self.ids.pop_back();
            self.height -= 1;
        }
        self.outputs.rewind(height);
    }

    /// Makes the keys that a search with this gap needs. Returns whether some were missing. They
    /// may own something in the blocks so far, so the scan must start again.
    pub(crate) fn cover(
        &mut self,
        gap: u32,
        digest: &(impl Fn(&KeyPath) -> Hash32 + Sync),
    ) -> bool {
        self.keys.cover(self.outputs.used, gap, digest)
    }

    /// Adds the next block.
    pub(crate) fn add(&mut self, block: &Block) {
        self.height += 1;
        self.ids.push_back(block_id(&tagged_sha3, &block.header));
        if self.ids.len() > KEPT_IDS {
            self.ids.pop_front();
        }
        self.outputs
            .apply(&tagged_sha3, &self.keys, self.height, block.txs.as_slice());
    }

    /// What the wallet has if the next block contains `waiting`, or `None` if this needs keys that
    /// were missing. They are there now, but the scan must start again.
    pub(crate) fn found(
        &mut self,
        waiting: &[Transaction],
        gap: u32,
        digest: &(impl Fn(&KeyPath) -> Hash32 + Sync),
    ) -> Option<Found> {
        let mut outputs = self.outputs.clone();
        outputs.apply(&tagged_sha3, &self.keys, self.height + 1, waiting);
        if self.keys.cover(outputs.used, gap, digest) {
            return None;
        }
        Some(found(&outputs, self.height, gap))
    }

    /// Summarizes every recorded unspent output, including extra searched keys that a normal
    /// gap-limited balance might omit. Pending payments are not stored in this history.
    /// Returns None if the stored atom total does not fit, instead of silently truncating it.
    pub fn saved_balance(&self) -> Option<SavedBalance> {
        let mut atoms = 0u64;
        let mut count = 0usize;
        for output in self.outputs.all.values().filter(|out| out.spent.is_none()) {
            atoms = atoms.checked_add(output.coin.output.amount.get())?;
            count += 1;
        }
        Some(SavedBalance {
            height: self.height,
            tip: *self.last_id()?,
            checked_keys: std::array::from_fn(|i| self.keys.digests[i].len()),
            unspent_atoms: atoms,
            unspent_outputs: count,
        })
    }

    /// The locking digests of all keys that were looked for.
    pub fn digests(&self) -> impl Iterator<Item = &Hash32> {
        self.keys.paths.keys()
    }

    /// The content of the file that keeps this for the next scan of `wallet`.
    pub fn to_bytes(&self, wallet: &Wallet) -> Vec<u8> {
        let mut out = FIRST_LINE.to_vec();
        self.height.write(&mut out);
        let digests = self.keys.digests.iter().map(|digests| digests.iter());
        write_ids(self.ids.iter(), &mut out);
        digests.for_each(|digests| write_ids(digests, &mut out));
        (self.outputs.all.len() as u64).write(&mut out);
        for Output { coin, spent } in self.outputs.all.values() {
            coin.at.write(&mut out);
            coin.output.write(&mut out);
            coin.height.write(&mut out);
            u8::from(coin.is_coinbase).write(&mut out);
            spent.unwrap_or(0).write(&mut out);
        }
        let tag = tag(wallet, &out);
        tag.write(&mut out);
        out
    }

    /// Reads what [`Self::to_bytes`] wrote for the same wallet. `None` for everything else, also if
    /// one bit is wrong.
    pub fn from_bytes(wallet: &Wallet, bytes: &[u8]) -> Option<Self> {
        let (content, end) = bytes.split_last_chunk::<32>()?;
        if tag(wallet, content) != *end {
            return None;
        }
        let mut r = Reader::new(content.strip_prefix(FIRST_LINE)?);
        let history = Self::read(&mut r).ok()?;
        r.finish().ok()?;
        // Everything after this needs one.
        (!history.ids.is_empty()).then_some(history)
    }

    fn read(r: &mut Reader<'_>) -> Result<Self, CodecError> {
        let height = Wire::read(r)?;
        let ids = read_ids(r)?.into();
        let mut keys = Keys::default();
        for branch in 0..BRANCHES.len() {
            for digest in read_ids(r)? {
                keys.push(branch, digest);
            }
        }
        let mut outputs = Outputs::default();
        for _ in 0..u64::read(r)? {
            let at = Wire::read(r)?;
            let output = Spendable::read(r)?;
            let path = *keys
                .paths
                .get(&output.locking_digest)
                .ok_or(CodecError::UnknownTag)?;
            let coin = Coin {
                at,
                output,
                path,
                height: Wire::read(r)?,
                is_coinbase: u8::read(r)? == 1,
            };
            // Genesis spends nothing.
            let spent = Some(Wire::read(r)?).filter(|height| *height > 0);
            outputs.insert(Output { coin, spent });
        }
        Ok(History {
            keys,
            ids,
            height,
            outputs,
        })
    }
}

fn write_ids<'a>(ids: impl ExactSizeIterator<Item = &'a Hash32>, out: &mut Vec<u8>) {
    (ids.len() as u64).write(out);
    ids.for_each(|id| id.write(out));
}

fn read_ids(r: &mut Reader<'_>) -> Result<Vec<Hash32>, CodecError> {
    let count = u64::read(r)?;
    (0..count).map(|_| Wire::read(r)).collect()
}

/// How a file with a [`History`] of any version begins.
pub const FILE_START: &[u8] = b"continuon-wallet-scan ";

/// The number must change with the format, and with every rule for what a scan finds or how keys are
/// made. Files with another one are not used.
const FIRST_LINE: &[u8] = b"continuon-wallet-scan 1\n";

const TAG_LABEL: &[u8] = b"CTN-WALLET-SCAN-V1";

/// Only somebody who knows the seed can make this, and it does not reveal the seed. So a file that
/// is damaged, changed or from another wallet is noticed.
fn tag(wallet: &Wallet, content: &[u8]) -> Hash32 {
    let mut hasher = Shake256::default();
    hasher.update(TAG_LABEL);
    hasher.update(wallet.seed.as_bytes());
    hasher.update(&[wallet.network.byte()]);
    hasher.update(&wallet.genesis_id);
    hasher.update(content);
    let mut out = [0; 32];
    hasher.finalize_xof().read(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_types::codec::{Amount, BoundedVec, Coinbase};
    use std::cell::Cell;

    /// Anybody can send a wallet payments with hundreds of outputs, and each command reads those that wait.
    /// An ID is a hash of the whole payment, so making it for each output takes the square of the size.
    #[test]
    fn the_id_of_a_payment_is_made_once() {
        let mut keys = Keys::default();
        keys.push(0, [1; 32]);
        let payment = |digests: &[Hash32]| {
            let outputs = digests.iter().map(|digest| {
                TxOut::Spendable(Spendable {
                    amount: Amount::new(1_000).unwrap(),
                    locking_digest: *digest,
                })
            });
            let outputs = BoundedVec::new(outputs.collect()).unwrap();
            let coinbase = Coinbase::new(1, BoundedVec::new(vec![]).unwrap(), outputs).unwrap();
            Transaction::new(BaseTx::Coinbase(coinbase), BoundedVec::new(vec![]).unwrap()).unwrap()
        };
        let made = Cell::new(0);
        let hash = |tag: u8, data: &[u8]| {
            made.set(made.get() + 1);
            tagged_sha3(tag, data)
        };
        let ours = payment(&[[1; 32]; 500]);
        let others = payment(&[[2; 32]; 500]);
        let mut outputs = Outputs::default();
        outputs.apply(&hash, &keys, 1, &[others, ours.clone()]);
        assert_eq!((outputs.all.len(), made.get()), (500, 1));
        let id = txid(&tagged_sha3, ours.base());
        assert!((0..500).all(|vout| outputs.all.contains_key(&OutPoint { txid: id, vout })));
    }
}
