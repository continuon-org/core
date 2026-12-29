//! The block to mine. The pool puts its payments into the node's template, and a miner checks what
//! it is asked to work on.

use crate::ledger::{HeaderRest, Mark};
use core_types::asert::expand;
use core_types::codec::{
    tag, tx_merkle_root, txid, witness_commitment_root, wtxid, Amount, BaseTx, Block, BlockHeader,
    BoundedVec, CodecError, Coinbase, Spendable, Transaction, TxOut, Wire, MIN_SPENDABLE_ATOMS,
};
use core_types::emission::subsidy_at_height;
use core_types::merkle::{
    domain_merkle_proof, expected_merkle_depth, hash_internal_node, LEAF_DOMAIN_TAG,
};
use core_types::u256::U256;
use core_types::Hash32;
use node::rules::sha3;
use node_rpc::hex::Hex;
use node_rpc::template::{reward_parts, REWARD_PARTS};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// The first bytes of every pool block's `miner_tag`. The log's ID and its head follow.
pub const TAG_PREFIX: &[u8; 11] = b"ctn-pool/1 ";

pub fn miner_tag(mark: &Mark) -> Vec<u8> {
    [&TAG_PREFIX[..], &mark.log, &mark.head].concat()
}

/// Weight of a coinbase that pays `payees` miners and has a [`miner_tag`], or a little more: kind,
/// height, tag, number of outputs and witness count take 89 bytes, and each output 41 and 471.
pub fn coinbase_weight(payees: usize) -> u64 {
    89 + 512 * (REWARD_PARTS * payees) as u64
}

/// Rounding takes less than this many atoms from an output: one, or one for each earlier part.
const ROUNDING: u64 = REWARD_PARTS as u64;

/// The smallest payment of which every part of the reward gets a coin. With a smaller one among them,
/// everybody would have to wait longer for some of the coins, see [`outputs`].
pub fn least_payment(height: u64, reward: u64) -> u64 {
    let parts = reward_parts(height, reward, MIN_SPENDABLE_ATOMS);
    let smallest = parts.into_iter().min().unwrap_or(reward);
    in_ratio(reward, smallest)
}

/// How much of `whole` gives a coin when it is cut in the ratio of `part` to `whole`.
fn in_ratio(whole: u64, part: u64) -> u64 {
    let coin = u128::from(MIN_SPENDABLE_ATOMS + ROUNDING);
    let least = (coin * u128::from(whole)).div_ceil(u128::from(part.max(1)));
    u64::try_from(least).unwrap_or(u64::MAX)
}

/// The outputs for these payments. The parts of a reward wait for different times (wave 2 §4.3), so
/// every miner gets an output of each part, in proportion to its payment. The part that waits longest
/// comes first, and in each part the miners in their order.
///
/// If a payment is too small for that, neighbouring parts are paid together.
fn outputs(height: u64, payments: &[(Hash32, u64)]) -> Vec<(Hash32, u64)> {
    let reward = payments
        .iter()
        .fold(0, |sum: u64, (_, atoms)| sum.saturating_add(*atoms));
    let least = match payments {
        [] | [_] => MIN_SPENDABLE_ATOMS,
        _ => {
            let smallest = payments.iter().map(|(_, atoms)| *atoms).min();
            in_ratio(reward, smallest.unwrap_or(0))
        }
    };
    let parts = reward_parts(height, reward, least);
    let Some((_, early)) = parts.split_last() else {
        return payments.to_vec();
    };
    let mut rest: Vec<_> = payments.to_vec();
    let mut outputs = Vec::with_capacity(parts.len() * payments.len());
    for &part in early {
        // Of what the miners up to here are paid, so that the part comes out exactly.
        let share = |atoms: u64| (u128::from(atoms) * u128::from(part) / u128::from(reward)) as u64;
        let mut before = 0;
        for (&(payee, atoms), rest) in payments.iter().zip(&mut rest) {
            let output = share(before + atoms) - share(before);
            before += atoms;
            rest.1 -= output;
            outputs.push((payee, output));
        }
    }
    outputs.extend(rest);
    outputs
}

/// The only coinbase that a pool's block can have with these payments.
fn coinbase(height: u64, mark: &Mark, payments: &[(Hash32, u64)]) -> Result<BaseTx, CodecError> {
    let outputs = outputs(height, payments).into_iter().map(|(payee, atoms)| {
        Ok(TxOut::Spendable(Spendable {
            amount: Amount::new(atoms)?,
            locking_digest: payee,
        }))
    });
    let coinbase = Coinbase::new(
        height,
        BoundedVec::new(miner_tag(mark))?,
        BoundedVec::new(outputs.collect::<Result<_, _>>()?)?,
    )?;
    Ok(BaseTx::Coinbase(coinbase))
}

/// Whether the header contains the coinbase, by the Merkle proof `path`, from the leaf up.
fn contains(header: &BlockHeader, coinbase: &BaseTx, transactions: u64, path: &[Hash32]) -> bool {
    let leaf = sha3(LEAF_DOMAIN_TAG, &txid(&sha3, coinbase));
    // The coinbase is the first transaction, so it is always on the left.
    let root = path.iter().fold(leaf, |node, sibling| {
        hash_internal_node(&sha3, &node, sibling)
    });
    let counted = [&transactions.to_le_bytes()[..], &root].concat();
    expected_merkle_depth(transactions) == Some(path.len())
        && sha3(tag::TX_ROOT, &counted) == header.tx_merkle_root
}

/// Whether a block with this header can pay nothing but `payments`, and has this `mark`.
pub fn pays(
    header: &BlockHeader,
    height: u64,
    mark: &Mark,
    payments: &[(Hash32, u64)],
    (transactions, path): (u64, &[Hash32]),
) -> bool {
    coinbase(height, mark, payments).is_ok_and(|base| contains(header, &base, transactions, path))
}

/// The template's block with another coinbase.
pub fn with_payments(
    mut block: Block,
    height: u64,
    mark: &Mark,
    payments: &[(Hash32, u64)],
) -> Result<Block, CodecError> {
    let coinbase = coinbase(height, mark, payments)?;
    let mut txs = block.txs.as_slice().to_vec();
    let first = txs.first_mut().ok_or(CodecError::CountOutOfRange)?;
    *first = Transaction::new(coinbase, BoundedVec::new(Vec::new())?)?;
    let txids: Vec<_> = txs.iter().map(|tx| txid(&sha3, tx.base())).collect();
    let wtxids: Vec<_> = txs.iter().map(|tx| wtxid(&sha3, tx)).collect();
    block.header.tx_merkle_root = tx_merkle_root(&sha3, &txids)?;
    block.header.witness_commitment_root = witness_commitment_root(&sha3, &wtxids)?;
    block.txs = BoundedVec::new(txs)?;
    Ok(block)
}

/// The least that the coinbase at `height` pays if nobody keeps anything back: the subsidy, or
/// nothing if that is less than the smallest coin (wave 2 §5).
pub fn least_reward(height: u64) -> u64 {
    match subsidy_at_height(height) {
        0..MIN_SPENDABLE_ATOMS => 0,
        subsidy => subsidy,
    }
}

/// What a miner gets: the header, and the proof that it contains this coinbase.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Work {
    /// The job's number in the log.
    pub job: u32,
    pub height: u64,
    /// The header without its nonce.
    pub header: Hex<HeaderRest>,
    /// The first transaction, without its empty witness.
    pub coinbase: Hex<Vec<u8>>,
    pub transactions: u64,
    /// The Merkle proof of the coinbase, from the leaf up.
    pub path: Vec<Hex<Hash32>>,
}

/// A job that passed [`Work::check`].
#[derive(Clone)]
pub struct Checked {
    /// With a zero nonce.
    pub header: BlockHeader,
    pub target: U256,
    pub payments: Vec<(Hash32, u64)>,
    /// The state of the pool's log that the block commits to.
    pub mark: Mark,
}

/// Payments and log of a pool's coinbase, or `None` if it is not one. A miner's outputs are one
/// payment.
pub fn read_coinbase(base: &BaseTx) -> Option<(Vec<(Hash32, u64)>, Mark)> {
    let BaseTx::Coinbase(coinbase) = base else {
        return None;
    };
    let mark = coinbase.miner_tag().strip_prefix(TAG_PREFIX)?;
    let (log, head) = mark.split_at_checked(32)?;
    let mark = Mark {
        log: log.try_into().ok()?,
        head: head.try_into().ok()?,
    };
    let mut places = HashMap::new();
    let mut payments: Vec<(Hash32, u64)> = Vec::new();
    for output in coinbase.outputs() {
        let TxOut::Spendable(output) = output else {
            continue;
        };
        let place = *places.entry(output.locking_digest).or_insert_with(|| {
            payments.push((output.locking_digest, 0));
            payments.len() - 1
        });
        let sum = &mut payments[place].1;
        *sum = sum.saturating_add(output.amount.get());
    }
    Some((payments, mark))
}

impl Work {
    pub fn of(job: u32, height: u64, block: &Block) -> Option<Work> {
        let txs = block.txs.as_slice();
        let txids: Vec<_> = txs.iter().map(|tx| txid(&sha3, tx.base())).collect();
        let path = domain_merkle_proof(sha3, &txids, 0)?;
        Some(Work {
            job,
            height,
            header: Hex(block.header.encode()[32..].try_into().ok()?),
            coinbase: Hex(txs.first()?.base().encode()),
            transactions: txs.len() as u64,
            path: path.into_iter().map(Hex).collect(),
        })
    }

    /// Checks everything that a miner without a node can: the header contains this coinbase, which
    /// is a pool's, and which pays at least [`least_reward`].
    pub fn check(&self) -> Result<Checked, &'static str> {
        let bytes = [&[0; 32][..], &self.header.0].concat();
        let header = BlockHeader::decode(&bytes).map_err(|_| "the header does not decode")?;
        let target = expand(header.n_bits.get()).ok_or("the header has no target")?;
        let base = BaseTx::decode(&self.coinbase.0).map_err(|_| "the coinbase does not decode")?;

        if expected_merkle_depth(self.transactions) != Some(self.path.len()) {
            return Err("the Merkle proof has the wrong length");
        }
        let path: Vec<Hash32> = self.path.iter().map(|sibling| sibling.0).collect();
        if !contains(&header, &base, self.transactions, &path) {
            return Err("the header does not contain this coinbase");
        }

        let (payments, mark) = read_coinbase(&base).ok_or("the coinbase is not a pool's")?;
        if !matches!(&base, BaseTx::Coinbase(c) if c.block_height() == self.height) {
            return Err("the coinbase has another height");
        }
        let total = payments
            .iter()
            .fold(0, |sum: u64, (_, atoms)| sum.saturating_add(*atoms));
        if total < least_reward(self.height) {
            return Err("the coinbase does not pay the whole subsidy");
        }
        // Otherwise it could give some miners the coins that come free first.
        if coinbase(self.height, &mark, &payments).as_ref() != Ok(&base) {
            return Err("the coinbase does not share out every part of the reward alike");
        }
        Ok(Checked {
            header,
            target,
            payments,
            mark,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_types::codec::{NBits, Timestamp};
    use core_types::spend::coinbase_wait;

    const A: Hash32 = [1; 32];
    const B: Hash32 = [2; 32];

    /// Worked out by hand from the subsidy of block 1, 798,539,509 atoms, whose locked parts end at
    /// 149,726,157, 299,452,315, 449,178,473 and 598,904,631.
    #[test]
    fn every_miner_gets_every_part() {
        let paid = [(A, 300_000_000), (B, 498_539_509)];
        assert_eq!(
            outputs(1, &paid),
            [
                (A, 56_249_999),
                (B, 93_476_158),
                (A, 56_250_000),
                (B, 93_476_158),
                (A, 56_250_000),
                (B, 93_476_158),
                (A, 56_250_000),
                (B, 93_476_158),
                (A, 75_000_001),
                (B, 124_634_877),
            ]
        );
        // 1,005 * 798,539,509 / 149,726,157 = 5,360.00003.
        assert_eq!(least_payment(1, 798_539_509), 5_361);
        assert_eq!(outputs(1, &[(A, 5_361), (B, 798_534_148)]).len(), 10);
        // With less, two parts become one, and so on up to one for everything.
        assert_eq!(outputs(1, &[(A, 5_360), (B, 798_534_149)]).len(), 8);
        let tiny = [(A, 1_000), (B, 798_538_509)];
        assert_eq!(outputs(1, &tiny), tiny);
        assert!(outputs(1, &[]).is_empty());
    }

    /// A pool that gives one miner the coins that are free first and another the ones that wait, with
    /// the same sums, is found out by both.
    #[test]
    fn an_unfair_job_is_refused() {
        let mark = Mark {
            log: [3; 32],
            head: [4; 32],
        };
        let work = |outputs: &[(Hash32, u64)]| {
            let outputs = outputs.iter().map(|(payee, atoms)| {
                TxOut::Spendable(Spendable {
                    amount: Amount::new(*atoms).unwrap(),
                    locking_digest: *payee,
                })
            });
            let outputs = BoundedVec::new(outputs.collect()).unwrap();
            let tag = BoundedVec::new(miner_tag(&mark)).unwrap();
            let base = BaseTx::Coinbase(Coinbase::new(1, tag, outputs).unwrap());
            let tx = Transaction::new(base, BoundedVec::new(vec![]).unwrap()).unwrap();
            let block = Block {
                header: BlockHeader {
                    nonce: [0; 32],
                    prev_hash: [5; 32],
                    tx_merkle_root: tx_merkle_root(&sha3, &[txid(&sha3, tx.base())]).unwrap(),
                    witness_commitment_root: [6; 32],
                    timestamp: Timestamp::new(1).unwrap(),
                    n_bits: NBits::new(0x1f7f_ffff).unwrap(),
                },
                txs: BoundedVec::new(vec![tx]).unwrap(),
            };
            Work::of(0, 1, &block).unwrap()
        };
        let paid = [(A, 199_634_878), (B, 598_904_631)];
        let fair = outputs(1, &paid);
        assert_eq!(work(&fair).check().unwrap().payments, paid);
        let refused = "the coinbase does not share out every part of the reward alike";
        // All at once, then A takes the free part alone, then one atom changes hands.
        assert_eq!(work(&paid).check().err(), Some(refused));
        let greedy = [(B, 598_904_631), (A, 199_634_878)];
        assert_eq!(work(&greedy).check().err(), Some(refused));
        let mut moved = fair.clone();
        (moved[0].1, moved[8].1) = (moved[0].1 - 1, moved[8].1 + 1);
        assert_eq!(work(&moved).check().err(), Some(refused));
    }

    /// Each miner's coins of each part are in proportion to its payment, to a few atoms, and every
    /// output has the wait of its part.
    #[test]
    fn parts_are_shared_alike_by_many() {
        for (height, fees) in [(1, 0), (700_000, 123_456_789), (300_000_000, 5_000_000)] {
            let reward = subsidy_at_height(height) + fees;
            let least = least_payment(height, reward);
            let count = (reward / least).min(204);
            let mut paid: Vec<_> = (1..count)
                .map(|n| ([n as u8; 32], least + n * n % 7))
                .collect();
            let sum: u64 = paid.iter().map(|(_, atoms)| atoms).sum();
            paid.push(([0; 32], reward - sum));
            let outputs = outputs(height, &paid);
            assert_eq!(outputs.len(), 5 * paid.len(), "{height}");
            let parts = reward_parts(height, reward, 1_000);
            let mut before = 0;
            for (n, ((payee, atoms), wait)) in outputs
                .iter()
                .zip(
                    [262_980, 197_235, 131_490, 65_745, 720]
                        .iter()
                        .flat_map(|wait| std::iter::repeat_n(wait, paid.len())),
                )
                .enumerate()
            {
                let (owner, whole) = paid[n % paid.len()];
                assert_eq!(*payee, owner);
                assert!(*atoms >= 1_000, "{atoms}");
                let part = parts[n / paid.len()];
                let fair = u128::from(whole) * u128::from(part) / u128::from(reward);
                assert!(u128::from(*atoms).abs_diff(fair) <= 5);
                assert_eq!(coinbase_wait(height, before).blocks(), *wait);
                before += u128::from(*atoms);
            }
            for (n, (_, whole)) in paid.iter().enumerate() {
                let got: u64 = outputs[n..].iter().step_by(paid.len()).map(|o| o.1).sum();
                assert_eq!(got, *whole);
            }
        }
    }
}
