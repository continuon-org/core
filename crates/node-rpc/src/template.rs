//! Builds the next block without its proof of work.

use core_types::block::expected_n_bits;
use core_types::codec::{
    tx_merkle_root, txid, witness_commitment_root, wtxid, Amount, BaseTx, Block, BlockHeader,
    BoundedVec, CodecError, Coinbase, NBits, Spendable, Timestamp, Transaction, TxOut,
    MIN_SPENDABLE_ATOMS,
};
use core_types::emission::subsidy_at_height;
use core_types::timestamps::template_timestamp;
use core_types::Hash32;
use node::chain::Ancestors;
use node::rules::sha3;

/// Most parts that [`reward_parts`] makes.
pub const REWARD_PARTS: usize = 5;

/// Cuts the reward of the coinbase at `height` where the waits change (wave 2 §4.3), so that nothing
/// waits longer than it must. The parts come free after twelve, nine, six and three months and after
/// a day, in this order.
///
/// No part is smaller than `least`. One that would be waits together with a part beside it, for as
/// long as the first of them. A smaller reward has no parts.
pub fn reward_parts(height: u64, reward: u64, least: u64) -> Vec<u64> {
    let locked = 3 * u128::from(subsidy_at_height(height));
    let (mut parts, mut done) = (Vec::new(), 0);
    for quarters in 1..=4 {
        // Less than the subsidy, so it fits.
        let end = (locked * quarters / 16) as u64;
        if end - done >= least && reward >= end && reward - end >= least {
            parts.push(end - done);
            done = end;
        }
    }
    if reward - done >= least {
        parts.push(reward - done);
    }
    parts
}

/// The coinbase that pays `atoms` to `payee`, or nothing if that is less than the smallest coin.
fn coinbase(height: u64, atoms: u64, payee: &Hash32) -> Result<Transaction, CodecError> {
    let mut outputs = Vec::new();
    for part in reward_parts(height, atoms, MIN_SPENDABLE_ATOMS) {
        outputs.push(TxOut::Spendable(Spendable {
            amount: Amount::new(part)?,
            locking_digest: *payee,
        }));
    }
    let coinbase = Coinbase::new(
        height,
        BoundedVec::new(Vec::new())?,
        BoundedVec::new(outputs)?,
    )?;
    Transaction::new(BaseTx::Coinbase(coinbase), BoundedVec::new(Vec::new())?)
}

/// The next block on top of `ancestors` with a zero nonce. It contains `txs`, which pay `fees`
/// together, and pays the subsidy and the fees to `payee`.
///
/// `None` means that no block can follow, because the clock or the chain has reached the last
/// timestamp, or that `txs` do not fit into a block. The caller has to check the result with the
/// rules: this function only follows them.
pub fn build(
    ancestors: &Ancestors<'_>,
    txs: &[Transaction],
    fees: u64,
    payee: &Hash32,
    clock: u64,
) -> Option<Block> {
    let recent = ancestors.recent();
    let parent = recent.last()?;
    let genesis = ancestors.genesis();
    let height = ancestors.height();
    let timestamps: Vec<u64> = recent.iter().map(|link| link.timestamp).collect();
    let n_bits = expected_n_bits(genesis.n_bits, genesis.timestamp, parent.timestamp, height)?;

    let reward = subsidy_at_height(height).checked_add(fees)?;
    let mut body = vec![coinbase(height, reward, payee).ok()?];
    body.extend_from_slice(txs);
    let hash = &sha3;
    let txids: Vec<_> = body.iter().map(|tx| txid(hash, tx.base())).collect();
    let wtxids: Vec<_> = body.iter().map(|tx| wtxid(hash, tx)).collect();
    Some(Block {
        header: BlockHeader {
            nonce: [0; 32],
            prev_hash: parent.id,
            tx_merkle_root: tx_merkle_root(hash, &txids).ok()?,
            witness_commitment_root: witness_commitment_root(hash, &wtxids).ok()?,
            timestamp: Timestamp::new(template_timestamp(&timestamps, clock)?).ok()?,
            n_bits: NBits::new(n_bits).ok()?,
        },
        txs: BoundedVec::new(body).ok()?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_types::codec::Wire;
    use core_types::spend::coinbase_wait;
    use node::pool::RESERVED_WEIGHT;

    /// The header, the number of transactions, and a coinbase with 471 for each output (§4.5).
    #[test]
    fn the_reserved_weight_is_enough() {
        let coinbase = coinbase(1, 1 << 50, &[1; 32]).unwrap();
        assert!(
            matches!(coinbase.base(), BaseTx::Coinbase(c) if c.outputs().len() == REWARD_PARTS)
        );
        let weight = 144 + 3 + coinbase.encode().len() as u64 + 471 * REWARD_PARTS as u64;
        assert!(weight <= RESERVED_WEIGHT, "{weight}");
    }

    /// The subsidy of block 1 is 798,539,509 atoms, and three quarters of it are 598,904,631.75.
    #[test]
    fn the_reward_is_cut_where_the_waits_change() {
        let [a, b, c, d] = [149_726_157, 149_726_158, 149_726_158, 149_726_158];
        let free = 199_634_878;
        let parts = |height, reward| reward_parts(height, reward, 1_000);
        assert_eq!(parts(1, 798_539_509), [a, b, c, d, free]);
        assert_eq!(parts(1, 798_539_509 + 7), [a, b, c, d, free + 7]);
        // One atom less than two coins cannot be cut.
        assert_eq!(parts(1, a + 1_000), [a, 1_000]);
        assert_eq!(parts(1, a + 999), [a + 999]);

        // Larger parts, up to one for everything.
        assert_eq!(
            reward_parts(1, 798_539_509, 149_726_158),
            [a + b, c, d, free]
        );
        assert_eq!(reward_parts(1, 798_539_509, 1 << 29), [798_539_509]);

        // As the subsidy falls, the parts must merge. The rules still find a first output with the
        // longest wait, and no output that waits longer than the one before it.
        let mut counts = std::collections::BTreeSet::new();
        for year in 0..12_000 {
            let height = 1 + year * 262_980;
            let subsidy = subsidy_at_height(height);
            for fees in [0, 1, 1_000, 1 << 40] {
                let parts = parts(height, subsidy + fees);
                assert!(parts.iter().all(|part| *part >= 1_000));
                let whole = if subsidy + fees < 1_000 {
                    0
                } else {
                    subsidy + fees
                };
                assert_eq!(parts.iter().sum::<u64>(), whole);
                let mut before = 0;
                let mut last = u64::MAX;
                for part in &parts {
                    let wait = coinbase_wait(height, before).blocks();
                    assert!(wait < last, "{height}");
                    last = wait;
                    before += u128::from(*part);
                }
                counts.insert(parts.len());
            }
        }
        assert_eq!(counts.into_iter().collect::<Vec<_>>(), [0, 1, 2, 3, 4, 5]);
    }

    #[test]
    fn a_coinbase_without_a_reward_has_no_output() {
        // Less than the smallest coin cannot be paid either.
        for (atoms, outputs) in [(0, 0), (999, 0), (1_000, 1), (1 << 30, 5)] {
            let tx = coinbase(1, atoms, &[1; 32]).unwrap();
            assert!(matches!(tx.base(), BaseTx::Coinbase(c) if c.outputs().len() == outputs));
        }
    }
}
