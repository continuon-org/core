//! Joins the spending rules of [`core_types::spend`] to the coins of the block store (#86 slice N1).
//!
//! It adds no rule. [`Spending`] passes in the real hash and signature functions, and
//! [`Coins`](crate::chain::Coins) is the set of unspent outputs that the rules read and change.
//! The signatures of a block are checked on several cores, see `signatures.rs`.
//! What the index stores for a coin is defined here too, see [`encode_coin`].
//!
//! Status: the rules of [`core_types::spend`] are admitted under `ARCHITECTURE.md` §8(a)
//! (`SpendSpec.lean`). `tests/spend_vectors.rs` replays Lean's rows on the coins as stored here, with
//! a toy hash and toy signatures, and tests [`Spending`] with real ones.

use crate::chain::Coins;
use crate::error::StoreError;
use crate::index::OutPoint;
use crate::rules::{sha3, signature_valid, SpendRules};
use crate::signatures;
use core_types::chain_rules;
use core_types::codec::{self, Reader, SchemeId, Spendable, Transaction, Wire, SIGNATURE_BYTES};
use core_types::spend::{self, apply_spend, Env, Failure, UtxoEntry, Wait};
use core_types::weight::ExtraSigWeight;
use core_types::Hash32;
use std::num::NonZeroUsize;

/// Checks a signature of a 32-byte message with an empty context.
pub type Verify = fn(SchemeId, &[u8; 32], &Hash32, &[u8; SIGNATURE_BYTES]) -> bool;

type Hash = fn(u8, &[u8]) -> Hash32;

/// The spending rules of Testnet v0.
#[derive(Debug, Clone, Copy)]
pub struct Spending {
    verify: Verify,
    /// Only in tests. Otherwise [`signatures`] decides.
    cores: Option<NonZeroUsize>,
}

impl Spending {
    /// The rules with real signatures.
    pub const REAL: Spending = Spending {
        verify: signature_valid,
        cores: None,
    };

    /// The rules for transactions whose signatures are checked elsewhere, or were checked before.
    const ANY_SIGNATURE: Spending = Spending {
        verify: |_, _, _, _| true,
        // There is nothing to check, so no thread should start.
        cores: Some(NonZeroUsize::MIN),
    };

    /// The rules with another signature check. **For tests only**, whose many payments would take
    /// too long to sign.
    pub const fn with_test_signatures(verify: Verify) -> Spending {
        Spending {
            verify,
            cores: None,
        }
    }

    /// The same rules, checking the signatures of a block on `cores` cores. **For tests only.** The
    /// answers do not depend on it.
    pub const fn with_cores(self, cores: NonZeroUsize) -> Spending {
        Spending {
            verify: self.verify,
            cores: Some(cores),
        }
    }
}

fn env<V>(genesis_id: &Hash32, verify: V) -> Env<Hash, V> {
    Env {
        hash: sha3,
        verify,
        genesis_id: *genesis_id,
    }
}

/// `None` if the rules refuse it. A failure of the store is an error and never a refusal.
fn verdict<T>(answer: Result<T, Failure<StoreError>>) -> Result<Option<T>, StoreError> {
    match answer {
        Ok(value) => Ok(Some(value)),
        Err(Failure::Invalid(_)) => Ok(None),
        Err(Failure::Local(e)) => Err(e),
    }
}

impl SpendRules for Spending {
    fn spend(
        &self,
        genesis_id: &Hash32,
        height: u64,
        tx: &Transaction,
        coins: &mut Coins<'_>,
    ) -> Result<Option<u64>, StoreError> {
        verdict(apply_spend(
            &env(genesis_id, self.verify),
            height,
            coins,
            tx,
        ))
    }

    fn spend_unsigned(
        &self,
        genesis_id: &Hash32,
        height: u64,
        tx: &Transaction,
        coins: &mut Coins<'_>,
    ) -> Result<Option<u64>, StoreError> {
        Spending::ANY_SIGNATURE.spend(genesis_id, height, tx, coins)
    }

    fn connect_unsigned(
        &self,
        genesis_id: &Hash32,
        height: u64,
        block: &[u8],
        coins: &mut Coins<'_>,
    ) -> Result<bool, StoreError> {
        Spending::ANY_SIGNATURE.connect(genesis_id, height, block, coins)
    }

    fn connect(
        &self,
        genesis_id: &Hash32,
        height: u64,
        block: &[u8],
        coins: &mut Coins<'_>,
    ) -> Result<bool, StoreError> {
        let extra = ExtraSigWeight::TESTNET_V0;
        let helpers = signatures::helpers(self.cores, block.len());
        signatures::on_cores(helpers, self.verify, |verify| {
            chain_rules::connect(&env(genesis_id, verify), &extra, height, coins, block)
        })
    }
}

impl spend::Coins for Coins<'_> {
    type Error = StoreError;

    fn take(&mut self, outpoint: &codec::OutPoint) -> Result<Option<UtxoEntry>, StoreError> {
        match self.set(key(outpoint), None)? {
            Some(coin) => decode_coin(&coin).map(Some),
            None => Ok(None),
        }
    }

    fn add(&mut self, outpoint: codec::OutPoint, entry: UtxoEntry) -> Result<bool, StoreError> {
        let before = self.set(key(&outpoint), Some(encode_coin(&entry)))?;
        Ok(before.is_none())
    }
}

pub(crate) fn key(outpoint: &codec::OutPoint) -> OutPoint {
    OutPoint {
        txid: outpoint.txid,
        vout: outpoint.vout,
    }
}

/// The bytes that the index stores for a coin: the amount (8 bytes), the locking digest (32), the
/// height of the block that made it (8) and its wait (1): 0 for none, and 1 to 5 for the waits of a
/// coinbase output from the shortest to the longest. Numbers are little-endian.
pub fn encode_coin(entry: &UtxoEntry) -> Vec<u8> {
    let mut out = Vec::new();
    entry.output.amount.write(&mut out);
    entry.output.locking_digest.write(&mut out);
    entry.create_height.write(&mut out);
    out.push(match entry.wait {
        Wait::NoWait => 0,
        Wait::OneDay => 1,
        Wait::ThreeMonths => 2,
        Wait::SixMonths => 3,
        Wait::NineMonths => 4,
        Wait::TwelveMonths => 5,
    });
    out
}

/// Reads what [`encode_coin`] wrote. Any other bytes are damage to the index and say nothing about
/// the block that spends the coin.
pub fn decode_coin(bytes: &[u8]) -> Result<UtxoEntry, StoreError> {
    let damaged = |_| StoreError::IndexCorrupt("a coin cannot be decoded");
    let mut r = Reader::new(bytes);
    let output = Spendable {
        amount: Wire::read(&mut r).map_err(damaged)?,
        locking_digest: Wire::read(&mut r).map_err(damaged)?,
    };
    let create_height = Wire::read(&mut r).map_err(damaged)?;
    let wait = match u8::read(&mut r).map_err(damaged)? {
        0 => Wait::NoWait,
        1 => Wait::OneDay,
        2 => Wait::ThreeMonths,
        3 => Wait::SixMonths,
        4 => Wait::NineMonths,
        5 => Wait::TwelveMonths,
        _ => return Err(StoreError::IndexCorrupt("a coin has an unknown wait byte")),
    };
    r.finish().map_err(damaged)?;
    Ok(UtxoEntry {
        output,
        create_height,
        wait,
    })
}
