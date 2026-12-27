//! The spending limits (`aegis/phone-verifier.md` §5.2): what earlier approvals still
//! count, when a timed hold covers a limit, and which wallet-wide limits a payment breaks.
//!
//! [`crate::rules`] decides who is paid and how much, and calls these functions. They are
//! apart from it because `verification/aegis-aeneas` translates them to Lean and proves, for
//! every input, that they give what `RulesSpec.lean` defines. The translator has no model for
//! iterator adapters such as `filter` and `sum`, nor for comparing strings. So the sums are
//! loops, and a caller passes what depends on a payee's name as a function.
//!
//! After a change here, or to the types that these functions use, run
//! `verification/aegis-aeneas/check.sh --bless`.

use crate::rules::{Amount, Approval, CapKind, Context, Paid, Txid, DAY};
use crate::time::Clocks;

/// The wallet-wide limits that a payment breaks, each with the total that breaks it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Broken {
    pub payment: Option<Amount>,
    pub day: Option<Amount>,
    pub month: Option<Amount>,
}

pub(crate) fn clocks(ctx: &Context) -> Clocks {
    Clocks::new(ctx.now, ctx.chain.mtp)
}

/// A time sum with Lean's exact `Nat` semantics: in `u128` it cannot overflow,
/// so no comparison flips near `u64::MAX`.
pub(crate) fn plus(t: u64, d: u64) -> u128 {
    t as u128 + d as u128
}

/// Whether an approval still counts in a window of `len` seconds: not voided, not for this
/// same unsigned transaction, and not yet expired on the earlier clock (`counted`).
fn counts(ctx: &Context, txid: &Txid, a: &Approval, len: u64) -> bool {
    let same = a.txid == *txid;
    !a.voided && !same && !clocks(ctx).rule().reached(plus(a.time, len))
}

/// The debits approved in a window of `len` seconds (`windowTotal`).
pub(crate) fn window_total(ctx: &Context, txid: &Txid, len: u64) -> Amount {
    let mut total: Amount = 0;
    for a in ctx.history.iter() {
        if counts(ctx, txid, a, len) {
            total += a.debit as Amount;
        }
    }
    total
}

/// What one approval paid in the outputs that `to_payee` picks.
fn paid_total(paid: &[Paid], to_payee: &impl Fn(&Paid) -> bool) -> Amount {
    let mut total: Amount = 0;
    for q in paid.iter() {
        if to_payee(q) {
            total += q.amount as Amount;
        }
    }
    total
}

/// What the approvals of the last `len` seconds paid in the outputs that `to_payee` picks
/// (`payeeWindowTotal`).
pub(crate) fn payee_window_total(
    ctx: &Context,
    txid: &Txid,
    len: u64,
    to_payee: impl Fn(&Paid) -> bool,
) -> Amount {
    let mut total: Amount = 0;
    for a in ctx.history.iter() {
        if counts(ctx, txid, a, len) {
            total += paid_total(&a.paid, &to_payee);
        }
    }
    total
}

/// Whether a hold's record lists the limit that `is_cap` picks, at no more than `limit`, its
/// value now (`covers`). A limit tightened during the hold, or not listed, is not covered. One
/// that is not set now is never covered; its rule raises no finding to cover.
pub(crate) fn covers(
    caps: &[(CapKind, u64)],
    limit: Option<u64>,
    is_cap: impl Fn(&CapKind) -> bool,
) -> bool {
    let Some(limit) = limit else {
        return false;
    };
    for (kind, value) in caps.iter() {
        if is_cap(kind) && *value <= limit {
            return true;
        }
    }
    false
}

/// A limit counts as met when the hold record for this exact transaction covers it, 24 hours
/// have passed since Confirm on both clocks, and the tip was synced within the last hour
/// (`waived`). `limit` is what the limit is now, and `is_cap` picks it in the record.
pub(crate) fn waived(
    ctx: &Context,
    txid: &Txid,
    limit: Option<u64>,
    is_cap: impl Fn(&CapKind) -> bool,
) -> bool {
    match &ctx.hold {
        Some(h) => {
            h.txid == *txid
                && covers(&h.caps, limit, is_cap)
                && clocks(ctx).synced_within(ctx.chain.synced_at, 3600)
                && clocks(ctx).rule().reached(plus(h.confirmed_at, DAY))
        }
        None => false,
    }
}

/// `total`, when it is above `limit` and no hold covers that.
fn above(
    ctx: &Context,
    txid: &Txid,
    limit: u64,
    total: Amount,
    is_cap: impl Fn(&CapKind) -> bool,
) -> Option<Amount> {
    if total <= limit as Amount || waived(ctx, txid, Some(limit), is_cap) {
        None
    } else {
        Some(total)
    }
}

/// The per-payment, 24-hour and 30-day limits on what leaves the wallet, for a transaction
/// that takes `debit` out of it (`debitCapFindings`). `debit` is at most `MAX_MONEY`: the
/// callers refuse a larger total first. A transfer to the owner alone is exempt, and the
/// caller leaves it out.
pub(crate) fn broken_limits(ctx: &Context, txid: &Txid, debit: Amount) -> Broken {
    let day = window_total(ctx, txid, DAY) + debit;
    let month = window_total(ctx, txid, 30 * DAY) + debit;
    let rules = &ctx.rules;
    Broken {
        payment: above(ctx, txid, rules.payment_cap, debit, |k| {
            matches!(k, CapKind::Payment)
        }),
        day: above(ctx, txid, rules.day_cap, day, |k| matches!(k, CapKind::Day)),
        month: above(ctx, txid, rules.month_cap, month, |k| {
            matches!(k, CapKind::Month)
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rules::{Account, ChainState, PerChain, Rules, ScriptKind};
    use alloc::vec;
    use alloc::vec::Vec;

    /// A hold for one limit says nothing about another, even at a lower value.
    #[test]
    fn a_hold_covers_only_the_limit_it_lists() {
        let caps = [(CapKind::Day, 5)];
        assert!(covers(&caps, Some(5), |k| *k == CapKind::Day));
        assert!(!covers(&caps, Some(4), |k| *k == CapKind::Day));
        assert!(!covers(&caps, Some(5), |k| *k == CapKind::Payment));
        assert!(!covers(&caps, None, |k| *k == CapKind::Day));
    }
    /// 50 BTC is more satoshis than a `u32` holds, so a total cut to 32 bits shows here.
    #[test]
    fn a_window_adds_debits_above_32_bits() {
        let approval = |txid, time| Approval {
            txid: [txid; 32],
            time,
            debit: 5_000_000_000,
            voided: false,
            paid: Vec::new(),
        };
        let none = PerChain {
            external: None,
            internal: None,
        };
        let ctx = Context {
            now: 1_000_000,
            account: Account {
                kind: ScriptKind::P2wpkh,
                fingerprint: [0; 4],
                keys: Vec::new(),
                highest_used: none,
                window: PerChain {
                    external: 20,
                    internal: 20,
                },
            },
            payees: Vec::new(),
            history: vec![approval(1, 1_000_000), approval(2, 1_000_000)],
            chain: ChainState {
                tip: 0,
                synced_at: 1_000_000,
                utxos: Vec::new(),
                used: Vec::new(),
                reserved: Vec::new(),
                confirmations: Vec::new(),
                mtp: 1_000_000,
            },
            intended: None,
            hold: None,
            rules: Rules {
                fee_rate_cap: 0,
                fee_cap: 0,
                payment_cap: 0,
                day_cap: 0,
                month_cap: 0,
                allow_rbf: false,
            },
        };
        assert_eq!(window_total(&ctx, &[3; 32], DAY), 10_000_000_000);
    }
}
