//! What the last sync says about payments: whether one that this phone approved
//! reached the network, and which ones the wallet made without this phone, from
//! a computer or another phone. For the owner only: no decision reads it, except
//! that a payment in a block is not signed or sent again.

use std::collections::{BTreeMap, BTreeSet};

use aegis_check::address::{address, grouped};
use aegis_check::payee::shown;
use aegis_check::rules::{OutPoint, Psbt, Txid, DAY};
use aegis_check::state::{ApprovalRecord, PayeeEntry, State, Status};
use aegis_check::tx::Tx;
use serde_json::{json, Value};

use super::App;
use crate::codec::{txid_display, ChainInput, Extra, Recent};
use crate::describe::{self, Seen};

/// How long a payment made elsewhere is named, in blocks: about a day, as for
/// one that this phone approved. [`App::since`] says when that day ends.
pub(super) const RECENT_BLOCKS: u64 = 144;

/// Seconds a block takes at least, on average over days: a little under ten
/// minutes, so that a wait in seconds covers all blocks found in it.
const BLOCK: u64 = 500;

/// The blocks to look back from `now` for the payments since a day before `since`.
pub(super) fn blocks(since: u64, now: u64) -> u64 {
    RECENT_BLOCKS + now.saturating_sub(since) / BLOCK
}

/// The most payments made elsewhere in one list. A server can make up any number
/// of unconfirmed ones.
const MAX_ELSEWHERE: usize = 10;

/// The newest of `all`, those in a block first, and how many are left out.
pub(super) fn newest(mut all: Vec<&Elsewhere>) -> (Vec<&Elsewhere>, usize) {
    all.sort_by_key(|e| e.depth.unwrap_or(u64::MAX));
    let more = all.len().saturating_sub(MAX_ELSEWHERE);
    all.truncate(MAX_ELSEWHERE);
    (all, more)
}

/// What `recent` shows of the payment `txid` with these inputs.
pub(super) fn seen(recent: &Recent, txid: &Txid, inputs: &[OutPoint]) -> Option<Seen> {
    let own = recent.spends.iter().filter(|(_, by, _)| by == txid).map(|(_, _, n)| *n).max();
    own.filter(|n| *n >= 1)
        .map(Seen::InBlock)
        .or_else(|| State::replaced_on_chain(&recent.spends, txid, inputs).map(Seen::Replaced))
        .or_else(|| recent.pending.contains(txid).then_some(Seen::Pending))
}

/// A payment of this wallet that a sync shows and this phone did not approve, or
/// approved but never showed to a signer ([`App::signed_elsewhere`]).
pub(super) struct Elsewhere {
    pub txid: Txid,
    pub tx: Tx,
    /// Its confirmations, if a block holds it.
    depth: Option<u64>,
    /// The outputs that are not the wallet's.
    out: Vec<usize>,
}

impl Elsewhere {
    fn seen(&self) -> Seen {
        self.depth.map_or(Seen::Pending, Seen::InBlock)
    }

    /// Whether it waits for a block or is in one of the last `blocks`.
    pub fn within(&self, blocks: u64) -> bool {
        self.depth.is_none_or(|n| n <= blocks)
    }

    /// What it pays to the addresses of `payee`.
    pub fn paid_to(&self, payee: &PayeeEntry) -> u64 {
        let to = |o: &&aegis_check::rules::TxOut| payee.addresses.iter().any(|a| a.script == o.script);
        self.tx.outputs.iter().filter(to).fold(0, |t, o| t.saturating_add(o.value))
    }

    /// In the form of [`App::in_force`].
    pub fn json(&self, app: &App) -> Value {
        let line = |&i: &usize| {
            let o = &self.tx.outputs[i];
            let payee = app.state.payees.iter().find(|e| e.addresses.iter().any(|a| a.script == o.script));
            json!({
                "name": payee.map_or("Not in your payee book".into(), |e| shown(&e.name)),
                "sats": o.value,
                "address": address(app.network(), &o.script).map(|a| grouped(&a)).unwrap_or_default(),
            })
        };
        json!({
            "txid": txid_display(&self.txid),
            "status": "elsewhere",
            "confirmed_at": null,
            "signable": false,
            "seen": describe::seen(self.seen()),
            "replaced": false,
            "brief": self.out.iter().map(line).collect::<Vec<_>>(),
            "fee": null,
        })
    }
}

impl App {
    /// From when on a payment to `payee` may be the one the owner now makes. That
    /// is now, or earlier: the day the payee was added, until a day after its
    /// cooling-off, and the Confirm of a payment to it that is on hold, was
    /// released, lost its coins or was signed elsewhere. A lost phone may have
    /// paid just before, and a mislaid one is found with its own payment
    /// unfinished, or ended because the other phone picked the same coins or
    /// sent that very payment.
    pub(super) fn since(&self, payee: &PayeeEntry, now: u64) -> u64 {
        let wait = payee.cooling_off.max(DAY).saturating_add(DAY);
        let new = payee.addresses.iter().filter(|a| now < a.added_at.saturating_add(wait) || self.state.address_waited(a) < wait);
        let ends = |a: &ApprovalRecord| matches!(a.status, Status::Held | Status::Released | Status::Voided) || self.signed_elsewhere(&a.txid);
        let open = |a: &&ApprovalRecord| ends(a) && a.paid_to(payee) > 0;
        let lost = self.ended.iter().filter(|e| e.scripts.iter().any(|s| payee.addresses.iter().any(|a| a.script == *s)));
        new.map(|a| a.added_at).chain(self.state.approvals.iter().filter(open).map(|a| a.confirmed_at)).chain(lost.map(|e| e.confirmed_at)).fold(now, u64::min)
    }

    /// Whether a block holds an approved payment whose signing QR this phone never
    /// showed. Another phone or a computer sent it: with the same coin, amount
    /// and fee rate, two phones build the same transaction.
    fn signed_elsewhere(&self, txid: &Txid) -> bool {
        self.state.approval(txid).is_some_and(|a| matches!(a.status, Status::Mined | Status::OnChain))
            && !self.extras.iter().any(|x| x.txid == *txid && x.relay.is_some())
    }

    /// The wallet's payments in the last `blocks`, and those that wait for a
    /// block, that have no approval here or were signed elsewhere. Empty
    /// without the wallet's history.
    pub(super) fn elsewhere(&self, chain: &ChainInput, blocks: u64) -> Vec<Elsewhere> {
        let Some(s) = self.snapshot(chain) else {
            return Vec::new();
        };
        let own: BTreeSet<&[u8]> = s.used.iter().map(|u| u.script.as_slice()).collect();
        let txs: BTreeMap<Txid, &Tx> = s.txs.iter().map(|t| (t.txid, &t.tx)).collect();
        let coin = |p: &OutPoint| txs.get(&p.txid).and_then(|t| t.outputs.get(p.vout as usize)).is_some_and(|o| own.contains(o.script.as_slice()));
        let approved = |t: &Txid| {
            (self.state.spent.contains(t) && !self.state.replaced.contains(t))
                || self.state.approval(t).is_some_and(|a| a.status != Status::Cancelled)
        };
        let known = |t: &Txid| approved(t) && !self.signed_elsewhere(t);
        s.txs
            .iter()
            .filter_map(|t| {
                let depth = match t.height {
                    None => None,
                    Some(h) => Some((s.tip_height + 1).checked_sub(h).filter(|n| (1..=blocks).contains(n))?),
                };
                if known(&t.txid) || !t.tx.inputs.iter().any(|i| coin(&i.prevout)) {
                    return None;
                }
                let out = (0..t.tx.outputs.len()).filter(|&i| !own.contains(t.tx.outputs[i].script.as_slice())).collect();
                Some(Elsewhere { txid: t.txid, tx: t.tx.clone(), depth, out })
            })
            .collect()
    }

    /// Whether the signing QR of an approval may be shown again.
    pub(super) fn signable(&self, a: &ApprovalRecord, x: Option<&Extra>, seen: Option<Seen>) -> bool {
        a.status == Status::Released
            && !self.state.spent.contains(&a.txid)
            && x.is_some_and(|x| x.approved.is_some())
            && !matches!(seen, Some(Seen::InBlock(_) | Seen::Replaced(_)))
    }

    /// Add the other payments to a payee `p` pays, for the summary (§6):
    /// approvals that are not settled yet or are less than a day old, counted
    /// from the release time for a held one, and recent payments made without this
    /// phone ([`App::since`]), at most [`MAX_ELSEWHERE`] of them. A wallet that asks for the same payment
    /// again from other coins gets a second payment, not a replacement, and
    /// both can confirm. One that spends a coin of `p` is left out: only one of
    /// the two can confirm. Information only: no decision reads it.
    pub(super) fn with_earlier(&self, mut v: Value, st: &State, p: &Psbt, chain: &ChainInput, now: u64) -> Value {
        let pays = |e: &&PayeeEntry| p.outputs.iter().any(|o| e.addresses.iter().any(|a| a.script == o.txout.script));
        let payees: Vec<_> = st.payees.iter().filter(pays).collect();
        let apart = |txid: &Txid, mut inputs: Box<dyn Iterator<Item = &OutPoint> + '_>| *txid != p.txid && !inputs.any(|i| p.inputs.iter().any(|j| j.prevout == *i));
        let recent = &Recent::of(chain);
        let back = |e: &PayeeEntry| blocks(self.since(e, now), now);
        let others = self.elsewhere(chain, payees.iter().map(|e| back(e)).max().unwrap_or_default());
        let listed = |a: &ApprovalRecord| others.iter().any(|t| t.txid == a.txid);
        let approved = st
            .approvals
            .iter()
            .filter(|a| !listed(a))
            .filter(|a| {
                let new = || now < a.confirmed_at.max(a.release_at).saturating_add(DAY) || !st.waited_a_day(&a.txid);
                apart(&a.txid, Box::new(a.inputs.iter())) && (a.status.live() || matches!(a.status, Status::Mined | Status::OnChain) && new())
            })
            .flat_map(|a| payees.iter().map(move |e| (e, a.paid_to(e), Some(a.confirmed_at), seen(recent, &a.txid, &a.inputs).filter(|_| a.status.live()))));
        let names = |t: &Elsewhere, e: &PayeeEntry| t.within(back(e)) && t.paid_to(e) > 0;
        let others = others
            .iter()
            .filter(|t| apart(&t.txid, Box::new(t.tx.inputs.iter().map(|i| &i.prevout))) && payees.iter().any(|e| names(t, e)));
        let (others, more) = newest(others.collect());
        let others = others
            .into_iter()
            .flat_map(|t| payees.iter().filter(move |e| names(t, e)).map(move |e| (e, t.paid_to(e), None, Some(t.seen()))));
        v["earlier"] = approved
            .chain(others)
            .filter(|(_, sats, _, _)| *sats > 0)
            .map(|(e, sats, at, seen)| json!({"name": shown(&e.name), "sats": sats, "confirmed_at": at, "seen": seen.map(describe::other)}))
            .collect();
        if more > 0 {
            v["earlier_more"] = json!(more);
        }
        v
    }
}
