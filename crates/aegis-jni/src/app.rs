//! The bridge's Rust layer: everything the app does with the checker, with no
//! JNI types, so host tests can drive it.
//!
//! The app holds one [`App`]. Every change goes through [`State`]'s methods,
//! which call [`Store::commit`] before they change anything in memory or
//! return a [`ShowQr`] or a started hold. Here `commit` hands the encoded
//! config and ledger to a [`Sink`], which the Android side implements by
//! sealing them into one file and syncing it. A write that changes the config
//! (enrollment, payee book, rules) is flagged, and the Android sink refuses it
//! unless the owner has just authenticated (§4.2). A write that only changes
//! the ledger (confirm, hold, release, cancel, receive) needs no authentication, so
//! cancelling a held payment never needs an unlock (§5.6).

use std::collections::BTreeSet;

use aegis_chain::exposure::{
    account_exposure, address_exposures, addresses_to_avoid, coins_left_behind, keys_to_record, AccountExposure, CoinAmounts,
};
use aegis_chain::payment::{build_payment, BuildError, Payment};
use aegis_chain::wallet::Snapshot;
use aegis_check::address::{address, grouped, Network};
use aegis_check::backup::{compare, BackupError, Outcome, RecoveryCard};
use aegis_check::bip32::{p2wpkh_script, Enrollment, Xpub};
use aegis_check::intake::without_account_xpub;
use aegis_check::payee::{shown, Destination, PayeeName};
use aegis_check::psbt::{decode, non_witness_utxos, DecodeResult};
use aegis_check::relay::rebuild_bytes;
use aegis_qr::account::{base58check_encode, AccountProgress, AccountScanner, EnrolledAccount};
use aegis_qr::bbqr::{is_bbqr, BbqrDecoder, BbqrError};
use aegis_qr::descriptor::{kind_of, read_account, read_line, supported, Branches, DescriptorError};
use aegis_qr::payee::{read_payee, read_request};
use aegis_qr::ur::UrEncoder;
use aegis_qr::MAX_MESSAGE_LEN;
use aegis_check::rules::{
    input_funding, locate, located_findings, script_kind, Account, Bytes, Chain, Decision, Finding, FundingSource, Intended, PerChain, Place, Psbt, Rules, ScriptKind, Txid, DAY,
};
use aegis_check::signed::{check_signed_with_history, unsigned_tx, Approved, SignedFinding, SignedNonce};
use aegis_check::state::{
    ApprovalRecord, Confirmed, Error as StateError, External, Method, PayeeEntry, Setting, State, Status,
    Store, RELEASE_CONFIRMATIONS, REPLACED,
};
use aegis_check::summary::{summarize, Role, Summary};
use aegis_check::timer::Timer;
use aegis_check::time::Clocks;
use aegis_check::tx::{parse_tx, Tx};
use aegis_report::{build_psbt_report, build_signed_report, ChainTip, ReportError, ReportMeta, ReportScope};
use aegis_trezor::Plan;
use std::borrow::Cow;

use serde_json::{json, Value};

use crate::codec::{
    self, config_decode, config_encode, hex, ledger_backup, ledger_decode, ledger_encode, ledger_ended, ledger_public_keys, ledger_replaced, ledger_signed_nonces,
    ledger_timer, ledger_with_replaced, network_name, txid_display, txid_parse, BackupMethod, BackupRecord, BriefLine, ChainHead, ChainInput, Config, EndedHold,
    EnrollRecord, Extra, Recent, R,
};
use crate::describe::{self, Seen};

mod moves;
mod seen;

const H: u32 = 0x8000_0000;

/// Rules for a fresh install of the debug app. The owner changes them on the
/// Rules screen; these are placeholders, not recommendations (§5.2 leaves the
/// caps to the owner).
pub fn default_rules() -> Rules {
    Rules {
        fee_rate_cap: 50,
        fee_cap: 50_000,
        payment_cap: 1_000_000,
        day_cap: 2_000_000,
        month_cap: 10_000_000,
        allow_rbf: true,
    }
}

/// Durable storage on the Android side.
pub trait Sink {
    /// Write both documents as one durable, atomic unit. `config_changed` is
    /// true when `config` differs from what was last written, and then the
    /// write needs the owner's fresh authentication. Return `Err` unless the
    /// data is on disk.
    fn write(&mut self, config: &[u8], config_changed: bool, ledger: &[u8]) -> Result<(), String>;
}

/// What the owner wants to do next, and so how new the chain data must be. The
/// app syncs first where [`App::chain_status`] says that it is not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Need {
    /// Any check or screen. It works with older data too, up to the limits of
    /// §5.5, so a failed sync does not stop it.
    Check,
    /// Dating a record: a confirmation, a payee address or a loosening (§3.1).
    Date,
    /// Showing the summary whose release the owner then unlocks (§5.6).
    Release,
}

impl Need {
    /// The oldest sync that will do, in seconds.
    pub const fn max_age(self) -> u64 {
        match self {
            Need::Check => 600,
            Need::Date => 3600,
            Need::Release => 60,
        }
    }
}

const NOT_DATED: &str = "This needs a chain sync from the last hour. Sync the chain, then try again.";
/// How far past the last used change address an unknown output is still named
/// as the owner's own, for the text of a refusal only.
const FAR_CHANGE: u32 = 100;
/// How far past the last used change address a sync looks at least.
const SCAN_CHANGE: u32 = 20;

/// The longest report of a refused payment (§7.1). The owner reads all of it
/// before sharing it. The largest transaction Bitcoin relays takes a fifth.
const MAX_REPORT: usize = 1 << 20;

const REPORT_VERSION: &str = concat!("Aegis for Android ", env!("CARGO_PKG_VERSION"));

/// The phone's whole state as the app sees it.
pub struct App {
    pub enroll: Option<EnrollRecord>,
    enrollment: Option<Enrollment>,
    pub state: State,
    pub extras: Vec<Extra>,
    /// The last completed backup check of the enrolled account (§4.5).
    pub backup: Option<BackupRecord>,
    /// Addresses, by script, whose public key is proven to be public (§4.6),
    /// oldest first and kept for good, also when another account is enrolled.
    /// Receive, change and moves avoid them for good too, so nothing may enter
    /// on a server's word alone: see [`keys_to_record`].
    /// Of the checks, only that of a move reads it.
    pub public_keys: Vec<Bytes>,
    /// The nonce of every signature that passed the check (§5.4 step 6),
    /// oldest first and kept for good, also when another account is enrolled.
    pub signed_nonces: Vec<SignedNonce>,
    /// Payments on hold that lost their coins in the last 30 days.
    pub ended: Vec<EndedHold>,
    /// Which start of the phone this is ([`App::sync_age`]).
    boot: String,
    /// The account QR being scanned, for enrollment or the backup check, as
    /// far as it has been read.
    backup_scan: AccountScanner,
    backup_text: BbqrDecoder,
    /// The config exactly as last written, and its bytes. A write whose config
    /// equals this one with its due loosenings applied keeps these bytes, so
    /// settling a loosening on time never counts as an owner write.
    saved: Config,
    saved_bytes: Vec<u8>,
    /// The last signed payment that [`App::check_signed`] passed and that this
    /// phone may send ([`App::to_send`]). Not stored: after a restart the
    /// signer's result is checked again first.
    sendable: Option<(Txid, Vec<u8>)>,
    /// Something still waited by the count that is saved: its end must be saved
    /// too, or a restart of the phone takes it back.
    owed: bool,
}

/// The [`Store`] the state methods commit through.
struct Commit<'a, S: Sink> {
    sink: &'a mut S,
    enroll: &'a Option<EnrollRecord>,
    extras: &'a [Extra],
    backup: Option<BackupRecord>,
    public_keys: &'a [Bytes],
    signed_nonces: &'a [SignedNonce],
    ended: &'a [EndedHold],
    saved: &'a Config,
    saved_bytes: &'a [u8],
    /// The rules' clock of this write, `min(now, mtp)`; 0 for a write made
    /// without chain data (enroll, cancel, remove payee), which settles
    /// nothing new.
    rule_now: u64,
    /// The config written by the last successful commit, if it changed.
    wrote: Option<(Config, Vec<u8>)>,
    /// A commit succeeded, so the extras passed in are now on disk.
    ok: bool,
}

impl<S: Sink> Store for Commit<'_, S> {
    type Error = String;
    fn commit(&mut self, s: &State) -> Result<(), String> {
        let cfg = Config::of(self.enroll, s);
        // Not an owner write: the saved config with some of its pending
        // loosenings settled, in order of their due times. Each was
        // authenticated when it was scheduled, and State decides when one is
        // due (on min(now, mtp)); an earlier ledger write may already have
        // settled some of them, and the clock may since have moved. Anything
        // else (a payee, a rule, a different pending list) is an owner write.
        let unchanged = {
            let mut base = State::new(self.saved.rules.clone());
            base.payees = self.saved.payees.clone();
            base.window = self.saved.window;
            base.pending = self.saved.pending.clone();
            // Each checkpoint is a rules-clock reading at which a prefix of
            // the saved, already authenticated pending list is due. Both
            // clocks are set to it (Clocks::new(t, t)) because only the rules'
            // clock min(phone, mtp) decides what is due; nothing is dated here.
            let mut clocks: Vec<u64> = base.pending.iter().map(|(t, _)| *t).collect();
            clocks.push(self.rule_now);
            self.saved.enroll == *self.enroll
                && (cfg == *self.saved
                    || clocks
                        .iter()
                        .any(|&t| cfg == Config::of(self.enroll, &base.settled(Clocks::new(t, t)))))
        };
        let extras: Vec<Extra> = self
            .extras
            .iter()
            .filter(|e| s.approvals.iter().any(|a| a.txid == e.txid))
            .cloned()
            .collect();
        let ledger = ledger_encode(&s.approvals, &s.spent, &s.given_out, &extras, self.backup.as_ref(), self.public_keys, self.signed_nonces, self.ended, s.timer.as_ref());
        let ledger = ledger_with_replaced(&ledger, &s.replaced)?;
        if unchanged {
            self.sink.write(self.saved_bytes, false, &ledger)?;
        } else {
            let bytes = config_encode(&cfg);
            self.sink.write(&bytes, true, &ledger)?;
            self.wrote = Some((cfg, bytes));
        }
        self.ok = true;
        Ok(())
    }
}

fn state_err(e: StateError<String>, n: Network) -> Value {
    match e {
        StateError::NotApprovable(d, fs) => json!({
            "result": "refused",
            "decision": describe::decision_name(d),
            "tampering": fs.iter().any(Finding::is_tampering),
            "findings": fs.iter().map(|f| describe::finding(f, n)).collect::<Vec<_>>(),
        }),
        StateError::Store(e) => json!({"result": "error", "error": format!("Not saved: {e:?}")}),
        StateError::TooEarly { release_at } => {
            json!({"result": "too_early", "release_at": release_at})
        }
        StateError::ClockAhead => json!({
            "result": "error",
            "error": "ClockAhead",
            "message": describe::CLOCK_AHEAD,
        }),
        StateError::NonStandardScript => json!({
            "result": "error",
            "error": "NonStandardScript",
            "message": "Bitcoin has not activated this address type (only standard P2WPKH, P2WSH, P2TR, P2PKH and P2SH addresses are accepted), so anyone could take coins sent there and Aegis will not pay it.",
        }),
        StateError::NoReceiveAddress => json!({
            "result": "error",
            "error": "NoReceiveAddress",
            "message": describe::NO_RECEIVE_ADDRESS,
        }),
        other => json!({"result": "error", "error": format!("{other:?}")}),
    }
}

// ---------------------------------------------------------------- Enrollment (§4.1)

/// Read the descriptor of the account already enrolled. It says what it said
/// when it was saved, so this refuses nothing that an earlier version of the
/// app accepted: its owner would lose every record with it. A new account goes
/// through [`new_account`].
pub fn parse_descriptor(d: &str, network: Network) -> R<Enrollment> {
    let (e, branches) = read_line(d.trim()).map_err(|e| e.to_string())?;
    if branches == Branches::Change {
        return Err(DescriptorError::ChangeOnly.to_string());
    }
    supported(&e, network).map_err(|e| e.to_string())?;
    Ok(e)
}

/// Read the account to enroll from typed or pasted text (§4.1), with the one
/// line to save for it: the text itself, or the descriptor that a bare key or
/// two lines stand for. That line is read back here as a restart will read it,
/// so nothing is saved that would not open again.
fn new_account(text: &str, network: Network) -> R<(Enrollment, String)> {
    let e = read_account(text).map_err(|e| e.to_string())?;
    supported(&e, network).map_err(|e| e.to_string())?;
    let typed = Some(text.trim().to_string()).filter(|t| !t.starts_with('['));
    let opens = |line: &String| parse_descriptor(line, network).as_ref() == Ok(&e);
    let line = typed.into_iter().chain(enrollable(&e)).find(opens);
    line.map(|l| (e, l)).ok_or_else(|| "This account cannot be saved.".into())
}

/// The account as one descriptor line for the Account screen, or `None` for a
/// script type version 1 does not support. Saving it checks the rest.
fn enrollable(e: &Enrollment) -> Option<String> {
    let wrap = match e.kind {
        ScriptKind::P2wpkh => "wpkh",
        ScriptKind::P2tr => "tr",
        _ => return None,
    };
    let x = &e.xpub;
    let mut raw = x.version.to_vec();
    raw.push(x.depth);
    raw.extend_from_slice(&x.parent_fingerprint);
    raw.extend_from_slice(&x.child_number.to_be_bytes());
    raw.extend_from_slice(&x.chain_code);
    raw.extend_from_slice(&x.key);
    let mut origin = hex(&e.fingerprint);
    for step in &e.account_path {
        // Both readers accept hardened steps only.
        origin.push_str(&format!("/{}h", step & !H));
    }
    Some(format!("{wrap}([{origin}]{})", base58check_encode(&raw)))
}

/// One frame of an account shown by a signer or wallet.
enum AccountFrame {
    Incomplete { received: usize, expected: Option<usize> },
    /// Not an account this app reads, with a reason that repeats nothing scanned.
    Unread(Option<String>),
    /// An account description, but not a complete or clear one (§4.1).
    Refused(DescriptorError),
    Accounts(Vec<Enrollment>),
}

impl AccountFrame {
    /// The scanner's answer to a frame that gave no account yet.
    fn answer(self) -> Value {
        match self {
            AccountFrame::Incomplete { received, expected } => {
                json!({"state": "incomplete", "received": received, "expected": expected})
            }
            AccountFrame::Unread(Some(e)) => json!({"state": "error", "error": format!("{UNREAD} ({e}).")}),
            AccountFrame::Refused(e) => json!({"state": "error", "error": format!("{UNREAD}. {e}")}),
            _ => json!({"state": "error", "error": format!("{UNREAD}.")}),
        }
    }
}

const UNREAD: &str = "Aegis could not read an account from this code";

/// Every account in a signer's export, supported by version 1 or not, so a
/// restore of another script type is named instead of refused (§4.5).
fn restored_accounts(a: &EnrolledAccount) -> R<Vec<Enrollment>> {
    a.descriptors
        .iter()
        .map(|d| {
            Ok(Enrollment {
                kind: kind_of(d.script),
                xpub: Xpub::parse(&d.xpub).map_err(|e| format!("Bad extended key: {e:?}"))?,
                fingerprint: d.master_fingerprint,
                account_path: d.account_path.clone(),
            })
        })
        .collect()
}

// ---------------------------------------------------------------- App

/// One decoded PSBT, or the decision and reason it failed to decode.
fn decoded(bytes: &[u8]) -> Result<Psbt, Value> {
    match decode(bytes) {
        DecodeResult::Ok(p) => Ok(p),
        DecodeResult::Malformed(m) => Err(json!({
            "decision": "REJECT",
            "findings": [describe::malformed(&m)],
        })),
        DecodeResult::Unsupported(v) => Err(json!({
            "decision": "HOLD",
            "findings": [format!("PSBT version {v} is not supported.")],
        })),
    }
}

fn summary_json(s: &Summary, relay_error: Option<String>) -> Value {
    let n = s.network;
    json!({
        "decision": describe::decision_name(s.decision),
        "tampering": s.findings.iter().any(Finding::is_tampering),
        "findings": s.findings.iter().map(|f| describe::finding(f, n)).collect::<Vec<_>>(),
        "network": network_name(n),
        "txid": txid_display(&s.txid),
        "outputs": s.outputs.iter().map(|o| json!({
            "role": match &o.role {
                Role::Payee(_) => "payee",
                Role::Change(_) => "change",
                Role::SelfOut(_) => "self",
                Role::Unknown => "unknown",
            },
            "name": match &o.role { Role::Payee(n) => Some(shown(n)), _ => None },
            "index": match &o.role { Role::Change(i) | Role::SelfOut(i) => Some(*i), _ => None },
            "sats": o.sats,
            "btc": o.btc,
            "address": o.address,
            "address_grouped": o.address_grouped,
        })).collect::<Vec<_>>(),
        "inputs": s.inputs.iter().map(|i| json!({
            "outpoint": format!("{}:{}", i.txid_display, i.outpoint.vout),
            "sats": i.sats,
            // False: the wallet's claim, which no previous transaction backs
            // (§5.1#2 allows that for Taproot inputs alone).
            "verified": i.source == Some(FundingSource::Verified),
        })).collect::<Vec<_>>(),
        "fee": s.fee,
        "vsize": s.vsize,
        "fee_rate": s.fee_rate,
        "debit": s.debit,
        // Later than any clock can show, all the same.
        "release_time": s.release_time.map(|t| u64::try_from(t).unwrap_or(u64::MAX)),
        "relay_error": relay_error,
    })
}

/// The outputs a signer shows as an address, which the owner compares (§6):
/// everything but change.
fn brief(s: &Summary) -> Vec<BriefLine> {
    s.outputs
        .iter()
        .filter_map(|o| {
            let name = match &o.role {
                Role::Payee(n) => shown(n),
                Role::SelfOut(i) => format!("To yourself, receive address {i}"),
                Role::Change(_) | Role::Unknown => return None,
            };
            Some(BriefLine {
                name,
                sats: o.sats,
                address: o.address_grouped.clone().unwrap_or_default(),
            })
        })
        .collect()
}

fn brief_json(b: &[BriefLine]) -> Vec<Value> {
    b.iter().map(|b| json!({"name": b.name, "sats": b.sats, "address": b.address})).collect()
}

/// Whether a payment that the rules let through (`d`) is held all the same:
/// another one that spends its coins is in a block.
fn replaced(chain: &ChainInput, p: &Psbt, d: Decision) -> bool {
    matches!(d, Decision::Matched | Decision::Wait)
        && State::replaced_on_chain(&chain.spends, &p.txid, p.inputs.iter().map(|i| &i.prevout)).is_some()
}

/// Whether every sign of tampering is about an output in `far`. The phone
/// derived those addresses itself, so they are the owner's, and a wallet
/// with a wider gap limit picks such a one by itself (§5.3). The payment
/// stays refused.
fn only_far(far: &[FarChange], ctx: &aegis_check::rules::Context, p: &Psbt) -> bool {
    located_findings(ctx, p).iter().filter(|(_, f)| f.is_tampering()).all(|(at, _)| match at {
        Place::Output(n) => p.outputs.get(*n).is_some_and(|o| far.iter().any(|f| f.script == o.txout.script)),
        _ => false,
    })
}

/// Whether the only thing against `p` is a lock that counts blocks, and the
/// newest block the phone knows is more than a minute old. Wallets set such a
/// lock to the newest block, so one that came since the last sync looks like a
/// lock that has not ended (§5.2). The app then syncs once and checks again.
fn old_tip(ctx: &aegis_check::rules::Context, p: &Psbt, s: &Summary) -> bool {
    let age = ctx.now.checked_sub(ctx.chain.synced_at);
    let blocks = |o: &aegis_check::rules::OutPoint| p.inputs.iter().filter(|i| i.prevout == *o).all(|i| i.sequence & TIME_LOCK == 0);
    let mut against = s.findings.iter().filter(|f| matches!(f.severity(), Decision::Reject | Decision::Hold)).peekable();
    age.is_none_or(|a| a > Need::Release.max_age())
        && against.peek().is_some()
        && against.all(|f| match f {
            Finding::LocktimeNotAllowed => p.locktime < 500_000_000 && u64::from(p.locktime) > ctx.chain.tip,
            Finding::RelativeTimelock(o) => blocks(o),
            _ => false,
        })
}

/// BIP 68: the bit of a sequence that makes its lock one of time, not blocks.
const TIME_LOCK: u32 = 1 << 22;

/// The transaction in what a signer returned, without its signatures.
fn unsigned(returned: &[u8]) -> Option<Tx> {
    if returned.starts_with(b"psbt\xff") {
        return decoded(returned).ok().map(|p| unsigned_tx(&p));
    }
    let mut t = parse_tx(returned, true).ok()?;
    for i in &mut t.inputs {
        i.script_sig.clear();
        i.witness.clear();
    }
    Some(t)
}

/// An own change address past the change window that an output pays.
struct FarChange {
    script: Bytes,
    index: u32,
    /// The change window that reaches it.
    reaches: u32,
}

/// What a refusal says of the owner's own addresses past the window.
struct FarNotes {
    /// They are its only sign of tampering, so it is none ([`only_far`]).
    harmless: bool,
    notes: Vec<String>,
}

impl FarNotes {
    fn add_to(self, v: &mut Value) {
        if self.harmless {
            v["tampering"] = json!(false);
        }
        if let Some(f) = v["findings"].as_array_mut() {
            f.extend(self.notes.into_iter().map(|t| json!(t)));
        }
    }
}

fn hold(reason: &str) -> Value {
    json!({"result": "refused", "decision": "HOLD", "findings": [reason], "tampering": false})
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Action<'a> {
    /// With the decision the owner was shown, if known, and whether this phone
    /// built the payment (§3.5).
    Confirm { shown: Option<&'a str>, built: bool },
    Release,
    Redisplay,
}

/// Whether anything in `s` still waits or counts on the timer.
fn counts(s: &State) -> bool {
    s.waiting() || s.counting()
}

impl App {
    /// Open from the two documents as last written, or a fresh install.
    pub fn open(config: Option<&[u8]>, ledger: Option<&[u8]>) -> R<App> {
        if config.is_some() != ledger.is_some() {
            return Err("config and ledger must be restored together".into());
        }
        let saved = match config {
            Some(b) => config_decode(b)?,
            None => Config {
                enroll: None,
                payees: Vec::new(),
                rules: default_rules(),
                window: State::new(default_rules()).window,
                pending: Vec::new(),
            },
        };
        let saved_bytes = config.map(<[u8]>::to_vec).unwrap_or_else(|| config_encode(&saved));
        let (approvals, spent, given_out, extras) = match ledger {
            Some(b) => ledger_decode(b)?,
            None => Default::default(),
        };
        let backup = ledger.map(ledger_backup).transpose()?.flatten();
        let public_keys = ledger.map(ledger_public_keys).transpose()?.unwrap_or_default();
        let signed_nonces = ledger.map(ledger_signed_nonces).transpose()?.unwrap_or_default();
        let ended = ledger.map(ledger_ended).transpose()?.unwrap_or_default();
        let enrollment = saved
            .enroll
            .as_ref()
            .map(|e| parse_descriptor(&e.descriptor, e.network))
            .transpose()?;
        let mut state = State::new(saved.rules.clone());
        state.payees = saved.payees.clone();
        state.window = saved.window;
        state.pending = saved.pending.clone();
        state.approvals = approvals;
        state.spent = spent;
        state.replaced = ledger.map(ledger_replaced).transpose()?.unwrap_or_default();
        state.given_out = given_out;
        state.timer = ledger.map(ledger_timer).transpose()?.flatten();
        Ok(App {
            enroll: saved.enroll.clone(),
            enrollment,
            state,
            extras,
            backup,
            public_keys,
            signed_nonces,
            ended,
            boot: String::new(),
            backup_scan: AccountScanner::new(),
            backup_text: BbqrDecoder::for_text(),
            saved,
            saved_bytes,
            sendable: None,
            owed: false,
        })
    }

    /// [`App::open`] with the phone's running timer: `uptime` is the seconds
    /// since the phone started, sleep included, and `boot` tells this start from
    /// the others; empty if it is not known, and then the age of no sync is. The app always opens this way. Without it, as in tests of the
    /// clocks alone, no wait and no age reads the timer.
    pub fn open_at(config: Option<&[u8]>, ledger: Option<&[u8]>, uptime: u64, boot: &str) -> R<App> {
        let mut app = App::open(config, ledger)?;
        app.boot = boot.into();
        app.owed = app.state.timer.is_some() && counts(&app.state);
        app.state.timer.get_or_insert_with(|| Timer::new(uptime)).advance(uptime);
        Ok(app)
    }

    /// Bring the timer up to date, before anything that reads or writes. While
    /// the app is open the phone has not restarted, so a lower reading than the
    /// last is wrong. It is ignored, and nobody is told: waits only get longer.
    pub fn tick(&mut self, uptime: u64) {
        if let Some(t) = self.state.timer.as_mut().filter(|t| uptime >= t.uptime) {
            t.advance(uptime);
        }
    }

    /// Save the timer's count, so that a restart loses little of a wait. Every
    /// other write saves it too. Writes nothing while nothing needs the count and
    /// the end of every wait is saved.
    pub fn save_timer<S: Sink>(&mut self, sink: &mut S) -> Value {
        let needed = self.state.timer.is_some() && (counts(&self.state) || self.owed);
        if needed {
            if let Err(e) = self.rewrite(sink, self.extras.clone()) {
                return json!({"result": "error", "error": format!("Not saved: {e:?}")});
            }
        }
        json!({"result": "ok", "saved": needed})
    }

    fn network(&self) -> Network {
        self.enroll
            .as_ref()
            .map(|e| e.network)
            .unwrap_or(Network::Regtest)
    }

    /// Run a state transition through a [`Commit`], then remember the config it
    /// wrote. The extras passed are what the commit persists.
    fn with_store<S: Sink, T>(
        &mut self,
        sink: &mut S,
        rule_now: u64,
        extras: Vec<Extra>,
        f: impl FnOnce(&mut State, &mut Commit<'_, S>) -> T,
    ) -> T {
        let mut st = self.state.clone();
        let mut c = Commit {
            sink,
            enroll: &self.enroll,
            extras: &extras,
            backup: self.backup,
            public_keys: &self.public_keys,
            signed_nonces: &self.signed_nonces,
            ended: &self.ended,
            saved: &self.saved,
            saved_bytes: &self.saved_bytes,
            rule_now,
            wrote: None,
            ok: false,
        };
        let out = f(&mut st, &mut c);
        let (wrote, ok) = (c.wrote.take(), c.ok);
        // `st` changes only when a commit succeeds; so do the stored extras.
        if ok {
            self.owed = counts(&st);
            self.extras = extras
                .into_iter()
                .filter(|e| st.approvals.iter().any(|a| a.txid == e.txid))
                .collect();
        }
        self.state = st;
        if let Some((cfg, bytes)) = wrote {
            self.saved = cfg;
            self.saved_bytes = bytes;
        }
        out
    }

    /// Save without a change to the state, as after the enrollment.
    fn rewrite<S: Sink>(&mut self, sink: &mut S, extras: Vec<Extra>) -> R<()> {
        self.with_store(sink, 0, extras, |st, c| c.commit(st))
    }

    /// Record an imported chain snapshot's spends at once, so the ledger
    /// (rollback-protected by the Vault) keeps them even if an older sealed
    /// chain copy is put back later. Nothing to record before enrollment.
    pub fn observe_chain<S: Sink>(&mut self, sink: &mut S, chain: &ChainInput, now: u64) -> Value {
        if self.enrollment.is_none() {
            return json!({"result": "ok"});
        }
        if let Err(e) = self.observe(sink, chain, now) {
            return e;
        }
        json!({"result": "ok"})
    }

    /// The last step before a freeze is lifted (§5.6), on the state restored from
    /// the file: `json` must be a sync from the last hour that covers this account
    /// and its window, as for dating a record, and its spends are recorded.
    pub fn recover<S: Sink>(&mut self, sink: &mut S, json: &str, now: u64) -> Value {
        let error = |e: &str| json!({"result": "error", "error": e});
        // `freshChain` in PersistenceSpec.lean, on the times as stored. The hour is in `dated_chain`.
        let fresh = codec::chain_parse(json).is_ok_and(|c| (1..=c.chain.synced_at).contains(&c.chain.mtp) && c.chain.synced_at <= now);
        match self.dated_chain(json, now) {
            Ok(_) if !fresh => error("The times of the last block, the sync and the phone clock do not fit together. Check the phone clock, then sync again."),
            Ok(c) => self.observe_chain(sink, &c, now),
            Err(e) => error(&e),
        }
    }

    /// Record the chain's spends of approved inputs (§5.5) before acting on
    /// approvals, so a payment replaced or mined on chain cannot be shown again.
    /// Record the keys it proves to be public (§4.6) as well.
    fn observe<S: Sink>(&mut self, sink: &mut S, chain: &ChainInput, now: u64) -> Result<(), Value> {
        let n = self.network();
        let had = self.public_keys.len();
        let known: BTreeSet<Bytes> = self.public_keys.iter().cloned().collect();
        let seen = self.snapshot(chain).iter().flat_map(keys_to_record).filter(|s| !known.contains(s)).collect::<Vec<_>>();
        self.public_keys.extend(seen);
        let keys = self.public_keys.len() > had;
        // Without a spend there is still a record to forget at the end of its 30 days.
        let live = |a: &ApprovalRecord| matches!(a.status, Status::Held | Status::Released);
        if chain.spends.is_empty() && !keys && self.state.approvals.iter().all(live) {
            return Ok(());
        }
        let extras = self.extras.clone();
        let (clocks, clock) = (Clocks::new(now, chain.chain.mtp), now.min(chain.chain.mtp));
        let ended = self.ended.clone();
        self.ended.retain(|e| now < e.confirmed_at.saturating_add(30 * DAY));
        let lost = |a: &&ApprovalRecord| a.status == Status::Held && State::replaced_on_chain(&chain.spends, &a.txid, &a.inputs).is_some_and(|n| n >= RELEASE_CONFIRMATIONS);
        self.ended.extend(self.state.approvals.iter().filter(lost).map(|a| EndedHold { confirmed_at: a.confirmed_at, scripts: a.paid.iter().map(|p| p.script.clone()).collect() }));
        // One write for all, also when no spend is new to the state.
        let r = self.with_store(sink, clock, extras, |st, c| {
            st.observe_spends(c, &chain.spends, clocks)?;
            if keys && !c.ok {
                c.commit(st).map_err(StateError::Store)?;
            }
            Ok(())
        });
        if r.is_err() {
            self.public_keys.truncate(had);
            self.ended = ended;
        }
        r.map_err(|e| state_err(e, n))
    }

    /// Read chain JSON for this account. A snapshot the app's chain source
    /// made for another account or network is refused, and one that did not
    /// scan the whole active window reads as never synced, so checks HOLD
    /// until the next sync (§5.3, §5.5). An imported file has no origin and
    /// is trusted as it is, so only a regtest account takes it.
    pub fn chain(&self, json: &str, now: u64) -> R<ChainInput> {
        let (mut c, origin) = codec::chain_parse_origin(json)?;
        let head = ChainHead { origin, tip: c.chain.tip, mtp: c.chain.mtp, synced_at: c.chain.synced_at, began: c.began.clone(), recent: Recent::default() };
        c.chain.synced_at = self.synced_at(&head, now, self.state.timer.as_ref().map(|t| t.uptime))?;
        Ok(c)
    }

    /// When the snapshot of `head` counts as synced, on the phone clock `now`;
    /// 0 for never. An error if it is not this account's.
    fn synced_at(&self, head: &ChainHead, now: u64, uptime: Option<u64>) -> R<u64> {
        let mut at = head.synced_at;
        if let Some(o) = &head.origin {
            if self.enroll.as_ref().map(codec::account_tag).as_ref() != Some(&o.account) {
                return Err("The chain data is for another account. Sync again.".into());
            }
            let w = self.state.settled(Clocks::new(now, head.mtp)).window;
            if w.external > o.window.external || w.internal > o.window.internal {
                at = 0;
            }
        } else if self.enroll.as_ref().is_some_and(|e| e.network != Network::Regtest) {
            return Err("The chain data was not synced for this account. Sync again.".into());
        }
        // The phone clock can be set back, or have been ahead at the sync, and
        // an old snapshot then looks new (§5.5). One of unknown age counts as
        // older than a day, so that its history still serves.
        if let Some(uptime) = uptime {
            let age = self.ran_since(&head.began, uptime).unwrap_or(DAY + 1);
            at = at.min(now.saturating_sub(age));
        }
        Ok(at)
    }

    /// The seconds since the sync began, on the phone's running time, which
    /// nobody can set. `None` if the phone has started again since: how long it
    /// was off is not known.
    fn ran_since(&self, began: &Option<(String, u64)>, uptime: u64) -> Option<u64> {
        ran_since(began, &self.boot, uptime)
    }

    fn sync_age(&self, chain: &ChainInput) -> Option<u64> {
        self.ran_since(&chain.began, self.state.timer.as_ref()?.uptime)
    }

    /// Whether `chain`, as [`App::chain`] read it, may date a record. The phone
    /// clock cannot show that: set back to the time of an old snapshot, it makes
    /// that snapshot look new, and a record dated then has its waiting period
    /// already behind it (§3.1). Nor can one that did not cover the window in
    /// force: it may not know which addresses are used. The age is the later of
    /// the two clocks', as at a check, so that nothing is dated on data that the
    /// checker calls old.
    fn dates(&self, chain: &ChainInput, now: u64) -> bool {
        let at = chain.chain.synced_at;
        let new = |age: Option<u64>| age.is_some_and(|a| a <= Need::Date.max_age());
        at != 0 && new(self.sync_age(chain)) && new(now.checked_sub(at))
    }

    /// [`App::chain`] for what may only be done on a sync from the last hour:
    /// Confirm, adding a payee and the release of a hold.
    pub fn dated_chain(&self, json: &str, now: u64) -> R<ChainInput> {
        if json.is_empty() {
            return Err(NOT_DATED.into());
        }
        self.chain(json, now).and_then(|c| if self.dates(&c, now) { Ok(c) } else { Err(NOT_DATED.into()) })
    }

    /// How new the stored snapshot is, from its [`ChainHead::text`]: for every
    /// [`Need`] whether it will do, and a line for the owner. `uptime` is asked
    /// for, as the timer stands still while the app may not act.
    pub fn chain_status(&self, head: &str, now: u64, uptime: u64) -> Value {
        let head = ChainHead::parse(head).ok();
        let at = head.as_ref().and_then(|h| self.synced_at(h, now, Some(uptime)).ok()).filter(|at| *at != 0);
        let ran = head.as_ref().and_then(|h| self.ran_since(&h.began, uptime));
        // `at` is the older of the two clocks' readings already.
        let age = at.map(|at| now.saturating_sub(at));
        let fits = |n: Need| match n {
            Need::Check => age.is_some_and(|a| a <= n.max_age()),
            Need::Date | Need::Release => ran.is_some() && age.is_some_and(|a| a <= n.max_age()),
        };
        json!({
            "result": "ok",
            "check": fits(Need::Check),
            "date": fits(Need::Date),
            "release": fits(Need::Release),
            "summary": match (&head, age, ran) {
                (Some(h), Some(age), Some(_)) => format!("Tip {}, synced {} min ago", h.tip, age / 60),
                _ => "Chain data out of date. Sync again.".into(),
            },
        })
    }

    /// The chain data [`App::receive`] takes, from the app's snapshot or an
    /// empty string. The Receive screen works without a sync and warns, so a
    /// snapshot that is not this account's reads as none. Unreadable data is an
    /// error.
    pub fn receive_chain(&self, json: &str, now: u64) -> R<Option<ChainInput>> {
        if json.is_empty() {
            return Ok(None);
        }
        match self.chain(json, now) {
            Ok(c) => Ok(Some(c)),
            Err(_) => codec::chain_parse(json).map(|_| None),
        }
    }

    /// The account and window a sync must cover: the active window, and any
    /// wider one that is waiting to take effect. It looks for change at least
    /// 20 ahead, further than new change may go, so that it finds the coins of a
    /// wallet that left a longer gap.
    pub fn sync_plan(&self) -> R<crate::sync::Plan> {
        let e = self.enroll.as_ref().ok_or("Enroll an account first.")?;
        let mut window = self.state.window;
        window.internal = window.internal.max(SCAN_CHANGE);
        for (_, s) in &self.state.pending {
            match s {
                Setting::Window(Chain::External, w) => window.external = window.external.max(*w),
                Setting::Window(Chain::Internal, w) => window.internal = window.internal.max(*w),
                _ => {}
            }
        }
        Ok(crate::sync::Plan { enroll: e.clone(), window })
    }

    /// The wallet's history in `chain`, for §4.6; `None` without one.
    fn snapshot(&self, chain: &ChainInput) -> Option<Snapshot> {
        chain.snapshot(self.network())
    }

    /// `txid` is the payment that the rules will read.
    fn external(&self, chain: &ChainInput, now: u64, intended: Option<Intended>, txid: &Txid) -> R<External> {
        let e = self
            .enrollment
            .as_ref()
            .ok_or("Enroll an account first.")?;
        let mut account: Account = e.account(chain.highest_used, self.state.settled(Clocks::new(now, chain.chain.mtp)).window);
        if let Some(name) = self.state.own_payee(&account) {
            return Err(describe::own_payee(name));
        }
        // A payment to its own change address does not bring that back into reach.
        let own = self.state.own_scripts(txid);
        account.drop_late_paid(&chain.chain.used, own);
        let others: Vec<_> = chain.chain.used.iter().filter(|s| !own.contains(s)).cloned().collect();
        account.drop_lost_change(&others);
        Ok(External {
            now,
            account,
            chain: chain.chain.clone(),
            outgoing: self.snapshot(chain).map(|s| s.outgoing()).unwrap_or_default(),
            intended,
        })
    }

    fn account(&self, highest_used: PerChain<Option<u32>>, clocks: Clocks) -> R<Account> {
        let e = self
            .enrollment
            .as_ref()
            .ok_or("Enroll an account first.")?;
        // Every index from zero up to the chain's highest used index plus the
        // window, as at a check.
        Ok(e.account(highest_used, self.state.settled(clocks).window))
    }

    // ------------------------------------------------------------ Enrollment

    /// `_now` is unused: enrollment dates nothing and settles nothing.
    pub fn enroll<S: Sink>(&mut self, sink: &mut S, descriptor: &str, network: Network, _now: u64) -> Value {
        let (e, line) = match new_account(descriptor, network) {
            Ok(x) => x,
            Err(e) => return json!({"result": "error", "error": e}),
        };
        // A cancelled payment is no approval. Its record stays, and counts again
        // if its account is enrolled again and the payment turns up on chain.
        if !self.state.payees.is_empty() {
            return json!({"result": "error", "error": "Remove every payee before enrolling another account."});
        }
        if self.state.approvals.iter().any(|a| a.status != Status::Cancelled) {
            return json!({"result": "error", "error": describe::ACCOUNT_IN_USE});
        }
        let before = (self.enroll.clone(), self.enrollment.clone(), self.backup);
        self.enroll = Some(EnrollRecord {
            descriptor: line,
            network,
        });
        self.enrollment = Some(e);
        // A backup check, or a scan for one, is about the account it was
        // started for.
        self.backup = None;
        self.backup_reset();
        let extras = self.extras.clone();
        match self.rewrite(sink, extras) {
            Ok(()) => json!({"result": "ok"}),
            Err(err) => {
                (self.enroll, self.enrollment, self.backup) = before;
                json!({"result": "error", "error": format!("Not saved: {err}")})
            }
        }
    }

    // ------------------------------------------------------------ Backup check (§4.5)

    /// Start the backup check's scan again. A scan left unfinished is neither
    /// a pass nor a fail, and records nothing.
    pub fn backup_reset(&mut self) {
        self.backup_scan.reset();
        self.backup_text = BbqrDecoder::for_text();
    }

    /// Read one QR frame of an account: a UR export in one or many frames, or
    /// descriptor text (one line, or separate `/0/*` and `/1/*` lines) from a
    /// plain QR or a BBQr `U` series. After a complete one the next frame
    /// starts a new scan.
    fn account_frame(&mut self, frame: &str) -> AccountFrame {
        let trimmed = frame.trim();
        let is_ur = trimmed.get(..3).is_some_and(|p| p.eq_ignore_ascii_case("ur:"));
        let read = if is_ur {
            self.backup_text = BbqrDecoder::for_text();
            match self.backup_scan.receive(frame) {
                Ok(AccountProgress::Incomplete { received, expected }) => {
                    return AccountFrame::Incomplete { received, expected };
                }
                Ok(AccountProgress::Complete(a)) => restored_accounts(&a).map_err(|_| None),
                Err(e) => return AccountFrame::Unread(Some(format!("{e:?}"))),
            }
        } else if is_bbqr(trimmed) {
            self.backup_scan.reset();
            match self.backup_text.receive(trimmed) {
                Ok(()) => match self.backup_text.result() {
                    None => {
                        let (received, expected) = match self.backup_text.progress() {
                            Some((r, e)) => (r, Some(e)),
                            None => (0, None),
                        };
                        return AccountFrame::Incomplete { received, expected };
                    }
                    Some((_, bytes)) => core::str::from_utf8(bytes)
                        .map_err(|_| None)
                        .and_then(|t| read_account(t).map(|e| vec![e]).map_err(Some)),
                },
                Err(e) => {
                    if e == BbqrError::Mismatch {
                        self.backup_text = BbqrDecoder::for_text();
                    }
                    return AccountFrame::Unread(Some(format!("{e:?}")));
                }
            }
        } else {
            read_account(frame).map(|e| vec![e]).map_err(Some)
        };
        self.backup_reset();
        match read {
            Ok(a) => AccountFrame::Accounts(a),
            // `Script`: not a descriptor at all.
            Err(None | Some(DescriptorError::Script)) => AccountFrame::Unread(None),
            Err(Some(e)) => AccountFrame::Refused(e),
        }
    }

    /// Feed one QR frame of the account to enroll (§4.1). Answers in the
    /// scanner's shape: `{"state": "incomplete", "received", "expected"}`,
    /// `{"state": "error", "error"}`, or `{"state": "complete",
    /// "descriptors": […], "unsupported": […]}` with one line per account
    /// version 1 supports, and the types of the others so that the screen can
    /// name them. "descriptors" may be empty. Changes nothing: the owner picks
    /// one and saves it with an unlock.
    pub fn enroll_frame(&mut self, frame: &str) -> Value {
        let accounts = match self.account_frame(frame) {
            AccountFrame::Accounts(a) => a,
            other => return other.answer(),
        };
        let descriptors: Vec<String> = accounts.iter().filter_map(enrollable).collect();
        let unsupported: Vec<_> = accounts
            .iter()
            .filter(|e| enrollable(e).is_none())
            .map(|e| describe::account_kind(e.kind))
            .collect();
        json!({"state": "complete", "descriptors": descriptors, "unsupported": unsupported})
    }

    /// Feed one QR frame of the account that the owner's spare signer shows
    /// after restoring the backup on it. Answers in the scanner's shape:
    /// `{"state": "incomplete", "received", "expected"}`, `{"state": "error",
    /// "error"}` (no result, nothing recorded), or `{"state": "complete",
    /// "passed", "differences", "advice", "saved"}`. A result is given even
    /// when its record cannot be saved.
    ///
    /// It reads a UR account export in one or many frames, or descriptor text
    /// (one line, or separate `/0/*` and `/1/*` lines) from a plain QR or a
    /// BBQr `U` series. A seed, a private key or recovery words are refused,
    /// and nothing scanned is repeated in an error.
    pub fn backup_frame<S: Sink>(&mut self, sink: &mut S, frame: &str, now: u64) -> Value {
        let error = |e: String| json!({"state": "error", "error": e});
        let Some(enrolled) = self.enrollment.clone() else {
            return error("Enroll an account first.".into());
        };
        let restored = match self.account_frame(frame) {
            AccountFrame::Accounts(a) => a,
            // What the signer shows is not the owner's to correct here.
            AccountFrame::Refused(_) => return error(format!("{UNREAD}.")),
            other => return other.answer(),
        };
        let n = self.network();
        let differences = match compare(n, &enrolled, &restored) {
            Ok(Outcome::Pass) => Vec::new(),
            Ok(Outcome::Fail { closest, differences }) => differences
                .iter()
                .map(|d| describe::backup_difference(*d, n, &enrolled, &restored[closest]))
                .collect(),
            Err(BackupError::Restored) => return error(format!("{UNREAD}.")),
            Err(BackupError::Enrolled) => return error("The enrolled account is damaged. Enroll it again.".into()),
        };
        let passed = differences.is_empty();
        let before = self.backup;
        self.backup = Some(BackupRecord { at: now, method: BackupMethod::SpareSigner, passed });
        let extras = self.extras.clone();
        let saved = self.rewrite(sink, extras).is_ok();
        if !saved {
            self.backup = before;
        }
        json!({
            "state": "complete",
            "passed": passed,
            "differences": differences,
            "advice": describe::backup_advice(passed),
            "saved": saved,
            "at": now,
        })
    }

    /// The recovery card's text, to save or print.
    pub fn recovery_card(&self) -> Value {
        match self.enrollment.as_ref().and_then(|e| RecoveryCard::new(self.network(), e)) {
            Some(c) => json!({"result": "ok", "card": c.to_string()}),
            None => json!({"result": "error", "error": "Enroll an account first."}),
        }
    }

    // ------------------------------------------------------------ Checks

    /// The PSBT as it is checked and stored: without the enrolled account's
    /// own `GLOBAL_XPUB` (§5.1#7).
    fn intake<'a>(&self, psbt: &'a [u8]) -> Cow<'a, [u8]> {
        match &self.enrollment {
            Some(e) => without_account_xpub(e, psbt),
            None => Cow::Borrowed(psbt),
        }
    }

    /// The summary of a scanned PSBT (§6). Changes nothing.
    pub fn check(
        &self,
        psbt: &[u8],
        chain: &ChainInput,
        now: u64,
        intended: Option<Intended>,
    ) -> Value {
        let psbt = &*self.intake(psbt);
        let p = match decoded(psbt) {
            Ok(p) => p,
            Err(v) => return v,
        };
        let left = |ctx: &aegis_check::rules::Context, s: &Summary| {
            let mut v = summary_json(s, None);
            v["left_behind"] = self.left_behind(chain, ctx, &p);
            let (conflicts, more) = self.conflicts(chain, &p);
            v["conflicts"] = json!(conflicts);
            if more > 0 {
                v["conflicts_more"] = json!(more);
            }
            self.far_notes(chain, ctx, &p, s).add_to(&mut v);
            v
        };
        let intended = self.by_stored_name(intended);
        let typed = intended.clone();
        let ext = match self.external(chain, now, intended, &p.txid) {
            Ok(e) => e,
            Err(e) => return json!({"decision": "HOLD", "findings": [e]}),
        };
        if self.cancel_only(&p.txid) {
            return hold("Instruction unavailable. Cancel the held payment.");
        }
        // Show the state Confirm will act on: Confirm records the chain's
        // spends first, which can void approvals and free cap headroom.
        let clocks = Clocks::new(now, chain.chain.mtp);
        let mut st = self.state.clone();
        if !chain.spends.is_empty()
            && st.observe_spends(&mut Preview, &chain.spends, clocks).is_err()
        {
            return hold("The chain's spends cannot be applied.");
        }
        let mut ctx = st.context(ext, &p);
        // An existing approval keeps the instruction recorded at Confirm, and
        // Confirm refuses any other. A newly typed one that differs is still
        // checked against the PSBT, so a mismatch shows as REJECT (and as
        // tampering); if the PSBT does match it, the summary holds instead of
        // showing a decision that Confirm would refuse.
        if let (Some(t), Some(a)) = (&typed, st.approval(&p.txid)) {
            if a.intended.as_ref() != Some(t) {
                ctx.intended = typed.clone();
                let s = summarize(&ctx, &p, self.network());
                if matches!(s.decision, Decision::Matched | Decision::Wait) {
                    return hold(
                        "This payment was already confirmed, but not against this payee, amount or request. \
                         Check it without them, or cancel it first.",
                    );
                }
                let mut v = left(&ctx, &s);
                v["report"] = self.refusal(s.decision, chain, now, &ctx, &p);
                return self.with_earlier(v, &st, &p, chain, now);
            }
        }
        // Confirm refuses a payment its spends already settled (Error::Spent):
        // say so here rather than show a MATCH whose Confirm must fail. After
        // the typed-intent branch above, so a differing instruction still
        // shows as REJECT and tampering.
        let status = st.approval(&p.txid).map(|a| a.status);
        match st.already_on_chain(&chain.spends, &p.txid, typed.as_ref()) {
            Some(why) if status.is_some_and(|s| s.live() || s == Status::OnChain) => return hold(why),
            _ if st.spent.contains(&p.txid) || status.is_some_and(Status::settled) => {
                return hold("This payment is already settled or invalidated on chain. It cannot be confirmed again.");
            }
            _ => {}
        }
        let mut s = summarize(&ctx, &p, self.network());
        if replaced(chain, &p, s.decision) {
            return hold(REPLACED);
        }
        if old_tip(&ctx, &p, &s) {
            let mut v = hold(describe::OLD_TIP);
            v["refresh"] = json!(true);
            return v;
        }
        s.release_time = s.release_time.map(|end| {
            u64::try_from(end).map_or(end, |end| st.settled(clocks).wait_end(&p, end, clocks).into())
        });
        let relay_error = (s.decision == Decision::Matched)
            .then(|| signing_qr(&ctx, psbt, &chain.txs).err())
            .flatten();
        let mut v = left(&ctx, &s);
        v["relay_error"] = json!(relay_error);
        // Confirm dates a new approval, and would refuse to.
        if matches!(s.decision, Decision::Matched | Decision::Wait) && status.is_none() && clocks.date().is_err() {
            v["not_now"] = json!(describe::CLOCK_AHEAD);
        }
        v["report"] = self.refusal(s.decision, chain, now, &ctx, &p);
        self.with_earlier(v, &st, &p, chain, now)
    }

    /// The report of a payment refused before signing (§7.1), or `null` if it
    /// was not refused. A timed hold is no refusal.
    fn refusal(&self, d: Decision, chain: &ChainInput, now: u64, ctx: &aegis_check::rules::Context, p: &Psbt) -> Value {
        if !matches!(d, Decision::Reject | Decision::Hold) {
            return Value::Null;
        }
        self.report(chain, now, &unsigned_tx(p), |meta, scope| build_psbt_report(ctx, p, meta, scope))
    }

    /// The report of a refused signer's return, on the payment as the checks
    /// see it now.
    fn signed_refusal(&self, txid: &Txid, chain: &ChainInput, now: u64, findings: &[SignedFinding]) -> Option<Value> {
        let extra = self.extras.iter().find(|e| e.txid == *txid)?;
        let a = extra.approved.as_ref()?;
        let p = decoded(&extra.psbt).ok()?;
        let intended = self.state.approval(txid)?.intended.clone();
        let ctx = self.state.context(self.external(chain, now, intended, &p.txid).ok()?, &p);
        Some(self.report(chain, now, a.tx(), |meta, scope| build_signed_report(&ctx, a, findings, meta, scope)))
    }

    /// Both forms of a report, as `{"default", "full"}`, or `{"error"}`; no
    /// `full` if only that one is too long. It is
    /// built with the refusal, from the same context: later, the classes of the
    /// outputs and the decision may differ. `full` holds the account details.
    fn report(&self, chain: &ChainInput, now: u64, tx: &Tx, build: impl Fn(&ReportMeta, ReportScope) -> Result<String, ReportError>) -> Value {
        const TOO_LONG: &str = "This payment is too large for a report that can be read before it is shared.";
        let Some((hash, time)) = chain.block else {
            return json!({"error": "The report names the newest block. Sync the chain, then check the payment again."});
        };
        let Some(e) = &self.enroll else {
            return json!({"error": "Enroll an account first."});
        };
        // Before the work of a report that could not be used.
        if tx.serialize_no_witness().len() > MAX_REPORT / 2 {
            return json!({"error": TOO_LONG});
        }
        let meta = ReportMeta {
            app_version: REPORT_VERSION,
            network: self.network(),
            date: now,
            chain_tip: ChainTip { height: chain.chain.tip, hash, time },
        };
        let forms = [ReportScope::Default, ReportScope::WithAccountDetails { account_descriptor: &e.descriptor }].map(|s| build(&meta, s));
        match forms {
            [Ok(d), Ok(f)] if d.len().max(f.len()) <= MAX_REPORT => json!({"default": d, "full": f}),
            // Whoever wrote the file can make `full` long with key entries.
            [Ok(d), Ok(_)] if d.len() <= MAX_REPORT => json!({"default": d}),
            [Ok(_), Ok(_)] => json!({"error": TOO_LONG}),
            [Err(e), _] | [_, Err(e)] => json!({"error": e.to_string()}),
        }
    }

    /// The coins `p` would leave on the addresses it spends from (§4.6), or
    /// `null` when there are none. Information only: no decision reads it.
    fn left_behind(&self, chain: &ChainInput, ctx: &aegis_check::rules::Context, p: &Psbt) -> Value {
        let Some(s) = self.snapshot(chain) else {
            return json!({"note": describe::LEFT_BEHIND_UNKNOWN});
        };
        let funding = input_funding(ctx, p);
        let inputs = p.inputs.iter().zip(&funding).filter_map(|(i, f)| Some((i.prevout, f.as_ref()?.txout.script.as_slice())));
        let left = coins_left_behind(&s, inputs);
        if left.is_empty() {
            return Value::Null;
        }
        let n = self.network();
        json!({
            "sats": left.iter().map(|l| l.amount).fold(0u128, u128::saturating_add).to_string(),
            "addresses": left.iter().map(|l| json!({
                "address": address(n, &l.script).map(|a| grouped(&a)),
                "sats": l.amount.to_string(),
            })).collect::<Vec<_>>(),
            "note": describe::left_behind(self.enrollment.as_ref().map(|e| e.kind)),
        })
    }

    /// What to say of an unknown output that is an own change address too far
    /// ahead (§5.3). A wallet that skipped more addresses than the change window
    /// offers such a one without any fault of the computer. Not one inside the
    /// window, which is refused because it was used, nor one that `p` spends from:
    /// no window allows those.
    fn far_change(&self, chain: &ChainInput, ctx: &aegis_check::rules::Context, p: &Psbt, s: &Summary) -> Vec<FarChange> {
        let unknown: Vec<_> = s.findings.iter().filter_map(|f| if let Finding::UnknownOutput(x) = f { Some(x) } else { None }).collect();
        let Some(e) = self.enrollment.as_ref().filter(|_| !unknown.is_empty()) else {
            return Vec::new();
        };
        let own = e.account(chain.highest_used, PerChain { external: 0, internal: FAR_CHANGE });
        let spent: Vec<_> = input_funding(ctx, p).into_iter().flatten().map(|f| f.txout.script.clone()).collect();
        // The window that reaches an address: the widest step from one paid address to the next.
        let (mut found, mut next, mut window) = (Vec::new(), 0, 0);
        for k in own.keys.iter().filter(|k| k.chain == Chain::Internal) {
            let reaches = window.max(k.index + 1 - next);
            let far = locate(&ctx.account, &k.script).is_none() && !spent.contains(&k.script) && reaches <= aegis_check::state::MAX_WINDOW;
            if far && unknown.iter().any(|u| **u == k.script) {
                found.push(FarChange { script: k.script.clone(), index: k.index, reaches });
            }
            if chain.chain.used.contains(&k.script) {
                (next, window) = (k.index + 1, reaches);
            }
        }
        found
    }

    /// What to add to a refusal of `p` for the owner's own addresses past the window.
    fn far_notes(&self, chain: &ChainInput, ctx: &aegis_check::rules::Context, p: &Psbt, s: &Summary) -> FarNotes {
        let far = self.far_change(chain, ctx, p, s);
        let change = far.iter().map(|f| describe::far_change(self.network(), &f.script, f.index, f.reaches));
        FarNotes {
            harmless: !far.is_empty() && only_far(&far, ctx, p),
            notes: change.chain(self.far_inputs(chain, ctx, p, s)).collect(),
        }
    }

    /// What to say of an input that is the owner's, but past the address window,
    /// so that the rules do not know it (§5.3).
    fn far_inputs(&self, chain: &ChainInput, ctx: &aegis_check::rules::Context, p: &Psbt, s: &Summary) -> Vec<String> {
        let unknown: Vec<_> = s.findings.iter().filter_map(|f| if let Finding::InputNotOwned(o) = f { Some(o) } else { None }).collect();
        let Some(e) = self.enrollment.as_ref().filter(|_| !unknown.is_empty()) else {
            return Vec::new();
        };
        let most = aegis_check::state::MAX_WINDOW;
        let own = e.account(chain.highest_used, PerChain { external: most, internal: most });
        let funds = input_funding(ctx, p);
        let named = p.inputs.iter().zip(&funds).filter(|(i, _)| unknown.contains(&&i.prevout)).filter_map(|(i, f)| {
            let k = own.keys.iter().find(|k| Some(&k.script) == f.as_ref().map(|f| &f.txout.script))?;
            let highest = match k.chain {
                Chain::External => chain.highest_used.external,
                Chain::Internal => chain.highest_used.internal,
            };
            Some(describe::far_input(&i.prevout, k.chain, k.index, (k.index + 1).saturating_sub(highest.map_or(0, |h| h + 1))))
        });
        named.collect()
    }

    // ------------------------------------------------------------ Payments created on the phone (§3.5)

    /// Approvals in force, other than `p`'s own, and recent payments that this
    /// phone did not approve or never showed, that spend a coin `p` spends: only
    /// one of them and `p` can confirm. Information only, as the checker decides
    /// on `p` alone.
    fn conflicts(&self, chain: &ChainInput, p: &Psbt) -> (Vec<Value>, usize) {
        let coins: BTreeSet<_> = p.inputs.iter().map(|i| i.prevout).collect();
        let mut c = self.in_force(chain, |a| a.txid != p.txid && a.inputs.iter().any(|i| coins.contains(i)));
        let others = self.elsewhere(chain, seen::RECENT_BLOCKS);
        let listed = |a: &ApprovalRecord| others.iter().any(|e| e.txid == a.txid);
        c.extend(self.on_chain_apart(chain, |a| !listed(a) && a.txid != p.txid && a.inputs.iter().any(|i| coins.contains(i))));
        let (others, more) = seen::newest(others.iter().filter(|e| e.txid != p.txid && e.tx.inputs.iter().any(|i| coins.contains(&i.prevout))).collect());
        c.extend(others.iter().map(|e| e.json(self)));
        (c, more)
    }

    fn approval_item(&self, a: &ApprovalRecord, recent: &Recent) -> Value {
        let x = self.extras.iter().find(|e| e.txid == a.txid);
        let paid = a.paid.iter().fold(0u64, |t, q| t.saturating_add(q.amount));
        let seen = seen::seen(recent, &a.txid, &a.inputs);
        let seen_text = match (a.status, recent.synced, seen) {
            (Status::OnChain, true, None) => Some(describe::ON_CHAIN_GONE.into()),
            (_, _, s) => s.map(describe::seen),
        };
        json!({
            "txid": txid_display(&a.txid),
            "status": codec::status_name(a.status),
            "confirmed_at": a.confirmed_at,
            "signable": self.signable(a, x, seen),
            "seen": seen_text,
            "replaced": matches!(seen, Some(describe::Seen::Replaced(_))),
            "brief": x.map(|x| brief_json(&x.brief)).unwrap_or_default(),
            // A transfer to yourself records no debit, so its fee is not known here.
            "fee": (paid > 0).then(|| a.debit.saturating_sub(paid)),
        })
    }

    /// The held and released approvals that `which` picks, as the app lists them.
    fn in_force(&self, chain: &ChainInput, which: impl Fn(&ApprovalRecord) -> bool) -> Vec<Value> {
        let st = &self.state;
        let recent = Recent::of(chain);
        st.approvals
            .iter()
            .filter(|a| a.status.live() && !st.spent.contains(&a.txid) && which(a))
            .map(|a| self.approval_item(a, &recent))
            .collect()
    }

    /// Unfinalized `OnChain` approvals picked by `which` (used when a
    /// reorganization removed the payment from `elsewhere`'s snapshot).
    fn on_chain_apart(&self, chain: &ChainInput, which: impl Fn(&ApprovalRecord) -> bool) -> Vec<Value> {
        let st = &self.state;
        let recent = Recent::of(chain);
        st.approvals
            .iter()
            .filter(|a| a.status == Status::OnChain && !st.spent.contains(&a.txid) && which(a))
            .map(|a| self.approval_item(a, &recent))
            .collect()
    }

    /// Read a scanned payment request, a BIP 21 URI or a bare address, and find
    /// its payee. Only an enrolled address can be paid. The amount it asks for
    /// is a proposal: the owner still enters or confirms it.
    pub fn pay_request(&self, text: &str) -> Value {
        let read = || -> R<Value> {
            let r = read_request(self.network(), text).map_err(describe::request_error)?;
            let (script, sats) = (r.to.script().to_vec(), r.sats);
            let Some(payee) = self.state.payees.iter().find(|e| e.addresses.iter().any(|a| a.script == script)) else {
                return Ok(json!({
                    "result": "not_enrolled",
                    "error": "This address is not in your payee book. Add the payee first. A payment to a new payee waits at least 24 hours.",
                    "address": r.to.grouped(),
                }));
            };
            Ok(json!({
                "result": "ok",
                "payee": payee.name,
                "shown": shown(&payee.name),
                "script": hex(&script),
                "address": r.to.grouped(),
                "sats": sats,
            }))
        };
        read().unwrap_or_else(|e| json!({"result": "error", "error": e}))
    }

    /// The history, account and state the builder works from.
    fn for_builder(&self, chain: &ChainInput, now: u64) -> R<(Snapshot, Account, State)> {
        let snapshot = self.snapshot(chain).filter(|s| s.synced_at != 0).ok_or(describe::NO_HISTORY)?;
        let clocks = Clocks::new(now, chain.chain.mtp);
        let mut account = self.account(chain.highest_used, clocks)?;
        // The change addresses that a check allows, and no others.
        account.drop_lost_change(&chain.chain.used);
        // Spends on chain can end an approval, as at a check.
        let mut st = self.state.clone();
        if st.observe_spends(&mut Preview, &chain.spends, clocks).is_err() {
            return Err("The chain's spends cannot be applied.".into());
        }
        Ok((snapshot, account, st))
    }

    /// Build an unsigned payment (§3.5) from `{"payee", "script", "sats",
    /// "fee_rate": "<sat/vB>", "use_committed", "again"}`. Changes nothing.
    ///
    /// The answer is `{"result": "ok", "psbt", "intended"}`, to be checked like
    /// a scanned one with that instruction; or `{"result": "already", "shown",
    /// "payments"}` when an approval in force already pays the payee or the
    /// address this amount and `again` is not set, with `same` true only for
    /// one that is this payment; or `{"result": "error", "error",
    /// "held_by"}`, where `held_by` lists the payments whose coins would help
    /// if the owner sets `use_committed`.
    ///
    /// A payment that the last sync shows and that this phone did not approve or
    /// never showed
    /// counts as one in force for a day (`App::since`): its `status` is
    /// `elsewhere` and its `confirmed_at` null. `more` is how many of those the
    /// list leaves out. `seen` is what a sync showed of each, or null, and
    /// `replaced` is true if another payment took its coins.
    ///
    /// A request with `move` is for a move (§4.6), see [`App::build_move`].
    pub fn build(&self, request: &str, chain: &ChainInput, now: u64) -> Value {
        if moves::is_move(request) {
            return self.build_move(request, chain, now);
        }
        let error = |e: &str| json!({"result": "error", "error": e, "held_by": []});
        let read = || -> R<(Intended, u64, bool, bool)> {
            let v: Value = serde_json::from_str(request).map_err(|e| e.to_string())?;
            let flag = |k: &str| v.get(k).and_then(Value::as_bool).ok_or(format!("{k}: not a boolean"));
            let i = parse_intended(request)?.ok_or("No payment was entered.")?;
            let rate = v.get("fee_rate").and_then(Value::as_str).and_then(fee_rate);
            Ok((i, rate.ok_or(FEE_RATE)?, flag("use_committed")?, flag("again")?))
        };
        let (intended, sat_per_kvb, use_committed, again) = match read() {
            Ok(x) => x,
            Err(e) => return error(&e),
        };
        let payee = self.state.payees.iter().find(|e| e.name == intended.payee);
        let enrolled = |e: &&PayeeEntry| e.addresses.iter().any(|a| Some(&a.script) == intended.script.as_ref());
        let (Some(payee), Some(script)) = (payee.filter(enrolled), intended.script.clone()) else {
            return error("This address is not in your payee book.");
        };
        let this = [BriefLine {
            name: shown(&intended.payee),
            sats: intended.amount,
            address: address(self.network(), &script).map(|a| grouped(&a)).unwrap_or_default(),
        }];
        // This much to the payee in total, or to this address beside its others.
        let same_amount = |a: &ApprovalRecord| {
            a.paid_to(payee) == intended.amount
                || a.paid.iter().any(|q| (&q.script, q.amount) == (&script, intended.amount))
        };
        let mut already = self.in_force(chain, same_amount);
        // And one from another phone or a computer, which has no approval here or was never shown here.
        let back = seen::blocks(self.since(payee, now), now);
        let others = self.elsewhere(chain, back);
        already.extend(self.on_chain_apart(chain, |a| !others.iter().any(|e| e.txid == a.txid) && same_amount(a)));
        let pays_this = |e: &&seen::Elsewhere| e.paid_to(payee) == intended.amount || e.tx.outputs.iter().any(|o| (&o.script, o.value) == (&script, intended.amount));
        let (others, more) = seen::newest(others.iter().filter(pays_this).collect());
        already.extend(others.iter().map(|e| e.json(self)));
        if !already.is_empty() && !again {
            // It is this payment only if it pays this address this amount and
            // nobody else: the owner may have given up the payee's other one.
            for p in &mut already {
                p["same"] = json!(p["brief"] == json!(brief_json(&this)));
            }
            return json!({"result": "already", "shown": shown(&intended.payee), "payments": already, "more": more});
        }
        let (snapshot, account, st) = match self.for_builder(chain, now) {
            Ok(x) => x,
            Err(e) => return error(&e),
        };
        let payment = Payment {
            script,
            amount: intended.amount,
            sat_per_kvb,
            use_committed,
            max_signer_bytes: MAX_SIGNER_BYTES,
        };
        match build_payment(&snapshot, &account, &st, now, &payment, &self.public_keys) {
            Ok(psbt) => json!({
                "result": "ok",
                "psbt": hex(&psbt),
                "intended": {
                    "payee": intended.payee, "sats": intended.amount, "script": hex(&payment.script), "built": true,
                },
            }),
            Err(e) => {
                let mut v = error(&describe::build_error(&e));
                if matches!(e, BuildError::Insufficient { committed, .. } if committed > 0) {
                    // Not a payment whose coins a known transaction already spends.
                    let gone: BTreeSet<_> = snapshot.txs.iter().flat_map(|t| t.tx.inputs.iter().map(|i| i.prevout)).collect();
                    v["held_by"] = json!(self.in_force(chain, |a| a.inputs.iter().any(|i| !gone.contains(i))));
                }
                v
            }
        }
    }

    // ------------------------------------------------------------ Exposed keys (§4.6)

    /// The coins on addresses whose key is already public and the coins on the
    /// others, from the last sync. Amounts are decimal strings: a server can
    /// invent unconfirmed amounts that no integer type of the app holds.
    pub fn exposure(&self, chain: &ChainInput, now: u64) -> Value {
        let Some(e) = &self.enrollment else {
            return json!({"result": "error", "error": "Enroll an account first."});
        };
        let Some(s) = self.snapshot(chain).filter(|s| s.synced_at != 0) else {
            return json!({"result": "error", "error": describe::NO_HISTORY});
        };
        let Some(total) = account_exposure(&s, e.kind, &self.public_keys) else {
            return json!({"result": "error", "error": "This account type is not supported."});
        };
        let n = self.network();
        let amounts = |a: &CoinAmounts| json!({
            "confirmed": a.confirmed_unspent.to_string(),
            "leaving": a.pending_spend.to_string(),
            "arriving": a.unconfirmed_incoming.to_string(),
        });
        let mut v = match &total {
            AccountExposure::P2wpkh { exposed, unexposed } => json!({
                "kind": "p2wpkh", "exposed": amounts(exposed), "hidden": amounts(unexposed),
            }),
            AccountExposure::P2tr(t) => json!({"kind": "p2tr", "total": amounts(t)}),
        };
        // Which addresses, for a P2WPKH account: the owner can stop using them.
        let list = address_exposures(&s, &self.public_keys);
        v["addresses"] = list
            .iter()
            .filter(|a| e.kind == ScriptKind::P2wpkh && a.key_is_public && a.amounts != CoinAmounts::default())
            .map(|a| {
                let mut x = amounts(&a.amounts);
                x["address"] = json!(address(n, &a.script).map(|a| grouped(&a)));
                x["change"] = json!(a.chain == Chain::Internal);
                x["index"] = json!(a.index);
                x["script"] = json!(hex(&a.script));
                x
            })
            .collect();
        v["result"] = json!("ok");
        v["old"] = json!(now.checked_sub(s.synced_at).is_none_or(|age| age > aegis_check::rules::DAY));
        v["about"] = json!(describe::exposure(e.kind));
        v["single_way"] = json!(describe::SINGLE_WAY);
        v["limits"] = json!(describe::EXPOSURE_LIMITS);
        v
    }

    /// The owner pressed Confirm on the summary of `psbt`.
    pub fn confirm<S: Sink>(
        &mut self,
        sink: &mut S,
        psbt: &[u8],
        chain: &ChainInput,
        now: u64,
        intended: Option<Intended>,
    ) -> Value {
        self.confirm_shown(sink, psbt, chain, now, intended, None)
    }

    /// Confirm as the owner saw it: `shown` is the decision on the summary
    /// ("MATCH" or "WAIT"). If Confirm would now decide otherwise, nothing is
    /// recorded and the owner checks again, so "Confirm and start the hold"
    /// never shows a signing QR, and a MATCH is never silently held.
    pub fn confirm_shown<S: Sink>(
        &mut self,
        sink: &mut S,
        psbt: &[u8],
        chain: &ChainInput,
        now: u64,
        intended: Option<Intended>,
        shown: Option<&str>,
    ) -> Value {
        self.confirm_from(sink, psbt, chain, now, intended, Action::Confirm { shown, built: false })
    }

    fn confirm_from<S: Sink>(
        &mut self,
        sink: &mut S,
        psbt: &[u8],
        chain: &ChainInput,
        now: u64,
        intended: Option<Intended>,
        action: Action<'_>,
    ) -> Value {
        if let Err(v) = self.observe(sink, chain, now) {
            return v;
        }
        self.submit(sink, psbt, chain, now, intended, action)
    }

    /// A typed name in the form a new name is stored in, unless a payee has it as typed.
    fn by_stored_name(&self, intended: Option<Intended>) -> Option<Intended> {
        intended.map(|mut i| {
            if !self.state.payees.iter().any(|e| e.name == i.payee) {
                if let Ok(n) = PayeeName::read(&i.payee) {
                    i.payee = n.into();
                }
            }
            i
        })
    }

    fn cancel_only(&self, txid: &Txid) -> bool {
        self.state.approval(txid).is_some_and(|a| a.status == Status::Held) && self.extras.iter().any(|e| e.txid == *txid && e.cancel_only)
    }

    /// The summary of the payment on hold `id`, for the owner to read again
    /// before the release (§5.6): [`App::check`] on the stored bytes, with the
    /// instruction and the hold recorded at Confirm. Changes nothing. It is
    /// MATCH only when the release would go through. `built` says that the phone
    /// made the payment (§3.5); a §7 finding on any other brings its bytes as
    /// `proposal`, for the evidence. `release_at` is when a WAIT can be released,
    /// or null if the hold does not cover a limit the payment is over now, such
    /// as a cap tightened since: then the release time alone does not end it.
    /// `releasable` says whether the screen may offer the release;
    /// [`App::release`] checks everything again.
    pub fn review(&self, id: &str, chain: &ChainInput, now: u64) -> Value {
        let found = txid_parse(id).ok().and_then(|txid| {
            let a = self.state.approval(&txid).filter(|a| a.status == Status::Held && !self.state.spent.contains(&txid))?;
            Some((a, self.extras.iter().find(|e| e.txid == txid)?))
        });
        let Some((a, extra)) = found else {
            return hold("This payment is no longer on hold.");
        };
        let mut v = self.check(&extra.psbt, chain, now, a.intended.clone());
        v["built"] = json!(extra.built);
        v["releasable"] = json!(v["decision"] == "MATCH" && v["relay_error"].is_null());
        if !extra.built && v["tampering"] == true {
            v["proposal"] = json!(hex(&extra.psbt));
        }
        if v["decision"] == "WAIT" {
            if let (Ok(p), Ok(ext)) = (decoded(&extra.psbt), self.external(chain, now, a.intended.clone(), &extra.txid)) {
                v["release_at"] = match self.state.clone().release(&mut Preview, ext, &p) {
                    Err(StateError::TooEarly { release_at }) => json!(self.wait_end(&p, release_at, Clocks::new(now, chain.chain.mtp))),
                    _ => Value::Null,
                };
            }
        }
        v
    }

    /// [`State::wait_end`] under the rules in force.
    fn wait_end(&self, p: &Psbt, end: u64, clocks: Clocks) -> u64 {
        self.state.settled(clocks).wait_end(p, end, clocks)
    }

    /// Release requires a live hold even if the UI began unlocking earlier.
    /// A cancelled or superseded record is never a fresh Confirm.
    pub fn release<S: Sink>(
        &mut self,
        sink: &mut S,
        txid: &str,
        chain: &ChainInput,
        now: u64,
    ) -> Value {
        self.resume(sink, txid, chain, now, Action::Release)
    }

    pub fn redisplay<S: Sink>(
        &mut self,
        sink: &mut S,
        txid: &str,
        chain: &ChainInput,
        now: u64,
    ) -> Value {
        let mut v = self.resume(sink, txid, chain, now, Action::Redisplay);
        if v["result"] != "show" {
            return v;
        }
        // Another phone may have paid the same meanwhile: the owner sees that first.
        let psbt = txid_parse(txid).ok().and_then(|id| self.extras.iter().find(|e| e.txid == id)).and_then(|e| decoded(&e.psbt).ok());
        let noted = psbt.map(|p| self.with_earlier(json!({}), &self.state, &p, chain, now));
        let elsewhere = |v: Value| v["earlier"].as_array().into_iter().flatten().filter(|e| e["confirmed_at"].is_null()).cloned().collect::<Vec<_>>();
        if let Some(e) = noted.map(elsewhere).filter(|e| !e.is_empty()) {
            v["earlier"] = json!(e);
        }
        v
    }

    /// What a Trezor may ask for while it signs the released payment `id`
    /// (§3.4), after the checks of [`App::redisplay`]. The approval was
    /// recorded as exposed when it was released, before this can succeed. The
    /// error is the answer `redisplay` gives.
    pub fn trezor_plan<S: Sink>(&mut self, sink: &mut S, id: &str, chain: &ChainInput, now: u64) -> Result<Plan, Value> {
        let shown = self.redisplay(sink, id, chain, now);
        if shown["result"] != "show" {
            return Err(shown);
        }
        let txid = txid_parse(id).map_err(|_| hold("Invalid payment ID."))?;
        let (Some(e), Some(psbt), Some(a)) = (
            &self.enrollment,
            self.extras.iter().find(|e| e.txid == txid).map(|e| &e.psbt),
            self.state.approval(&txid),
        ) else {
            return Err(hold("Missing approval data."));
        };
        let p = decoded(psbt)?;
        let ext = self.external(chain, now, a.intended.clone(), &p.txid).map_err(|e| hold(&e))?;
        // The permission itself, on a copy: `redisplay` returns its bytes only.
        let permit = match self.state.clone().confirm(&mut Preview, ext.clone(), &p) {
            Ok(Confirmed::Show(q)) => q,
            _ => return Err(hold("Payment no longer eligible for this action.")),
        };
        let mut previous: Vec<_> = non_witness_utxos(psbt).into_iter().flatten().flatten().collect();
        previous.extend_from_slice(&chain.txs);
        Plan::new(permit, &self.state.context(ext, &p), &p, e, self.network(), &previous)
            .map_err(|e| hold(&format!("This payment cannot be signed with a Trezor: {e:?}")))
    }

    fn resume<S: Sink>(
        &mut self,
        sink: &mut S,
        id: &str,
        chain: &ChainInput,
        now: u64,
        action: Action<'_>,
    ) -> Value {
        let Ok(txid) = txid_parse(id) else {
            return hold("Invalid payment ID.");
        };
        if let Err(v) = self.observe(sink, chain, now) {
            return v;
        }
        // Never shown, and signed all the same: no longer on hold, and why.
        if self.state.approval(&txid).is_some_and(|a| a.status == Status::OnChain) {
            if let Some(why) = self.state.already_on_chain(&chain.spends, &txid, None) {
                return hold(why);
            }
        }
        let expected = if action == Action::Release {
            Status::Held
        } else {
            Status::Released
        };
        let Some(a) = self
            .state
            .approval(&txid)
            .filter(|a| a.status == expected && !self.state.spent.contains(&txid))
        else {
            return hold("Payment no longer eligible for this action.");
        };
        let Some(extra) = self.extras.iter().find(|e| e.txid == txid) else {
            return hold("Missing approval data.");
        };
        let psbt = extra.psbt.clone();
        if !matches!(decoded(&psbt), Ok(p) if p.txid == txid) {
            return hold("Stored payment differs from the approval.");
        }
        let intended = a.intended.clone();
        // No computer took part in a payment built on the phone (§3.5), so
        // there is no evidence to keep.
        let built = extra.built;
        let mut result = self.submit(sink, &psbt, chain, now, intended, action);
        if built && result["result"] == "refused" {
            result["built"] = json!(true);
        } else if result["tampering"] == true {
            // The activity has no copy of this proposal after restart. Return
            // only the rejected wallet bytes for local §7 evidence.
            result["proposal"] = json!(hex(&psbt));
        }
        result
    }

    /// Prepare all exposure material before State's only approval commit.
    /// A failed callback drops the candidate, including its Relay bytes.
    fn submit<S: Sink>(
        &mut self,
        sink: &mut S,
        psbt: &[u8],
        chain: &ChainInput,
        now: u64,
        intended: Option<Intended>,
        action: Action<'_>,
    ) -> Value {
        let n = self.network();
        let psbt = &*self.intake(psbt);
        let p = match decoded(psbt) {
            Ok(p) => p,
            Err(v) => return json!({"result": "refused", "decision": v["decision"], "findings": v["findings"]}),
        };
        if self.cancel_only(&p.txid) {
            return hold("Instruction unavailable. Cancel the held payment.");
        }
        let intended = self.by_stored_name(intended);
        let ext = match self.external(chain, now, intended, &p.txid) {
            Ok(e) => e,
            Err(e) => return hold(&e),
        };
        if let Some(why) = self.state.already_on_chain(&chain.spends, &p.txid, ext.intended.as_ref()) {
            return hold(why);
        }
        let ctx = self.state.context(ext.clone(), &p);
        let s = summarize(&ctx, &p, n);
        if replaced(chain, &p, s.decision) {
            return hold(REPLACED);
        }
        let mut extras = self.extras.clone();
        let existing = self.state.approval(&p.txid);
        // A HOLD or REJECT is refused below as usual; this catches a
        // confirmable decision that is not the one the owner saw.
        if let Action::Confirm { shown: Some(shown), .. } = action {
            if matches!(s.decision, Decision::Matched | Decision::Wait)
                && shown != describe::decision_name(s.decision)
            {
                return json!({
                    "result": "changed",
                    "decision": describe::decision_name(s.decision),
                    "error": format!(
                        "The decision is now {} (the summary showed {shown}). Nothing was confirmed; check the payment again.",
                        describe::decision_name(s.decision)
                    ),
                });
            }
        }
        if existing.is_none() {
            let Action::Confirm { built, .. } = action else {
                return hold("Missing approval.");
            };
            // A cancelled payment confirmed again starts afresh.
            extras.retain(|e| e.txid != p.txid);
            extras.push(Extra {
                txid: p.txid,
                psbt: psbt.to_vec(),
                cancel_only: false,
                built,
                relay: None,
                approved: None,
                brief: brief(&s),
            });
        }
        let Some(extra) = extras.iter_mut().find(|e| e.txid == p.txid) else {
            return hold("Missing approval data.");
        };
        if extra.psbt != psbt {
            return hold("Proposal bytes differ from the stored payment.");
        }
        let already_held = existing.is_some_and(|a| a.status == Status::Held);
        let prepared =
            if s.decision == Decision::Matched && !(already_held && matches!(action, Action::Confirm { .. })) {
                let relay = match signing_qr(&ctx, psbt, &chain.txs) {
                    Ok(r) => r,
                    Err(e) => return json!({"result": "error", "error": e}),
                };
                let Ok(approved) = Approved::new(&ctx, &p) else {
                    return hold("Could not bind the signed-return check.");
                };
                if existing.is_some_and(|a| a.status == Status::Released) {
                    // Re-display is read-only. Keep the original fee ceiling.
                    if extra.relay.as_ref() != Some(&relay)
                        || !extra.approved.as_ref().is_some_and(|old| {
                            old.tx() == approved.tx() && old.funding() == approved.funding()
                        })
                    {
                        return hold("Stored exposure does not match the rebuilt payment.");
                    }
                } else {
                    extra.relay = Some(relay.clone());
                    extra.approved = Some(approved);
                }
                Some(relay)
            } else {
                None
            };
        let clock = now.min(chain.chain.mtp);
        let far = self.far_notes(chain, &ctx, &p, &s);
        let report = self.refusal(s.decision, chain, now, &ctx, &p);
        let result = self.with_store(sink, clock, extras, |st, c| match action {
            Action::Release => st.release(c, ext, &p).map(Confirmed::Show),
            // State::confirm rechecks existing released approvals without
            // committing or reserving them again.
            Action::Confirm { .. } | Action::Redisplay => st.confirm(c, ext, &p),
        });
        let shown = |end| self.wait_end(&p, end, Clocks::new(now, chain.chain.mtp));
        match result {
            Ok(Confirmed::Held { txid, release_at }) => json!({
                "result": "held", "txid": txid_display(&txid), "release_at": shown(release_at),
            }),
            Ok(Confirmed::Show(q)) => match prepared {
                Some(bytes) if q.txid == p.txid => json!({
                    "result": "show", "txid": txid_display(&q.txid), "relay_psbt": hex(&bytes),
                }),
                _ => hold("No matching exposure."),
            },
            Err(e) => {
                let mut v = match &e {
                    StateError::TooEarly { release_at } => state_err(StateError::TooEarly { release_at: shown(*release_at) }, n),
                    _ => state_err(e, n),
                };
                if v["result"] == "refused" {
                    v["report"] = report;
                    far.add_to(&mut v);
                }
                v
            }
        }
    }

    /// Cancel a held payment. No authentication (§5.6).
    /// `_now` is unused: a Cancel reads no clock (State::cancel takes none).
    pub fn cancel<S: Sink>(&mut self, sink: &mut S, txid: &str, _now: u64) -> Value {
        let n = self.network();
        let txid = match txid_parse(txid) {
            Ok(t) => t,
            Err(e) => return json!({"result": "error", "error": e}),
        };
        // A held payment can turn up on chain without any QR shown
        // (OnChain, then Mined), so whether Aegis exposed a payment is read from its stored
        // Relay bytes, not from the status alone.
        let status = self.state.approval(&txid).map(|a| a.status);
        let spent = self.state.spent.contains(&txid);
        let exposed = self.extras.iter().any(|e| e.txid == txid && e.relay.is_some());
        match (status, spent, exposed) {
            (Some(Status::Released), _, _) | (_, _, true) => {
                return json!({"result": "already_exposed", "error": "The signing QR was already exposed. Cancellation cannot recall it."});
            }
            (Some(Status::Mined), _, false) => {
                return json!({"result": "already_confirmed", "error": "This payment is already confirmed on chain. No signing QR was shown by Aegis."});
            }
            (Some(Status::OnChain), _, false) => {
                return json!({"result": "already_confirmed", "error": "This payment was already seen in a block without Aegis showing its signing QR, so it stays counted."});
            }
            (Some(Status::Voided), _, false) | (_, true, _) => {
                return json!({"result": "already_settled", "error": "This payment is already settled or invalidated on chain."});
            }
            (Some(Status::Held | Status::Cancelled) | None, false, false) => {}
        }
        let extras = self.extras.clone();
        match self.with_store(sink, 0, extras, |st, c| st.cancel(c, &txid)) {
            Ok(()) => json!({"result": "ok"}),
            Err(e) => state_err(e, n),
        }
    }

    /// The signer's return (§5.4), against the stored approval of `txid`.
    /// A MATCH also records the keys its witnesses carry as public (§4.6): the
    /// phone knows the transaction from here on, even if no server lists it.
    /// Without that record and the one of its nonces, saved, there is no MATCH
    /// and no transaction in the answer: `"saved": false`.
    ///
    /// Nonces are also compared with those of earlier checks on this phone and
    /// with the account's earlier signatures in `chain` (§5.4 step 6),
    /// whatever its age. What was not compared never changes the decision; `history_note` tells the owner.
    pub fn check_signed<S: Sink>(&mut self, sink: &mut S, txid: &str, returned: &[u8], chain: Option<&ChainInput>, now: u64) -> Value {
        self.sendable = None;
        let txid = match txid_parse(txid) {
            Ok(t) => t,
            Err(e) => return json!({"decision": "HOLD", "findings": [e]}),
        };
        if !self
            .state
            .approval(&txid)
            .is_some_and(|a| a.status == Status::Released && !self.state.spent.contains(&txid))
        {
            // Also after a send whose answer was lost: say what became of it.
            let (why, advice) = match self.state.approval(&txid).map(|a| a.status) {
                Some(Status::Mined | Status::OnChain) => ("This payment is already confirmed on chain.", "Do not send or create it again."),
                Some(Status::Voided) => ("Another payment spent this one's coins, so this one can no longer confirm.", "Do not broadcast it."),
                _ => ("No live released approval.", "Do not broadcast it."),
            };
            let mut r = hold(why);
            r["advice"] = json!(advice);
            return r;
        }
        let Some(a) = self
            .extras
            .iter()
            .find(|e| e.txid == txid)
            .and_then(|e| e.approved.as_ref())
        else {
            return json!({"decision": "HOLD", "findings": ["No approved payment with that txid."]});
        };
        let history = chain.and_then(|c| c.snapshot(self.network()));
        let c = match &history {
            Some(s) => check_signed_with_history(a, returned, &self.signed_nonces, Some(&s.earlier_spends())),
            None => check_signed_with_history(a, returned, &self.signed_nonces, None),
        };
        if c.findings.contains(&SignedFinding::NotApproved) {
            let tx = unsigned(returned);
            let released = |e: &Extra| self.state.approval(&e.txid).is_some_and(|a| a.status == Status::Released);
            if self.extras.iter().any(|e| e.approved.as_ref().is_some_and(|o| Some(o.tx()) == tx.as_ref()) && released(e)) {
                let mut r = hold(describe::OTHER_PAYMENT);
                r["advice"] = json!(describe::OTHER_PAYMENT_ADVICE);
                return r;
            }
        }
        let old = !history.is_some_and(|s| now.checked_sub(s.synced_at).is_some_and(|age| age <= Need::Check.max_age()));
        let had = (self.public_keys.len(), self.signed_nonces.len());
        for n in &c.nonces {
            if !self.signed_nonces.contains(n) {
                self.signed_nonces.push(*n);
            }
        }
        let tx = c.tx.as_deref().and_then(|t| parse_tx(t, true).ok());
        for key in tx.iter().flat_map(|t| &t.inputs).filter_map(|i| i.witness.last()?.as_slice().try_into().ok()) {
            let script = p2wpkh_script(key);
            if !self.public_keys.contains(&script) {
                self.public_keys.push(script);
            }
        }
        let extras = self.extras.clone();
        let saved = (self.public_keys.len(), self.signed_nonces.len()) == had || self.rewrite(sink, extras).is_ok();
        if !saved {
            self.public_keys.truncate(had.0);
            self.signed_nonces.truncate(had.1);
        }
        let mut r = describe::signed_report(&c.findings);
        r["saved"] = json!(saved);
        if c.decision == Decision::Matched && !saved {
            // Passed on without this record, a later repeat of its nonces could
            // go unnoticed. The signer's result can be scanned again.
            r["decision"] = json!("HOLD");
            r["findings"] = json!([describe::SIGNATURE_NOT_RECORDED]);
            r["advice"] = json!(describe::SIGNATURE_NOT_RECORDED_ADVICE);
            return r;
        }
        // The signature is good, but there is nothing to send: say what became
        // of the payment since.
        let seen = chain.and_then(|c| seen::seen(&Recent::of(c), &txid, &self.state.approval(&txid)?.inputs));
        let over = match seen {
            Some(Seen::InBlock(_)) => Some((describe::IN_BLOCK, "Do not send or create it again.")),
            Some(Seen::Replaced(_)) => Some((REPLACED, "Do not send it. Sync again in an hour or two: it ends by itself once the other payment is 6 blocks deep.")),
            _ => None,
        };
        if let Some((why, advice)) = over.filter(|_| c.decision == Decision::Matched) {
            r["decision"] = json!("HOLD");
            r["findings"] = json!([why]);
            r["advice"] = json!(advice);
            return r;
        }
        r["decision"] = json!(describe::decision_name(c.decision));
        if c.decision != Decision::Matched {
            r["report"] = json!(chain.and_then(|chain| self.signed_refusal(&txid, chain, now, &c.findings)));
        }
        r["tx"] = json!(c.tx.as_ref().map(|t| hex(t)));
        r["history_note"] = json!(describe::earlier(c.earlier, old));
        r["history_gap"] = json!(old || c.earlier.is_none_or(|e| e.unverified > 0));
        // The app offers to send only what it built (§3.5).
        let built = self.extras.iter().any(|e| e.txid == txid && e.built);
        r["built"] = json!(built);
        if built && c.decision == Decision::Matched && chain.is_some_and(|c| self.dates(c, now)) {
            self.sendable = c.tx.map(|t| (txid, t));
        }
        r
    }

    /// The signed payment to send (§3.5), and where from. Only one that this
    /// phone built and that the last [`App::check_signed`] passed, on a sync
    /// from the last hour: the screens choose when to send, not what.
    pub fn to_send(&self, txid: &str) -> R<(crate::sync::Plan, Vec<u8>)> {
        let txid = txid_parse(txid)?;
        let live = self.state.approval(&txid).is_some_and(|a| a.status == Status::Released) && !self.state.spent.contains(&txid);
        match &self.sendable {
            Some((t, raw)) if *t == txid && live => Ok((self.sync_plan()?, raw.clone())),
            _ => Err("This payment was not checked on this phone just now. Scan the signer's result again.".into()),
        }
    }

    // ------------------------------------------------------------ Payee book and rules

    /// Read a scanned or typed payee address. The screen shows what this
    /// returns, and [`App::add_payee`] takes `address` from it. Changes nothing.
    pub fn read_payee(&self, text: &str, method: Method) -> Value {
        match read_payee(self.network(), text, method) {
            Ok(to) => {
                let (first, last) = to.ends();
                json!({"result": "ok", "address": to.address(), "grouped": to.grouped(), "first": first, "last": last})
            }
            Err(e) => json!({"result": "error", "error": describe::request_error(e)}),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_payee<S: Sink>(
        &mut self,
        sink: &mut S,
        name: &str,
        addr: &str,
        method: Method,
        cooling_off: u64,
        now: u64,
        mtp: u64,
        highest_used: PerChain<Option<u32>>,
    ) -> Value {
        let n = self.network();
        // Only the bare address, as `read_payee` returned it and the screen
        // showed it: a link is refused here.
        let read = || {
            let account = self.account(highest_used, Clocks::new(now, mtp))?;
            let to = Destination::read(n, addr).map_err(describe::address_error)?;
            let name = PayeeName::read(name).map_err(describe::name_error)?;
            let existing = self.state.payee_named(&name).map_err(|e| describe::name_like(&e.name))?;
            Ok::<_, String>((account, to.script().to_vec(), existing.map(|e| e.cooling_off), name))
        };
        let (account, script, existing, name) = match read() {
            Ok(x) => x,
            Err(e) => return json!({"result": "error", "error": e}),
        };
        let extras = self.extras.clone();
        // The cooling-off is the payee's, not the address's: a longer one typed
        // here would be dropped without a word.
        if let Some(hours) = existing.filter(|e| cooling_off > *e).map(|e| e / 3600) {
            return json!({"result": "error", "error": format!(
                "{} is already enrolled with a cooling-off of {hours} hours, which a new address uses too. \
                 Enter {hours} hours, or use another name for a longer one.",
                name.as_str()
            )});
        }
        // Beyond the window in force too: a later payment or a wider window
        // would reach the address (§4.2).
        if self.enrollment.as_ref().is_some_and(|e| e.owns(&script, highest_used)) {
            return state_err(StateError::OwnScript, n);
        }
        let clocks = Clocks::new(now, mtp);
        let r = self.with_store(sink, now.min(mtp), extras, |st, c| {
            if existing.is_some() {
                st.add_address(c, &account, name.as_str(), script.clone(), method, clocks)
            } else {
                st.add_payee(c, &account, name.clone(), script.clone(), method, cooling_off, clocks)
            }
        });
        match r {
            Ok(()) => json!({"result": "ok"}),
            Err(e) => state_err(e, n),
        }
    }

    /// `_now` is unused: removing a payee reads no clock.
    pub fn remove_payee<S: Sink>(&mut self, sink: &mut S, name: &str, _now: u64) -> Value {
        let n = self.network();
        let extras = self.extras.clone();
        match self.with_store(sink, 0, extras, |st, c| st.remove_payee(c, name)) {
            Ok(cancelled) => json!({
                "result": "ok",
                "cancelled": cancelled.iter().map(txid_display).collect::<Vec<_>>(),
            }),
            Err(e) => state_err(e, n),
        }
    }

    /// [`App::set_rule`] with the stored snapshot, or an empty string. One of
    /// any age says which loosenings have taken effect, and without a usable one
    /// none has, so that tightening a rule never waits for a sync. Only one that
    /// [`App::dated_chain`] takes dates a new loosening. A window outside
    /// [`window_bounds`] is refused.
    pub fn change_rule<S: Sink>(&mut self, sink: &mut S, setting: Setting, chain: &str, now: u64) -> Value {
        if let Setting::Window(which, n) = &setting {
            let (least, most) = window_bounds(*which);
            if !(least..=most).contains(n) {
                return json!({"result": "error", "error": format!("Enter a number from {least} to {most}.")});
            }
        }
        let c = self.chain(chain, now).ok();
        let mtp = c.as_ref().map_or(0, |c| c.chain.mtp);
        if !c.is_some_and(|c| self.dates(&c, now)) && self.loosens(&setting, now, mtp) {
            return json!({"result": "error", "error": "Loosening a rule needs a chain sync from the last hour. Sync the chain, then try again."});
        }
        self.set_rule(sink, setting, now, mtp)
    }

    pub fn set_rule<S: Sink>(&mut self, sink: &mut S, setting: Setting, now: u64, mtp: u64) -> Value {
        let n = self.network();
        let extras = self.extras.clone();
        match self.with_store(sink, now.min(mtp), extras, |st, c| st.set(c, setting, Clocks::new(now, mtp))) {
            Ok(at) => json!({"result": "ok", "effective_at": at, "waits": at > now}),
            Err(e) => state_err(e, n),
        }
    }

    /// Whether [`App::set_rule`] would make this setting wait as a loosening.
    /// It then has to be dated, so the caller needs a recent sync (§3.1).
    pub fn loosens(&self, setting: &Setting, now: u64, mtp: u64) -> bool {
        match self.state.clone().set(&mut Preview, setting.clone(), Clocks::new(now, mtp)) {
            // A tightening takes effect at the phone clock, a loosening a day
            // or more after it.
            Ok(at) => at > now,
            Err(e) => matches!(e, StateError::ClockAhead),
        }
    }

    // ------------------------------------------------------------ Receiving (§4.4)

    /// The address for the Receive screen. It is recorded as given out in the
    /// ledger before this returns it, so call it only when the owner asks for
    /// an address, not when a screen is redrawn. `chain` is `None` before the
    /// first sync.
    ///
    /// The QR code holds `address` and nothing else. The screen shows every
    /// note that is not null, and `signer_note` until the owner has confirmed
    /// the comparison with the signer.
    pub fn receive<S: Sink>(&mut self, sink: &mut S, chain: Option<&ChainInput>, now: u64) -> Value {
        let n = self.network();
        let none = PerChain { external: None, internal: None };
        // Without a sync no loosening is settled: the rules' clock stays at 0.
        let clocks = Clocks::new(now, chain.map_or(0, |c| c.chain.mtp));
        let (account, path) = match (
            self.account(chain.map_or(none, |c| c.highest_used), clocks),
            &self.enrollment,
        ) {
            (Ok(a), Some(e)) => (a, e.account_path.clone()),
            (Err(e), _) => return json!({"result": "error", "error": e}),
            (_, None) => return json!({"result": "error", "error": "Enroll an account first."}),
        };
        // An address whose key is on record as public was used, also when the
        // server no longer lists that (§4.6).
        let mut paid = self.public_keys.clone();
        paid.extend(chain.iter().flat_map(|c| c.chain.used.iter().chain(&c.unconfirmed)).cloned());
        paid.extend(chain.and_then(|c| self.snapshot(c)).iter().flat_map(|s| addresses_to_avoid(s, &[])));
        let extras = self.extras.clone();
        let rule_now = now.min(chain.map_or(0, |c| c.chain.mtp));
        let r = match self.with_store(sink, rule_now, extras, |st, c| st.give_out(c, &account, &paid, clocks)) {
            Ok(r) => r,
            // No server has a part in this one.
            Err(StateError::NoReceiveAddress) if account.window.external == 0 => {
                return json!({"result": "error", "error": "NoReceiveAddress", "message": describe::NO_RECEIVE_WINDOW})
            }
            Err(e) => return state_err(e, n),
        };
        let Some(a) = address(n, &r.script) else {
            return json!({"result": "error", "error": "This account type has no receive address."});
        };
        let mut path = path.iter().fold("m".to_string(), |s, i| format!("{s}/{}'", i - H));
        path.push_str(&format!("/0/{}", r.index));
        let synced_at = chain.map(|c| c.chain.synced_at).filter(|t| *t != 0);
        let known = self.state.timer.is_none() || chain.is_some_and(|c| self.sync_age(c).is_some());
        json!({
            "result": "ok",
            "network": network_name(n),
            "index": r.index,
            "address": a,
            "address_grouped": grouped(&a),
            "given_before": r.given_before,
            // No date to show if only a restart ago is known.
            "synced_at": synced_at.filter(|_| known),
            "sync_note": describe::receive_sync_note(synced_at, now),
            // Seconds until `day_old_note` applies, if the page is still open.
            "fresh_for": synced_at.map_or(0, |t| DAY.saturating_sub(now.saturating_sub(t))),
            "day_old_note": describe::DAY_OLD_SYNC,
            "given_before_note": r.given_before.then_some(describe::GIVEN_BEFORE_NOTE),
            "signer_note": describe::receive_signer_note(r.index, &path),
            "path": path,
            "copy_note": describe::RECEIVE_COPY_NOTE,
        })
    }

    // ------------------------------------------------------------ View

    /// [`App::view_synced`] before any sync.
    pub fn view(&self, now: u64, mtp: u64) -> Value {
        self.view_synced(now, mtp, &Recent::default())
    }

    /// Everything the screens and the reminders show. Pending loosenings
    /// show as settled only once both clocks pass them, as at a check.
    /// `recent` is from the last sync.
    pub fn view_synced(&self, now: u64, mtp: u64, recent: &Recent) -> Value {
        let n = self.network();
        let clocks = Clocks::new(now, mtp);
        let st = self.state.settled(clocks);
        let rbf_waits = st.pending_from(clocks).iter().any(|(_, s)| matches!(s, Setting::AllowRbf(_)));
        json!({
            "enroll": self.enroll.as_ref().map(|e| json!({
                "descriptor": e.descriptor,
                "network": network_name(e.network),
                "kind": match self.enrollment.as_ref().map(|x| x.kind) {
                    Some(ScriptKind::P2tr) => "p2tr",
                    _ => "p2wpkh",
                },
                "receive0": self.enrollment.as_ref()
                    .and_then(|x| x.derive(aegis_check::rules::Chain::External, 0).ok())
                    .and_then(|k| address(n, &k.script))
                    .map(|a| grouped(&a)),
            })),
            "backup": self.backup.as_ref().map(|b| {
                let mut v = codec::backup_json(b);
                v["advice"] = json!(describe::backup_advice(b.passed));
                v
            }),
            // Whether the timer's count is to be saved now and then: soon while
            // a wait of a day or so runs or its end is not saved yet, else while a
            // payment counts this month.
            "timer": if st.waiting() || self.owed && !st.counting() { json!("wait") } else if st.counting() { json!("month") } else { Value::Null },
            "rules": codec::rules_json(&st.rules),
            "window": {"external": st.window.external, "internal": st.window.internal},
            "window_bounds": {
                "external": window_bounds(aegis_check::rules::Chain::External),
                "internal": window_bounds(aegis_check::rules::Chain::Internal),
            },
            // What the replace-by-fee button asks for. While allowing it waits,
            // the button drops that: asking again would start the day over.
            "rbf": {"waits": rbf_waits, "next": !st.rules.allow_rbf && !rbf_waits},
            "pending": st.pending_from(clocks).into_iter().map(|(at, s)| {
                let mut setting = codec::setting_json(s);
                if let Some(p) = setting["payee"].as_str().map(shown) {
                    setting["shown"] = json!(p);
                }
                json!({"at": at, "setting": setting})
            }).collect::<Vec<_>>(),
            "payees": st.payees.iter().map(|e| json!({
                "name": e.name,
                "shown": shown(&e.name),
                "cooling_off": e.cooling_off,
                "cap": e.cap, "day_cap": e.day_cap, "month_cap": e.month_cap,
                "addresses": e.addresses.iter().map(|a| {
                    let until = st.cooling_until(e, a, clocks);
                    json!({
                        "address": address(n, &a.script).map(|x| grouped(&x)),
                        "script": hex(&a.script),
                        "usable": script_kind(&a.script).standard(),
                        "added_at": a.added_at,
                        "cooling_until": until,
                        "cooling": until > now,
                        "method": match a.method { Method::Scanned => "scanned", Method::TypedAndConfirmed => "typed" },
                    })
                }).collect::<Vec<_>>(),
            })).collect::<Vec<_>>(),
            // A cancelled one is kept only to count again if it turns up on chain.
            "approvals": st.approvals.iter().filter(|a| a.status != Status::Cancelled).map(|a| {
                let x = self.extras.iter().find(|e| e.txid == a.txid);
                let held = x.filter(|_| a.status == Status::Held).and_then(|x| decoded(&x.psbt).ok());
                // For the reminders, in seconds that the phone clock cannot move.
                let timer = held.as_ref().and_then(|p| st.hold_timer(p));
                let release_at = held.as_ref().map_or(a.release_at, |p| st.wait_end(p, a.release_at, clocks));
                let raw_seen = seen::seen(recent, &a.txid, &a.inputs);
                let seen = raw_seen.filter(|_| a.status.live() || a.status == Status::OnChain);
                let in_block = match a.status {
                    Status::Mined => true,
                    Status::OnChain if recent.synced => matches!(raw_seen, Some(describe::Seen::InBlock(_))),
                    Status::OnChain => true,
                    _ => matches!(raw_seen, Some(describe::Seen::InBlock(_))),
                };
                let seen_text = match (a.status, recent.synced, seen) {
                    (Status::OnChain, true, None) => Some(describe::ON_CHAIN_GONE.into()),
                    (_, _, s) => s.map(describe::seen),
                };
                json!({
                    "txid": txid_display(&a.txid),
                    "status": codec::status_name(a.status),
                    "in_block": in_block,
                    "confirmed_at": a.confirmed_at,
                    "release_at": release_at,
                    // Only which label the button to the review gets.
                    "due": now >= release_at,
                    "waited": timer.map(|t| t.0),
                    "left": timer.map(|t| t.1),
                    "reminders": timer.map_or(Vec::new(), |(waited, left)| reminders(waited, left).to_vec()),
                    "debit": a.debit,
                    "exposed": x.is_some_and(|e| e.relay.is_some()),
                    "cancel_only": x.is_some_and(|e| e.cancel_only),
                    "signable": self.signable(a, x, seen),
                    "seen": seen_text,
                    "brief": x.map(|x| brief_json(&x.brief)),
                })
            }).collect::<Vec<_>>(),
        })
    }

    /// Debug helper: the kind of a script, for the payee screen.
    pub fn script_kind_name(script: &[u8]) -> &'static str {
        match script_kind(script) {
            ScriptKind::P2wpkh => "P2WPKH",
            ScriptKind::P2wsh => "P2WSH",
            ScriptKind::P2tr => "P2TR",
            ScriptKind::P2pkh => "P2PKH",
            ScriptKind::P2sh => "P2SH",
            ScriptKind::OpReturn => "OP_RETURN",
            ScriptKind::Other => "other",
        }
    }
}

/// In how many seconds each reminder of a held payment comes (§5.6): an hour
/// after Confirm, three hours before the end of the wait and at its end. `None`
/// for one whose time has passed. Each place in the list is an alarm of its own.
fn reminders(waited: u64, left: u64) -> [Option<u64>; 3] {
    const HOUR: u64 = 3600;
    [HOUR.checked_sub(waited), left.checked_sub(3 * HOUR), Some(left)].map(|t| t.filter(|t| *t > 0))
}

/// The smallest and the largest address window that the app sets (§5.3). The
/// smallest is the one of a new account.
fn window_bounds(chain: aegis_check::rules::Chain) -> (u32, u32) {
    let least = match chain {
        aegis_check::rules::Chain::External => 20,
        aegis_check::rules::Chain::Internal => aegis_check::state::CHANGE_WINDOW,
    };
    (least, aegis_check::state::MAX_WINDOW)
}

fn ran_since(began: &Option<(String, u64)>, boot: &str, uptime: u64) -> Option<u64> {
    let (then, at) = began.as_ref()?;
    (!then.is_empty() && then == boot).then(|| uptime.checked_sub(*at))?
}

/// The last second of the year 9999, after which a phone shows no sensible date.
const LAST_DATE: u64 = 253_402_300_799;

/// The cooling-off period in seconds from the hours that the owner typed. A
/// shorter one than a day is refused, not made longer without a word, and so is
/// one whose end is no date.
pub fn read_hours(typed: &str, now: u64) -> R<u64> {
    let typed = typed.trim();
    if typed.is_empty() || !typed.bytes().all(|b| b.is_ascii_digit()) {
        return Err("Enter the cooling-off period in whole hours, at least 24.".into());
    }
    // Only too many digits are left to fail.
    typed
        .parse::<u64>()
        .ok()
        .and_then(|h| h.checked_mul(3600))
        .filter(|s| now.checked_add(*s).is_some_and(|end| end <= LAST_DATE))
        .ok_or_else(|| "This cooling-off period is too long.".to_string())
        .and_then(|s| if s < DAY { Err("The cooling-off period must be at least 24 hours.".into()) } else { Ok(s) })
}

const FEE_RATE: &str = "Enter a fee rate in sat/vB, such as 2.5, with at most three decimals.";

/// A typed fee rate in sat/vB, times 1000. Many languages write a comma before
/// the decimals. Before three digits it can also part thousands, so there it is
/// refused, not guessed.
fn fee_rate(typed: &str) -> Option<u64> {
    let point = match typed.split_once(',') {
        Some((_, part)) if part.len() == 3 || typed.contains('.') => return None,
        Some(_) => typed.replacen(',', ".", 1),
        None => typed.into(),
    };
    decimal(&point, 3).filter(|r| *r > 0)
}

/// An unsigned decimal with at most `places` decimals, times 10^`places`.
fn decimal(s: &str, places: usize) -> Option<u64> {
    let (whole, part) = s.split_once('.').unwrap_or((s, ""));
    let digits = |x: &str| x.bytes().all(|b| b.is_ascii_digit());
    if whole.len() + part.len() == 0 || part.len() > places || !digits(whole) || !digits(part) {
        return None;
    }
    format!("{whole}{part:0<places$}").parse().ok()
}

/// Parse the app's rule-change JSON.
pub fn parse_setting(s: &str) -> R<Setting> {
    let v: Value = serde_json::from_str(s).map_err(|e| e.to_string())?;
    codec::setting_parse(&v)
}

/// Whether the instruction is for a payment this phone built (§3.5), or a move.
/// A scanned request checked against a wallet's payment also has a `script`,
/// but no `built`.
pub(crate) fn is_built(s: &str) -> bool {
    moves::is_move(s) || serde_json::from_str::<Value>(s).is_ok_and(|v| v["built"] == true)
}

/// Parse an intended payment (payee, sats, optional exact script hex), or `None` for an
/// empty string.
pub fn parse_intended(s: &str) -> R<Option<Intended>> {
    if s.trim().is_empty() {
        return Ok(None);
    }
    let v: Value = serde_json::from_str(s).map_err(|e| e.to_string())?;
    let o = v.as_object().ok_or("intended: not an object")?;
    Ok(Some(Intended {
        payee: codec::str_of(o, "payee")?.to_string(),
        amount: codec::u64_of(o, "sats")?,
        script: o
            .get("script")
            .map(|_| codec::unhex(codec::str_of(o, "script")?))
            .transpose()?,
    }))
}

/// The Relay PSBT for the signer, or why none can be shown: the rebuild must
/// succeed and the result must fit one BC-UR message (§3.1). Checked before an
/// approval is recorded, so nothing is confirmed or released that the phone
/// cannot then display.
fn signing_qr(ctx: &aegis_check::rules::Context, psbt: &[u8], txs: &[aegis_check::tx::Tx]) -> Result<Vec<u8>, String> {
    let relay = rebuild_bytes(ctx, psbt, txs).map_err(|e| format!("No signing QR can be made: {e:?}"))?;
    UrEncoder::psbt(&relay, 250).map_err(|_| {
        format!(
            "No signing QR can be made: the signing PSBT is {} bytes, over the {} byte QR transport limit.",
            relay.len(),
            MAX_MESSAGE_LEN - 5
        )
    })?;
    Ok(relay)
}

/// The limit [`signing_qr`] applies, less the CBOR head around the PSBT.
const MAX_SIGNER_BYTES: u64 = MAX_MESSAGE_LEN as u64 - 5;

/// A store for previews: the state it is given is thrown away.
struct Preview;

impl Store for Preview {
    type Error = core::convert::Infallible;
    fn commit(&mut self, _: &State) -> Result<(), Self::Error> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::fee_rate;

    /// A comma before the decimals is how many languages write them. "1,500" can
    /// also mean fifteen hundred, so it is refused (issue 884, F-26).
    #[test]
    fn a_fee_rate_takes_a_comma_but_guesses_nothing() {
        for (typed, rate) in [("2.5", 2_500), ("2,5", 2_500), ("0,25", 250), ("3", 3_000), ("1.500", 1_500), (",5", 500)] {
            assert_eq!(fee_rate(typed), Some(rate), "{typed}");
        }
        for typed in ["1,500", "1,500.5", "1.500,5", "2,5,1", "1,", ",", "0", "0,0", "-1", "2,5x", ""] {
            let want = (typed == "1,").then_some(1_000);
            assert_eq!(fee_rate(typed), want, "{typed}");
        }
    }
}
