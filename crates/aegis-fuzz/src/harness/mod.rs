//! Shared Aegis fuzzing targets and property checks for `aegis-fuzz` and `aegis-fuzz-afl`.
//!
//! No `src/lib.rs` is present by design: `crates/aegis-fuzz` is a binary-only workspace crate so
//! Gate G3d (`scripts/public_api.py`) skips it and requires no `public-api.txt` snapshot.

pub mod fixture;
#[cfg(test)]
mod mutate;
pub mod seeds;

use aegis_check::address::{
    address, base58check_decode, bech32_decode, bech32_encode, decode_address, decode_base58check,
    Network,
};
use aegis_check::intake::without_account_xpub;
use aegis_check::payee::{shown, Destination, PayeeName, MAX_NAME};
use aegis_check::psbt::{check_bytes, decode, DecodeResult};
use aegis_check::relay::{rebuild_bytes, unsigned_tx};
use aegis_check::rules::{check, findings, Decision, GlobalKey};
use aegis_check::tx::parse_tx;
use aegis_qr::bbqr::{self, Encoding, FileType};
use aegis_qr::bip21::{is_bip21, parse_bip21, parse_btc_amount, MAX_BIP21_LEN, MAX_MONEY_SATS};
use aegis_qr::ur::UrEncoder;
use aegis_qr::{Payload, Progress, Scanner, MAX_MESSAGE_LEN};
use std::fmt::Write as _;

/// Maximum frames processed from one fuzz buffer so adversarial `\n`-filled 64 KiB inputs stay
/// well within AFL++'s per-input timeout while still covering large multipart QR sequences.
const MAX_FUZZ_FRAMES: usize = 256;

/// Payload size threshold inside the inner fuzz loop for re-encoding through BC-UR and BBQr.
const MAX_ROUNDTRIP_PAYLOAD: usize = 8_192;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Qr,
    Psbt,
    Tx,
    Address,
}

impl Target {
    pub const ALL: [(&'static str, Target); 4] = [
        ("qr", Target::Qr),
        ("psbt", Target::Psbt),
        ("tx", Target::Tx),
        ("address", Target::Address),
    ];

    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .find_map(|&(n, target)| (n == name).then_some(target))
    }
}

/// Run the target's decoder and round-trip invariants on arbitrary fuzz bytes.
pub fn run(target: Target, data: &[u8]) {
    match target {
        Target::Qr => run_qr(data),
        Target::Psbt => run_psbt(data),
        Target::Tx => run_tx(data),
        Target::Address => run_address(data),
    }
}

// ---------------------------------------------------------------- Target: qr

fn run_qr(data: &[u8]) {
    let mut scanner = Scanner::new();
    for raw_frame in data
        .split(|&b| b == b'\n' || b == b'\0')
        .take(MAX_FUZZ_FRAMES)
    {
        let frame = String::from_utf8_lossy(raw_frame);
        match scanner.receive(&frame) {
            Ok(Progress::Incomplete { expected, .. }) => {
                if let Some(exp) = expected {
                    assert!(exp > 0, "expected frame count must be positive when known");
                }
            }
            Ok(Progress::Complete(payload)) => {
                let bytes = payload.bytes();
                assert!(!bytes.is_empty(), "completed QR payload is never empty");
                assert!(
                    bytes.len() <= MAX_MESSAGE_LEN,
                    "completed QR payload exceeds MAX_MESSAGE_LEN"
                );
                assert_eq!(
                    matches!(payload, Payload::Psbt(_)),
                    bytes.starts_with(b"psbt\xff"),
                    "Payload variant must match PSBT magic prefix"
                );
                // Completed scanner stays idempotent until reset.
                assert_eq!(
                    scanner.receive("ignored-after-complete"),
                    Ok(Progress::Complete(payload.clone()))
                );
                if bytes.len() <= MAX_ROUNDTRIP_PAYLOAD {
                    assert_qr_encoder_roundtrip(&payload);
                }
                scanner.reset();
            }
            Err(_) => {}
        }
    }
}

pub fn assert_qr_encoder_roundtrip(payload: &Payload) {
    match payload {
        Payload::Psbt(psbt_bytes) => {
            let ur_res = UrEncoder::psbt(psbt_bytes, 64);
            assert!(ur_res.is_ok(), "UrEncoder::psbt must accept bounded PSBT");
            if let Ok(mut enc) = ur_res {
                let mut ur_scanner = Scanner::new();
                let mut final_progress = None;
                for _ in 0..enc.seq_len() {
                    let frame = enc.next_part();
                    final_progress = Some(ur_scanner.receive(&frame));
                }
                assert_eq!(
                    final_progress,
                    Some(Ok(Progress::Complete(Payload::Psbt(psbt_bytes.clone()))))
                );
            }

            let bbqr_frames = bbqr::split(psbt_bytes, FileType::Psbt, Encoding::Base32, 80);
            assert!(
                bbqr_frames.is_some(),
                "bbqr::split Base32 must accept bounded PSBT"
            );
            if let Some(frames) = bbqr_frames {
                let mut bb_scanner = Scanner::new();
                let mut last = None;
                for frame in &frames {
                    last = Some(bb_scanner.receive(frame));
                }
                assert_eq!(
                    last,
                    Some(Ok(Progress::Complete(Payload::Psbt(psbt_bytes.clone()))))
                );
            }
        }
        Payload::Transaction(tx_bytes) => {
            let bbqr_frames = bbqr::split(tx_bytes, FileType::Transaction, Encoding::Hex, 80);
            assert!(
                bbqr_frames.is_some(),
                "bbqr::split Hex must accept bounded transaction payload"
            );
            if let Some(frames) = bbqr_frames {
                let mut bb_scanner = Scanner::new();
                let mut last = None;
                for frame in &frames {
                    last = Some(bb_scanner.receive(frame));
                }
                assert_eq!(
                    last,
                    Some(Ok(Progress::Complete(Payload::Transaction(
                        tx_bytes.clone()
                    ))))
                );
            }
        }
    }
}

// ---------------------------------------------------------------- Target: psbt

fn run_psbt(data: &[u8]) {
    let raw_decoded = decode(data);
    for fx in fixture::fixtures() {
        let stripped = without_account_xpub(&fx.enrollment, data);
        if stripped.as_ref() != data {
            assert!(
                stripped.len() < data.len(),
                "stripping own GLOBAL_XPUB must strictly shrink the PSBT"
            );
        }
        let decoded = if stripped.as_ref() == data {
            raw_decoded.clone()
        } else {
            decode(&stripped)
        };
        // Intake stripping never turns a malformed PSBT into a valid one or vice versa.
        assert_eq!(
            matches!(raw_decoded, DecodeResult::Ok(_)),
            matches!(decoded, DecodeResult::Ok(_)),
            "without_account_xpub must preserve structural PSBT validity"
        );

        let _ = check_bytes(&fx.ctx, data);
        let (decision, found) = check_bytes(&fx.ctx, &stripped);
        match &decoded {
            DecodeResult::Malformed(_) => {
                assert_eq!(decision, Decision::Reject);
                assert!(found.is_empty());
            }
            DecodeResult::Unsupported(_) => {
                assert_eq!(decision, Decision::Hold);
                assert!(found.is_empty());
            }
            DecodeResult::Ok(p) => {
                assert_eq!(decision, check(&fx.ctx, p));
                assert_eq!(found, findings(&fx.ctx, p));
                if decision == Decision::Matched {
                    assert!(found.is_empty());
                }
            }
        }

        check_relay_rebuild(fx, &stripped, &decoded);
        if stripped.as_ref() != data {
            check_relay_rebuild(fx, data, &raw_decoded);
        }
    }
}

fn check_relay_rebuild(
    fx: &fixture::EnrolledFixture,
    candidate: &[u8],
    candidate_decoded: &DecodeResult,
) {
    if let Ok(rebuilt) = rebuild_bytes(&fx.ctx, candidate, &fx.chain_txs) {
        assert!(
            rebuilt.starts_with(b"psbt\xff"),
            "rebuilt PSBT must start with BIP 174 magic"
        );
        assert!(
            matches!(candidate_decoded, DecodeResult::Ok(_)),
            "rebuild_bytes cannot succeed on undecodable bytes"
        );
        let rebuilt_decoded = decode(&rebuilt);
        assert!(
            matches!(rebuilt_decoded, DecodeResult::Ok(_)),
            "rebuilt PSBT v0 must decode cleanly"
        );
        if let (DecodeResult::Ok(orig_p), DecodeResult::Ok(rebuilt_p)) =
            (candidate_decoded, &rebuilt_decoded)
        {
            assert_eq!(rebuilt_p.psbt_version, 0, "Relay always writes PSBT v0");
            assert_eq!(
                rebuilt_p.txid, orig_p.txid,
                "rebuilt PSBT v0 must preserve unsigned txid"
            );
            assert_eq!(
                unsigned_tx(rebuilt_p).txid(),
                orig_p.txid,
                "rebuilt unsigned transaction must hash to the same txid"
            );
            assert_eq!(
                check(&fx.ctx, rebuilt_p),
                Decision::Matched,
                "rebuilt PSBT v0 must MATCH under check"
            );
            assert_eq!(
                check_bytes(&fx.ctx, &rebuilt),
                (Decision::Matched, Vec::new()),
                "rebuilt PSBT v0 must MATCH with zero findings under check_bytes"
            );
            assert!(
                !rebuilt_p.global_keys.contains(&GlobalKey::Xpub),
                "rebuilt PSBT v0 must carry no GLOBAL_XPUB"
            );
            assert_eq!(
                without_account_xpub(&fx.enrollment, &rebuilt).as_ref(),
                rebuilt.as_slice()
            );
            assert_eq!(
                rebuild_bytes(&fx.ctx, &rebuilt, &fx.chain_txs),
                Ok(rebuilt),
                "canonical PSBT v0 rebuild must be idempotent"
            );
        }
    }
}

// ---------------------------------------------------------------- Target: tx

fn run_tx(data: &[u8]) {
    if let Ok(tx) = parse_tx(data, true) {
        assert!(
            !tx.inputs.is_empty(),
            "allow_witness=true rejects 0-input transactions"
        );
        let ser = tx.serialize();
        assert_eq!(
            ser.as_slice(),
            data,
            "parse_tx(data, true) must accept only canonical network serialization"
        );
        let reparsed = parse_tx(&ser, true);
        assert_eq!(reparsed.as_ref(), Ok(&tx));
        let txid = tx.txid();
        if let Ok(ref tx2) = reparsed {
            assert_eq!(tx2.txid(), txid);
        }

        let no_wit = tx.serialize_no_witness();
        for allow in [false, true] {
            let stripped = parse_tx(&no_wit, allow);
            assert!(
                stripped.is_ok(),
                "non-empty witness-stripped tx must re-parse"
            );
            if let Ok(stx) = stripped {
                assert!(!stx.has_witness());
                assert_eq!(stx.serialize(), no_wit);
                assert_eq!(stx.txid(), txid);
            }
        }
    }

    if let Ok(tx) = parse_tx(data, false) {
        assert!(
            !tx.has_witness(),
            "allow_witness=false never populates witness stacks"
        );
        let no_wit = tx.serialize_no_witness();
        let ser = tx.serialize();
        assert_eq!(ser, no_wit);
        assert_eq!(
            no_wit.as_slice(),
            data,
            "parse_tx(data, false) must accept only canonical non-witness serialization"
        );
        let reparsed = parse_tx(&no_wit, false);
        assert_eq!(reparsed.as_ref(), Ok(&tx));
        let txid = tx.txid();
        if let Ok(ref tx2) = reparsed {
            assert_eq!(tx2.txid(), txid);
        }
        if !tx.inputs.is_empty() {
            assert_eq!(parse_tx(&no_wit, true), Ok(tx));
        }
    }
}

// ---------------------------------------------------------------- Target: address

const NETWORKS: [Network; 4] = [
    Network::Mainnet,
    Network::Testnet,
    Network::Signet,
    Network::Regtest,
];

fn run_address(data: &[u8]) {
    // 1. Arbitrary byte slice treated as a raw output script.
    for net in NETWORKS {
        if let Some(encoded) = address(net, data) {
            assert_eq!(
                decode_address(net, &encoded),
                Some(data.to_vec()),
                "address -> decode_address script round-trip failed"
            );
            let dest = Destination::read(net, &encoded);
            assert!(
                dest.is_ok(),
                "Destination::read must accept every address() output"
            );
            if let Ok(d) = dest {
                assert_eq!(d.script(), data);
                assert_eq!(d.address(), encoded);
            }
        }
    }

    // 2. UTF-8 string views (exact UTF-8 when valid, plus lossy UTF-8 when invalid).
    if let Ok(valid_str) = core::str::from_utf8(data) {
        check_address_str(valid_str);
    } else {
        let lossy = String::from_utf8_lossy(data);
        check_address_str(&lossy);
    }
}

fn check_address_str(text: &str) {
    if let Some((hrp, words, variant)) = bech32_decode(text) {
        let reencoded = bech32_encode(&hrp, &words, variant);
        assert_eq!(
            reencoded.as_deref(),
            Some(text.to_ascii_lowercase().as_str())
        );
        if let Some(ref enc) = reencoded {
            assert_eq!(
                bech32_decode(enc),
                Some((hrp, words, variant)),
                "bech32_encode -> bech32_decode round-trip failed"
            );
        }
    }

    if let Some((version, payload)) = base58check_decode(text) {
        assert!(!text.is_empty() && text.len() <= 128);
        if payload.len() == 20 && text.len() <= 35 {
            let matching_net = match version {
                0x00 | 0x05 => Some(Network::Mainnet),
                0x6f | 0xc4 => Some(Network::Testnet),
                _ => None,
            };
            if let Some(net) = matching_net {
                let script = decode_base58check(net, text);
                assert!(
                    script.is_some(),
                    "20-byte versioned Base58Check must decode"
                );
                if let Some(s) = script {
                    assert_eq!(address(net, &s).as_deref(), Some(text));
                }
            }
        }
    }

    for net in NETWORKS {
        if let Some(script) = decode_address(net, text) {
            let canonical = address(net, &script);
            assert!(
                canonical.is_some(),
                "decoded address script must re-encode on the same network"
            );
            if let Some(ref addr_str) = canonical {
                assert!(
                    addr_str == text || *addr_str == text.to_ascii_lowercase(),
                    "canonical address must match input up to Bech32 ASCII case"
                );
                assert_eq!(decode_address(net, addr_str), Some(script.clone()));
                let dest = Destination::read(net, text);
                assert!(dest.is_ok());
                if let Ok(d) = dest {
                    assert_eq!(d.script(), script.as_slice());
                    assert_eq!(d.address(), addr_str);
                }
            }
        }

        if let Ok(dest) = Destination::read(net, text) {
            let trimmed = text.trim();
            assert!(dest.address() == trimmed || dest.address() == trimmed.to_ascii_lowercase());
            assert_eq!(
                decode_address(net, dest.address()),
                Some(dest.script().to_vec())
            );
            assert_eq!(address(net, dest.script()).as_deref(), Some(dest.address()));
            let ungrouped: String = dest.grouped().chars().filter(|&c| c != ' ').collect();
            assert_eq!(ungrouped, dest.address());
            let (head, tail) = dest.ends();
            assert!(dest.address().starts_with(head));
            assert!(dest.address().ends_with(tail));
        }
    }

    // Payee name parsing and safe display rendering.
    let rendered = shown(text);
    assert!(!rendered.is_empty());
    if let Ok(name) = PayeeName::read(text) {
        assert!(name.as_str().chars().count() <= MAX_NAME);
        assert_eq!(PayeeName::read(name.as_str()), Ok(name.clone()));
        assert!(name.looks_like(name.as_str()));
        assert!(name.looks_like(text));
    }

    // BIP 21 URI and BTC decimal amount parsing.
    if let Ok(sats) = parse_btc_amount(text) {
        assert!((1..=MAX_MONEY_SATS).contains(&sats));
        let canonical_btc = format!("{}.{:08}", sats / 100_000_000, sats % 100_000_000);
        assert_eq!(parse_btc_amount(&canonical_btc), Ok(sats));
    }

    let has_prefix = is_bip21(text);
    if let Ok(uri) = parse_bip21(text) {
        assert!(has_prefix, "parse_bip21 succeeded while is_bip21 was false");
        assert!(!uri.address.is_empty());
        if let Some(sats) = uri.amount_sats {
            assert!((1..=MAX_MONEY_SATS).contains(&sats));
        }
        let rebuilt = format_canonical_bip21(&uri);
        if rebuilt.len() <= MAX_BIP21_LEN {
            assert_eq!(parse_bip21(&rebuilt), Ok(uri.clone()));
        }
        for net in NETWORKS {
            if let Some(script) = decode_address(net, &uri.address) {
                assert!(address(net, &script).is_some());
            }
        }
    }
}

fn percent_encode_component(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for &b in s.as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

fn format_canonical_bip21(uri: &aegis_qr::bip21::Bip21) -> String {
    let mut out = format!("bitcoin:{}", uri.address);
    let mut params = Vec::new();
    if let Some(sats) = uri.amount_sats {
        params.push(format!(
            "amount={}.{:08}",
            sats / 100_000_000,
            sats % 100_000_000
        ));
    }
    if let Some(ref label) = uri.label {
        params.push(format!("label={}", percent_encode_component(label)));
    }
    if let Some(ref message) = uri.message {
        params.push(format!("message={}", percent_encode_component(message)));
    }
    if !params.is_empty() {
        out.push('?');
        out.push_str(&params.join("&"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use mutate::{mutated, Random};

    #[test]
    fn target_lookup_matches_all_four_names() {
        for (name, target) in Target::ALL {
            assert_eq!(Target::from_name(name), Some(target));
        }
        assert_eq!(Target::from_name(""), None);
        assert_eq!(Target::from_name("unknown"), None);
    }

    #[test]
    fn empty_and_seed_corpora_satisfy_all_target_invariants() {
        for (name, target) in Target::ALL {
            run(target, &[]);
            let corpus = seeds::inputs(target);
            assert!(
                corpus.len() >= 6,
                "target {name} should have valid + edge-case seeds"
            );
            for (idx, seed) in corpus.iter().enumerate() {
                run(target, seed);
                assert!(
                    seed.len() <= 65_536,
                    "target {name} seed-{idx:03} exceeds 64 KiB AFL limit"
                );
            }
        }
    }

    #[test]
    fn qr_valid_seeds_round_trip_through_scanner_and_encoders() {
        let mut completed_psbts = 0usize;
        let mut completed_txs = 0usize;
        for seed in seeds::inputs(Target::Qr) {
            let mut scanner = Scanner::new();
            for raw in seed.split(|&b| b == b'\n' || b == b'\0') {
                let text = String::from_utf8_lossy(raw);
                if let Ok(Progress::Complete(payload)) = scanner.receive(&text) {
                    assert_qr_encoder_roundtrip(&payload);
                    match payload {
                        Payload::Psbt(_) => completed_psbts += 1,
                        Payload::Transaction(_) => completed_txs += 1,
                    }
                    scanner.reset();
                }
            }
        }
        assert!(
            completed_psbts >= 8,
            "expected UR, BBQr (H/2/Z), Base64, and Hex PSBT seeds to complete, got {completed_psbts}"
        );
        assert!(
            completed_txs >= 3,
            "expected BBQr and Hex transaction seeds to complete, got {completed_txs}"
        );
    }

    #[test]
    fn psbt_fixtures_exercise_intake_match_wait_hold_and_relay_rebuild() {
        for fx in fixture::fixtures() {
            // Matched PSBT v0 rebuilds cleanly with no GLOBAL_XPUB.
            assert_eq!(
                check_bytes(&fx.ctx, &fx.matched_psbt_v0),
                (Decision::Matched, Vec::new())
            );
            let rebuilt_v0 = rebuild_bytes(&fx.ctx, &fx.matched_psbt_v0, &fx.chain_txs)
                .expect("matched v0 must rebuild");

            // Own GLOBAL_XPUB holds raw PSBT, strips cleanly at intake, and rebuilds to identical v0.
            assert_eq!(
                check_bytes(&fx.ctx, &fx.matched_with_own_xpub).0,
                Decision::Hold
            );
            let stripped = without_account_xpub(&fx.enrollment, &fx.matched_with_own_xpub);
            assert_eq!(stripped.as_ref(), fx.matched_psbt_v0.as_slice());
            assert_eq!(
                rebuild_bytes(&fx.ctx, &stripped, &fx.chain_txs).as_ref(),
                Ok(&rebuilt_v0)
            );

            // Matched PSBT v2 decodes, matches, and rebuilds into the exact same canonical PSBT v0.
            assert_eq!(
                check_bytes(&fx.ctx, &fx.matched_psbt_v2),
                (Decision::Matched, Vec::new())
            );
            assert_eq!(
                rebuild_bytes(&fx.ctx, &fx.matched_psbt_v2, &fx.chain_txs),
                Ok(rebuilt_v0)
            );

            // Foreign GLOBAL_XPUB stays after intake and holds.
            assert_eq!(
                without_account_xpub(&fx.enrollment, &fx.foreign_xpub_psbt).as_ref(),
                fx.foreign_xpub_psbt.as_slice()
            );
            assert_eq!(
                check_bytes(&fx.ctx, &fx.foreign_xpub_psbt).0,
                Decision::Hold
            );

            // Cooling-off payee returns Decision::Wait.
            assert_eq!(check_bytes(&fx.ctx, &fx.wait_psbt_v0).0, Decision::Wait);
        }
    }

    fn check_mutated_corpus(target: Target, iterations: usize) {
        let corpus = seeds::inputs(target);
        let mut rng = Random(0xA361_5F02_2026_1230 ^ (target as u64));
        for _ in 0..iterations {
            let candidate = mutated(&mut rng, &corpus);
            run(target, &candidate);
        }
    }

    #[test]
    fn mutated_qr_corpus_keeps_every_invariant() {
        check_mutated_corpus(Target::Qr, 600);
    }

    #[test]
    fn mutated_psbt_corpus_keeps_every_invariant() {
        check_mutated_corpus(Target::Psbt, 600);
    }

    #[test]
    fn mutated_tx_corpus_keeps_every_invariant() {
        check_mutated_corpus(Target::Tx, 1_000);
    }

    #[test]
    fn mutated_address_corpus_keeps_every_invariant() {
        check_mutated_corpus(Target::Address, 1_000);
    }
}
