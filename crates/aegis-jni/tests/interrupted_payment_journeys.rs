//! End-to-end honest-owner interrupted-payment regression journeys (`J0`–`J7`)
//! across `aegis-check`, `aegis-jni`, `aegis-chain`, `aegis-trezor`, and `aegis-qr`.
//!
//! Every numeric expectation is derived from hand-worked BIP 141 weight / `vsize`
//! arithmetic and the specification rules in `aegis/promises.md` and
//! `aegis/phone-verifier.md`:
//! - 2-input, 2-output P2WPKH: `base = 10 + 2*41 + 2*31 = 154` B,
//!   `witness = 2 + 2*(1 + 72 + 34) = 216` B, `weight = 4*154 + 216 = 832` WU,
//!   `nominal_vsize = 832 / 4 = 208` vB.
//! - 2-input, 1-output P2WPKH (no change): `base = 10 + 2*41 + 1*31 = 123` B,
//!   `witness = 216` B, `weight = 4*123 + 216 = 708` WU,
//!   `nominal_vsize = 708 / 4 = 177` vB.
#![forbid(unsafe_code)]

#[path = "../../aegis-trezor/tests/support/mod.rs"]
mod trezor_support;

#[path = "../../aegis-chain/tests/support/mod.rs"]
mod chain_support;

use std::collections::{BTreeMap, BTreeSet};

use aegis_chain::electrum::script_hash;
use aegis_chain::header::{check_pow, Header, Network as ChainNet};
use aegis_chain::merkle::merkle_root;
use aegis_chain::Transport;
use aegis_check::address::{address, Network};
use aegis_check::psbt::{decode, DecodeResult};
use aegis_check::relay::write_psbt_v0;
use aegis_check::rules::{
    nominal_vsize, Chain, Decision, OutPoint, PerChain, ScriptKind, TxOut, Txid, DAY,
};
use aegis_check::signed::{check_signed, Approved, SignedFinding};
use aegis_check::state::{Method, Setting};
use aegis_check::tx::{self, sha256d, Tx, TxIn};
use aegis_jni::app::{App, Sink};
use aegis_jni::codec::{
    chain_store, hex, ledger_public_keys, ledger_signed_nonces, txid_display, unhex, ChainInput,
    Recent,
};
use aegis_jni::sync::{self, Link, Plan as SyncPlan, Settings};
use aegis_jni::trezor::Trezor;
use aegis_qr::ur::UrEncoder;
use aegis_qr::{Payload, Progress, Scanner};
use aegis_trezor::Session as TrezorSession;
use chain_support::FakeServer;
use serde_json::{json, Map, Value};
use trezor_support::{encode, fields, healthy, messages, packets, public_key, Wallet, V};

const T0: u64 = 1_800_000_000;
const FINAL_RBF: u32 = 0xffff_fffd;

/// BIP 173 P2WPKH test vector script (22 bytes) for enrolled payee Alice.
const ALICE_SCRIPT_HEX: &str = "0014751e76e8199196d454941c45d1b3a323f1433bd6";
/// Distinct external non-wallet P2WPKH script for competing external spends.
const EXTERNAL_SCRIPT_HEX: &str = "00149999999999999999999999999999999999999999";

fn unhex_bytes(s: &str) -> Vec<u8> {
    unhex(s).expect("valid hex")
}

fn alice_addr() -> String {
    address(Network::Regtest, &unhex_bytes(ALICE_SCRIPT_HEX)).expect("regtest alice address")
}

fn wallet_descriptor(w: &Wallet) -> String {
    format!(
        "wpkh([a50e915c/84h/1h/0h]{}/<0;1>/*)",
        trezor_support::xpub_text(&w.enrollment.xpub)
    )
}

fn sign_tx_with_wallet(
    w: &Wallet,
    unsigned: &Tx,
    input_paths: &[(u32, u32)],
    funding: &[TxOut],
) -> Tx {
    use hmac::{Hmac, Mac};
    use k256::elliptic_curve::sec1::ToEncodedPoint;
    use k256::elliptic_curve::PrimeField;
    use k256::{ProjectivePoint, Scalar};
    use sha2::Sha512;

    let point = |k: &Scalar| -> [u8; 33] {
        (ProjectivePoint::GENERATOR * k)
            .to_affine()
            .to_encoded_point(true)
            .as_bytes()
            .try_into()
            .unwrap()
    };
    let child = |key: Scalar, code: [u8; 32], idx: u32| -> (Scalar, [u8; 32]) {
        let mut mac = Hmac::<Sha512>::new_from_slice(&code).unwrap();
        mac.update(&point(&key));
        mac.update(&idx.to_be_bytes());
        let out = mac.finalize().into_bytes();
        let il: [u8; 32] = out[..32].try_into().unwrap();
        let next_key = key + Scalar::from_repr(il.into()).unwrap();
        let next_code: [u8; 32] = out[32..].try_into().unwrap();
        (next_key, next_code)
    };

    let mut signed = unsigned.clone();
    for (n, &(branch, index)) in input_paths.iter().enumerate() {
        let (k1, c1) = child(w.key, w.code, branch);
        let (k2, _) = child(k1, c1, index);
        let code = aegis_check::sighash::p2wpkh_script_code(&funding[n].script[2..]);
        let digest = aegis_check::sighash::bip143(unsigned, n, &code, funding[n].value, 1).unwrap();
        let sk = k256::ecdsa::SigningKey::from_bytes(&k2.to_bytes()).unwrap();
        let sig: k256::ecdsa::Signature =
            k256::ecdsa::signature::hazmat::PrehashSigner::sign_prehash(&sk, &digest).unwrap();
        let sig = sig.normalize_s().unwrap_or(sig);
        let mut der = sig.to_der().as_bytes().to_vec();
        der.push(0x01);
        signed.inputs[n].witness = vec![der, point(&k2).to_vec()];
    }
    signed
}

#[derive(Clone, Default)]
struct Disk {
    auth: bool,
    fail: bool,
    config: Vec<u8>,
    ledger: Vec<u8>,
    last_config_changed: Option<bool>,
    writes: usize,
    chain_json: String,
    header_store: Option<Vec<u8>>,
}

impl Disk {
    fn authed() -> Self {
        Self {
            auth: true,
            ..Self::default()
        }
    }
}

impl Sink for Disk {
    fn write(&mut self, config: &[u8], config_changed: bool, ledger: &[u8]) -> Result<(), String> {
        if self.fail {
            return Err("disk full".into());
        }
        if config_changed && !self.auth {
            return Err("owner authentication required for config write".into());
        }
        self.config = config.to_vec();
        self.ledger = ledger.to_vec();
        self.last_config_changed = Some(config_changed);
        self.writes += 1;
        Ok(())
    }
}

#[derive(Clone)]
struct RegtestChain {
    headers: Vec<Header>,
    block_txs: Vec<Vec<Tx>>,
    mempool: Vec<Tx>,
}

impl RegtestChain {
    fn new(base_time: u32) -> Self {
        let genesis_merkle: [u8; 32] =
            unhex_bytes("3ba3edfd7a7b12b27ac72c3e67768f617fc81bc3888a51323a9fb8aa4b1e5e4a")
                .try_into()
                .unwrap();
        let genesis = Header {
            version: 1,
            prev: [0u8; 32],
            merkle_root: genesis_merkle,
            time: 1_296_688_602,
            bits: 0x207f_ffff,
            nonce: 2,
        };
        assert_eq!(
            txid_display(&genesis.hash()),
            "0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206"
        );
        let mut chain = Self {
            headers: vec![genesis],
            block_txs: vec![vec![]],
            mempool: vec![],
        };
        for i in 0..11 {
            let t = base_time - (10 - i) * 60;
            chain.mine_block(t, vec![], 0);
        }
        chain
    }

    fn tip_height(&self) -> u64 {
        (self.headers.len() - 1) as u64
    }

    fn truncate_to(&mut self, height: u64) {
        let keep = (height as usize) + 1;
        self.headers.truncate(keep);
        self.block_txs.truncate(keep);
    }

    fn coinbase(height: u64, branch_tag: u32) -> Tx {
        let mut script_sig = Vec::new();
        script_sig.extend_from_slice(&height.to_le_bytes());
        script_sig.extend_from_slice(&branch_tag.to_le_bytes());
        let mut out_script = vec![0x6a, 24];
        out_script.extend_from_slice(&[0xaa; 24]);
        Tx {
            version: 2,
            inputs: vec![TxIn {
                prevout: OutPoint {
                    txid: [0u8; 32],
                    vout: u32::MAX,
                },
                script_sig,
                sequence: 0xffff_ffff,
                witness: vec![],
            }],
            outputs: vec![TxOut {
                value: 5_000_000_000,
                script: out_script,
            }],
            locktime: 0,
        }
    }

    fn merkle_tree(txids: &[Txid]) -> (Txid, Vec<(u32, Vec<Txid>)>) {
        assert!(!txids.is_empty());
        let mut proofs: Vec<(u32, Vec<Txid>)> =
            (0..txids.len()).map(|i| (i as u32, Vec::new())).collect();
        let mut level: Vec<Txid> = txids.to_vec();
        let mut indices: Vec<usize> = (0..txids.len()).collect();
        while level.len() > 1 {
            if !level.len().is_multiple_of(2) {
                let last = *level.last().unwrap();
                level.push(last);
            }
            for orig_idx in 0..txids.len() {
                let pos = indices[orig_idx];
                let sib = if pos.is_multiple_of(2) {
                    pos + 1
                } else {
                    pos - 1
                };
                proofs[orig_idx].1.push(level[sib]);
                indices[orig_idx] = pos / 2;
            }
            let mut next = Vec::with_capacity(level.len() / 2);
            for pair in level.chunks_exact(2) {
                let mut buf = [0u8; 64];
                buf[..32].copy_from_slice(&pair[0]);
                buf[32..].copy_from_slice(&pair[1]);
                next.push(sha256d(&buf));
            }
            level = next;
        }
        let root = level[0];
        for (i, (pos, branch)) in proofs.iter().enumerate() {
            assert_eq!(merkle_root(&txids[i], *pos, branch), Some(root));
        }
        (root, proofs)
    }

    fn mine_block(&mut self, time: u32, txs: Vec<Tx>, branch_tag: u32) -> u64 {
        self.mine_block_with_bits(time, txs, branch_tag, 0x207f_ffff)
    }

    fn mine_block_with_bits(&mut self, time: u32, txs: Vec<Tx>, branch_tag: u32, bits: u32) -> u64 {
        let height = self.headers.len() as u64;
        let prev = self.headers.last().unwrap().hash();
        let mut all_txs = Vec::with_capacity(1 + txs.len());
        all_txs.push(Self::coinbase(height, branch_tag));
        let mined_ids: BTreeSet<Txid> = txs.iter().map(Tx::txid).collect();
        self.mempool.retain(|m| !mined_ids.contains(&m.txid()));
        all_txs.extend(txs);
        let txids: Vec<Txid> = all_txs.iter().map(Tx::txid).collect();
        let (root, _) = Self::merkle_tree(&txids);
        let params = ChainNet::Regtest.params();
        let mut hdr = Header {
            version: 0x2000_0000,
            prev,
            merkle_root: root,
            time,
            bits,
            nonce: 0,
        };
        while check_pow(&hdr, &params).is_err() {
            hdr.nonce = hdr.nonce.checked_add(1).expect("regtest pow found");
        }
        self.headers.push(hdr);
        self.block_txs.push(all_txs);
        height
    }

    fn server_state(&self) -> Value {
        let headers_hex: Vec<String> = self.headers.iter().map(|h| hex(&h.serialize())).collect();
        let mut txs_map = Map::new();
        let mut merkle_map = Map::new();
        let mut out_scripts: BTreeMap<OutPoint, Vec<u8>> = BTreeMap::new();
        for txs in &self.block_txs {
            for t in txs {
                let id = t.txid();
                for (vout, o) in t.outputs.iter().enumerate() {
                    out_scripts.insert(
                        OutPoint {
                            txid: id,
                            vout: vout as u32,
                        },
                        o.script.clone(),
                    );
                }
            }
        }
        for t in &self.mempool {
            let id = t.txid();
            for (vout, o) in t.outputs.iter().enumerate() {
                out_scripts.insert(
                    OutPoint {
                        txid: id,
                        vout: vout as u32,
                    },
                    o.script.clone(),
                );
            }
        }

        let mut history_by_sh: BTreeMap<String, Vec<(i64, String)>> = BTreeMap::new();
        let mut touch = |script: &[u8], height: i64, disp_id: &str| {
            let sh = script_hash(script);
            let list = history_by_sh.entry(sh).or_default();
            if !list.iter().any(|(_, existing)| existing == disp_id) {
                list.push((height, disp_id.to_string()));
            }
        };

        for (height, txs) in self.block_txs.iter().enumerate() {
            if txs.is_empty() {
                continue;
            }
            let txids: Vec<Txid> = txs.iter().map(Tx::txid).collect();
            let (_, proofs) = Self::merkle_tree(&txids);
            for (idx, t) in txs.iter().enumerate() {
                let disp = txid_display(&txids[idx]);
                txs_map.insert(disp.clone(), json!(hex(&t.serialize())));
                let (pos, branch) = &proofs[idx];
                let branch_hex: Vec<String> = branch.iter().map(txid_display).collect();
                merkle_map.insert(
                    disp.clone(),
                    json!({
                        "block_height": height,
                        "pos": pos,
                        "merkle": branch_hex,
                    }),
                );
                for o in &t.outputs {
                    touch(&o.script, height as i64, &disp);
                }
                for inp in &t.inputs {
                    if let Some(s) = out_scripts.get(&inp.prevout) {
                        touch(s, height as i64, &disp);
                    }
                }
            }
        }

        for t in &self.mempool {
            let disp = txid_display(&t.txid());
            txs_map.insert(disp.clone(), json!(hex(&t.serialize())));
            for o in &t.outputs {
                touch(&o.script, 0, &disp);
            }
            for inp in &t.inputs {
                if let Some(s) = out_scripts.get(&inp.prevout) {
                    touch(s, 0, &disp);
                }
            }
        }

        let mut history_map = Map::new();
        for (sh, items) in history_by_sh {
            let arr: Vec<Value> = items
                .into_iter()
                .map(|(h, id)| json!({"tx_hash": id, "height": h}))
                .collect();
            history_map.insert(sh, Value::Array(arr));
        }

        json!({
            "headers": headers_hex,
            "txs": txs_map,
            "merkle": merkle_map,
            "history": history_map,
        })
    }
}

struct MemLink {
    server: FakeServer,
    pending: Vec<u8>,
    saved_store: Option<Vec<u8>>,
    drop_after_writes: Option<usize>,
    writes_seen: usize,
}

impl MemLink {
    fn new(chain: &RegtestChain) -> Self {
        Self {
            server: FakeServer::new(&chain.server_state()),
            pending: Vec::new(),
            saved_store: None,
            drop_after_writes: None,
            writes_seen: 0,
        }
    }
}

impl Link for MemLink {
    fn read(&mut self, max: usize) -> Option<Vec<u8>> {
        if let Some(limit) = self.drop_after_writes {
            if self.writes_seen >= limit {
                return None;
            }
        }
        if self.pending.is_empty() {
            let line = self.server.recv(max).ok()?;
            self.pending = (line + "\n").into_bytes();
        }
        let n = self.pending.len().min(max);
        Some(self.pending.drain(..n).collect())
    }

    fn write(&mut self, b: &[u8]) -> bool {
        self.writes_seen += 1;
        let Ok(s) = std::str::from_utf8(b) else {
            return false;
        };
        let Some(line) = s.strip_suffix('\n') else {
            return false;
        };
        self.server.send(line).is_ok()
    }

    fn save(&mut self, store: &[u8]) -> bool {
        self.saved_store = Some(store.to_vec());
        true
    }
}

fn regtest_settings() -> Settings {
    Settings::parse(r#"{"network": "regtest", "checkpoint": null}"#).unwrap()
}

fn sync_and_observe(
    app: &mut App,
    disk: &mut Disk,
    regtest: &RegtestChain,
    now: u64,
    boot: &str,
    uptime: u64,
    use_saved_store: bool,
) -> Result<ChainInput, Value> {
    app.tick(uptime);
    let plan = SyncPlan::parse(&app.sync_plan().unwrap().to_json()).unwrap();
    let mut link = MemLink::new(regtest);
    let store_in = if use_saved_store {
        disk.header_store.as_deref()
    } else {
        None
    };
    let raw = sync::sync(&mut link, &plan, &regtest_settings(), store_in, now);
    let parsed: Value = serde_json::from_str(&raw).unwrap();
    if parsed["result"] != "ok" {
        return Err(parsed);
    }
    if let Some(s) = link.saved_store {
        disk.header_store = Some(s);
    }
    let stored = chain_store(&parsed["chain"].to_string(), now, boot, uptime).unwrap();
    disk.chain_json = stored;
    let chain_in = app.chain(&disk.chain_json, now).unwrap();
    let obs = app.observe_chain(disk, &chain_in, now);
    assert_eq!(obs["result"], "ok", "observe_chain failed: {obs}");
    Ok(chain_in)
}

fn fund_wallet_utxos(w: &Wallet, coins: &[(u32, u64)], seed: u8) -> Tx {
    let outputs: Vec<TxOut> = coins
        .iter()
        .map(|&(idx, val)| TxOut {
            value: val,
            script: w.script(0, idx),
        })
        .collect();
    Tx {
        version: 2,
        inputs: vec![TxIn {
            prevout: OutPoint {
                txid: [seed; 32],
                vout: 0,
            },
            script_sig: vec![seed; 8],
            sequence: 0xffff_fffe,
            witness: vec![],
        }],
        outputs,
        locktime: 0,
    }
}

fn build_custom_psbt(
    w: &Wallet,
    funding_txs: &[Tx],
    inputs_spec: &[(usize, u32, u32, u32)],
    payee_outputs: &[(&str, u64)],
    change_spec: Option<(u32, u64)>,
    sequence: u32,
    locktime: u32,
) -> (Vec<u8>, Tx) {
    let mut outputs: Vec<TxOut> = payee_outputs
        .iter()
        .map(|&(s_hex, val)| TxOut {
            value: val,
            script: unhex_bytes(s_hex),
        })
        .collect();
    let mut output_maps: Vec<Vec<(Vec<u8>, Vec<u8>)>> = vec![vec![]; outputs.len()];

    if let Some((chg_idx, chg_val)) = change_spec {
        let dk = w
            .enrollment
            .derive(Chain::Internal, chg_idx)
            .expect("derive internal");
        outputs.push(TxOut {
            value: chg_val,
            script: dk.script.clone(),
        });
        let mut key = vec![0x02u8];
        key.extend_from_slice(&dk.origin.key);
        let mut val = dk.origin.fingerprint.to_vec();
        for step in &dk.origin.path {
            val.extend_from_slice(&step.to_le_bytes());
        }
        output_maps.push(vec![(key, val)]);
    }

    let mut tx_inputs = Vec::with_capacity(inputs_spec.len());
    let mut input_maps = Vec::with_capacity(inputs_spec.len());
    for &(f_idx, vout, branch, k_idx) in inputs_spec {
        let ftx = &funding_txs[f_idx];
        tx_inputs.push(TxIn {
            prevout: OutPoint {
                txid: ftx.txid(),
                vout,
            },
            script_sig: vec![],
            sequence,
            witness: vec![],
        });
        let chain_enum = if branch == 0 {
            Chain::External
        } else {
            Chain::Internal
        };
        let dk = w
            .enrollment
            .derive(chain_enum, k_idx)
            .expect("derive input");
        let mut wu = Vec::new();
        tx::write_txout(&mut wu, &ftx.outputs[vout as usize]);
        let mut bip32_k = vec![0x06u8];
        bip32_k.extend_from_slice(&dk.origin.key);
        let mut bip32_v = dk.origin.fingerprint.to_vec();
        for step in &dk.origin.path {
            bip32_v.extend_from_slice(&step.to_le_bytes());
        }
        input_maps.push(vec![
            (vec![0x00], ftx.serialize_no_witness()),
            (vec![0x01], wu),
            (bip32_k, bip32_v),
        ]);
    }

    let unsigned = Tx {
        version: 2,
        inputs: tx_inputs,
        outputs,
        locktime,
    };
    let psbt = write_psbt_v0(&unsigned, &input_maps, &output_maps);
    (psbt, unsigned)
}

/// Verify exact counted wallet 24h debit using hand-worked integer threshold probes
/// against `day_cap = 200_000`:
/// - When `counted` sats are already charged in the 24h window, a probe payment on a
///   separate unspent coin `0/2` (`300,000` sats) with total debit `200_000 - counted`
///   must NOT trigger `day_cap_exceeded` (sum = `200,000`), whereas `200_000 - counted + 1`
///   must trigger `WAIT` with `day_cap_exceeded` (`expected = 200,000`, `actual = 200,001`).
fn assert_wallet_24h_counted(
    app: &App,
    w: &Wallet,
    funding_tx: &Tx,
    chain: &ChainInput,
    now: u64,
    expected_counted: u64,
) {
    let headroom = 200_000u64
        .checked_sub(expected_counted)
        .expect("expected_counted <= 200_000");
    // Probe spends UTXO vout 2 (`300,000` sats on `0/2`) with `fee = 1,000` sats (`<= 1,410` cap).
    if headroom >= 2_000 {
        let pay_exact = headroom - 1_000;
        let change_exact = 300_000 - headroom;
        let (psbt_ok, _) = build_custom_psbt(
            w,
            std::slice::from_ref(funding_tx),
            &[(0, 2, 0, 2)],
            &[(ALICE_SCRIPT_HEX, pay_exact)],
            Some((2, change_exact)),
            FINAL_RBF,
            0,
        );
        let r_ok = app.check(&psbt_ok, chain, now, None);
        if r_ok["decision"] != "MATCH" {
            assert_eq!(
                r_ok["decision"], "WAIT",
                "unexpected probe decision at exact 24h headroom {headroom}: {r_ok}"
            );
            let findings: Vec<&str> = r_ok["findings"]
                .as_array()
                .unwrap()
                .iter()
                .map(|f| f.as_str().unwrap())
                .collect();
            assert!(
                !findings
                    .iter()
                    .any(|f| f.contains("brings the last 24 hours to")),
                "expected {expected_counted} counted (headroom {headroom} must not exceed 200,000 day_cap): {findings:?}"
            );
        }
    }
    let debit_over = headroom + 1;
    let pay_over = debit_over - 1_000;
    let change_over = 300_000 - debit_over;
    let (psbt_over, _) = build_custom_psbt(
        w,
        std::slice::from_ref(funding_tx),
        &[(0, 2, 0, 2)],
        &[(ALICE_SCRIPT_HEX, pay_over)],
        Some((2, change_over)),
        FINAL_RBF,
        0,
    );
    let r_over = app.check(&psbt_over, chain, now, None);
    assert_eq!(
        r_over["decision"], "WAIT",
        "expected {expected_counted} counted (headroom + 1 = {debit_over} should WAIT): {r_over}"
    );
    let findings_over: Vec<&str> = r_over["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| f.as_str().unwrap())
        .collect();
    assert!(
        findings_over.iter().any(|f| f.contains(
            "This payment brings the last 24 hours to 200001 sats, above your daily cap."
        )),
        "expected DayCapExceeded(200001) at {expected_counted} + {debit_over}: {findings_over:?}"
    );
}

fn setup_wallet(
    payment_cap: u64,
    fee_rate_cap: u64,
    fee_cap: u64,
) -> (Wallet, App, Disk, RegtestChain, Tx, ChainInput, u64) {
    let w = trezor_support::wallet(ScriptKind::P2wpkh);
    let mut regtest = RegtestChain::new((T0 - 120) as u32);
    // Fund 0/0 = 100,000 sats, 0/1 = 80,000 sats (control sum = 180,000), plus 0/2 = 300,000 sats for independent headroom probes.
    let funding_tx = fund_wallet_utxos(&w, &[(0, 100_000), (1, 80_000), (2, 300_000)], 0x11);
    regtest.mine_block((T0 - 60) as u32, vec![funding_tx.clone()], 0);

    let mut disk = Disk::authed();
    let base_up = 1_000 + 10 * DAY;
    let mut app = App::open_at(None, None, 1_000, "boot-1").unwrap();
    let enroll_time = T0 - 20 * DAY;
    assert_eq!(
        app.enroll(
            &mut disk,
            &wallet_descriptor(&w),
            Network::Regtest,
            enroll_time
        )["result"],
        "ok"
    );

    let alice_time = T0 - 10 * DAY;
    assert_eq!(
        app.add_payee(
            &mut disk,
            "Alice",
            &alice_addr(),
            Method::Scanned,
            DAY,
            alice_time,
            alice_time - 600,
            PerChain {
                external: None,
                internal: None,
            },
        )["result"],
        "ok"
    );
    app.tick(base_up);

    let t_rule = T0 - 5 * DAY;
    for setting in [
        Setting::FeeRateCap(fee_rate_cap),
        Setting::FeeCap(fee_cap),
        Setting::PaymentCap(payment_cap),
        Setting::DayCap(200_000),
        Setting::MonthCap(500_000),
        Setting::PayeeCap("Alice".into(), Some(200_000)),
        Setting::PayeeDayCap("Alice".into(), Some(300_000)),
        Setting::PayeeMonthCap("Alice".into(), Some(500_000)),
    ] {
        let r = app.set_rule(&mut disk, setting, t_rule, t_rule - 600);
        assert_eq!(r["result"], "ok", "{r}");
    }
    disk.auth = false;
    let chain_in =
        sync_and_observe(&mut app, &mut disk, &regtest, T0, "boot-1", base_up, true).unwrap();
    (w, app, disk, regtest, funding_tx, chain_in, base_up)
}

fn drive_trezor_two_input_signing(
    w: &Wallet,
    app: &mut App,
    disk: &mut Disk,
    txid: &str,
    chain_in: &ChainInput,
    now: u64,
    interrupt_after_input0: bool,
) -> (Value, Option<Vec<u8>>) {
    let plan = app
        .trezor_plan(disk, txid, chain_in, now)
        .expect("trezor_plan");
    let (mut probe_s, _) = TrezorSession::sign(plan);
    trezor_support::feed(&mut probe_s, 17, &encode(&healthy()));
    let step = trezor_support::give(&mut probe_s, 12, &encode(&public_key(&w.enrollment)));
    let fake = trezor_support::learn(
        &mut probe_s,
        w,
        &fields(&trezor_support::one(&step).1),
        Network::Regtest,
    );
    let pieces = fake.pieces();
    assert_eq!(pieces.len(), 2, "expected 2-input signing pieces");
    let bodies: Vec<Vec<u8>> = vec![
        trezor_support::request(0, Some(0), None, &fake.result(0, &pieces[0])),
        trezor_support::request(3, None, None, &fake.result(1, &pieces[1])),
    ];

    let mut trezor = Trezor::new();
    let start = trezor.sign(app, disk, txid, chain_in, now);
    assert_eq!(start["result"], "ok", "{start}");

    let feed_msg = |t: &mut Trezor, kind: u16, body: &[u8]| -> Value {
        packets(kind, body)
            .iter()
            .map(|pkt| t.receive(pkt))
            .last()
            .unwrap()
    };

    let s1 = feed_msg(&mut trezor, 17, &encode(&healthy()));
    assert_eq!(s1["events"][0]["type"], "connected");
    let s2 = feed_msg(&mut trezor, 12, &encode(&public_key(&w.enrollment)));
    let sent_msgs: Vec<u16> = s2["send"]
        .as_array()
        .unwrap()
        .iter()
        .map(|h| {
            let b: [u8; 64] = unhex_bytes(h.as_str().unwrap()).try_into().unwrap();
            messages([&b])[0].0
        })
        .collect();
    assert_eq!(sent_msgs, vec![15], "SignTx sent");

    let s3 = feed_msg(&mut trezor, 26, &encode(&[(1, V::I(8))]));
    assert_eq!(s3["events"][0]["type"], "look");

    let s4 = feed_msg(&mut trezor, 21, &bodies[0]);
    assert_eq!(s4["result"], "ok");
    assert!(s4["events"].as_array().unwrap().is_empty());

    if interrupt_after_input0 {
        return (trezor.disconnected(), None);
    }

    let s5 = feed_msg(&mut trezor, 21, &bodies[1]);
    assert_eq!(s5["events"][0]["type"], "signed", "{s5}");
    let signed_raw = unhex_bytes(s5["events"][0]["tx"].as_str().unwrap());
    (s5, Some(signed_raw))
}

#[test]
fn j0_control_hold_release_sign_and_confirmations() {
    // Control 2-input P2WPKH payment: In1(100,000) + In2(80,000) = 180,000 ->
    // Pay Alice P = 70,000, Fee F = 2,080 (10 sat/vB * 208 vB), Change C = 107,920 on 1/0,
    // Total debit D = 72,080 > payment_cap(60,000) -> 24h WAIT hold.
    let (w, mut app, mut disk, mut regtest, ftx, ch0, base_up) = setup_wallet(60_000, 20, 10_000);
    let (psbt, unsigned) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((0, 107_920)),
        FINAL_RBF,
        0,
    );
    let DecodeResult::Ok(dec) = decode(&psbt) else {
        panic!("valid PSBT");
    };
    assert_eq!(nominal_vsize(ScriptKind::P2wpkh, &dec), 208);
    let txid = txid_display(&unsigned.txid());

    // 1. Check before Confirm reserves 0 sats.
    let preview = app.check(&psbt, &ch0, T0, None);
    assert_eq!(preview["decision"], "WAIT");
    assert_eq!(preview["fee"], 2_080);
    assert_eq!(preview["debit"], 72_080);
    assert_wallet_24h_counted(&app, &w, &ftx, &ch0, T0, 0);

    // 2. Confirm starts hold, immediately reserving 72,080 sats without revealing Relay PSBT.
    let conf = app.confirm_as(&mut disk, &psbt, &ch0, T0, "", "WAIT");
    assert_eq!(conf["result"], "held");
    assert_eq!(conf["release_at"], T0 + DAY);
    assert_eq!(disk.last_config_changed, Some(false));
    assert_wallet_24h_counted(&app, &w, &ftx, &ch0, T0, 72_080);
    assert_eq!(
        app.release(&mut disk, &txid, &ch0, T0 + 3_600)["result"],
        "too_early"
    );

    // 3. Advance all 3 clocks (wall, chain MTP via 11 blocks, monotonic uptime) past 24h and release.
    for i in 0..11 {
        regtest.mine_block((T0 + DAY + 60 + i * 60) as u32, vec![], 0);
    }
    let t_rel = T0 + DAY + 700;
    let ch_rel = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        t_rel,
        "boot-1",
        base_up + DAY + 700,
        true,
    )
    .unwrap();
    let rev = app.review(&txid, &ch_rel, t_rel);
    assert_eq!(rev["decision"], "MATCH");
    assert_eq!(rev["releasable"], true);

    let rel = app.release(&mut disk, &txid, &ch_rel, t_rel);
    assert_eq!(rel["result"], "show");
    let relay_bytes = unhex_bytes(rel["relay_psbt"].as_str().unwrap());

    // Round-trip stripped Relay PSBT through multipart BC-UR QR frames.
    let mut enc = UrEncoder::psbt(&relay_bytes, 60).unwrap();
    let mut scanner = Scanner::new();
    let qr_psbt = loop {
        match scanner.receive(&enc.next_part()).unwrap() {
            Progress::Incomplete { .. } => continue,
            Progress::Complete(Payload::Psbt(b)) => break b,
            other => panic!("unexpected QR payload: {other:?}"),
        }
    };
    assert_eq!(qr_psbt, relay_bytes);
    assert_eq!(
        app.cancel(&mut disk, &txid, t_rel)["result"],
        "already_exposed"
    );

    // 4. Complete 2-input USB Trezor signing and §5.4 verification (saving 2 keys and 2 nonces).
    let (_, signed_opt) =
        drive_trezor_two_input_signing(&w, &mut app, &mut disk, &txid, &ch_rel, t_rel, false);
    let signed_raw = signed_opt.expect("signed 2-input tx");
    let cs = app.check_signed(&mut disk, &txid, &signed_raw, Some(&ch_rel), t_rel);
    assert_eq!(cs["decision"], "MATCH");
    assert_eq!(cs["saved"], true);
    assert_eq!(ledger_public_keys(&disk.ledger).unwrap().len(), 2);
    assert_eq!(ledger_signed_nonces(&disk.ledger).unwrap().len(), 2);

    // 5. Broadcast & verify 0-conf mempool (`Seen::Pending`, `signable=true`), 1-conf, 5-conf, and 6-conf (`Mined`).
    let signed_tx = aegis_check::tx::parse_tx(&signed_raw, true).unwrap();
    let sync_plan = SyncPlan::parse(&app.sync_plan().unwrap().to_json()).unwrap();
    let mut link = MemLink::new(&regtest);
    let bcast = sync::broadcast(&mut link, &sync_plan, &regtest_settings(), &signed_raw);
    assert_eq!(bcast["result"], "ok");
    regtest.mempool.push(signed_tx.clone());

    let ch_mem = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        t_rel + 10,
        "boot-1",
        base_up + DAY + 710,
        true,
    )
    .unwrap();
    let v_mem = app.view_synced(t_rel + 10, ch_mem.chain.mtp, &Recent::of(&ch_mem));
    assert_eq!(v_mem["approvals"][0]["status"], "released");
    assert_eq!(v_mem["approvals"][0]["signable"], true);
    assert_eq!(
        v_mem["approvals"][0]["seen"],
        "Your server says it has this payment. No block holds it yet."
    );

    // 1 confirmation -> `signable = false`, re-showing returns `HOLD`.
    regtest.mine_block((t_rel + 60) as u32, vec![signed_tx], 0);
    let ch_1c = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        t_rel + 70,
        "boot-1",
        base_up + DAY + 770,
        true,
    )
    .unwrap();
    let v_1c = app.view_synced(t_rel + 70, ch_1c.chain.mtp, &Recent::of(&ch_1c));
    assert_eq!(v_1c["approvals"][0]["signable"], false);
    assert!(v_1c["approvals"][0]["seen"]
        .as_str()
        .unwrap()
        .contains("1 of 6 confirmations"));
    assert_eq!(
        app.redisplay(&mut disk, &txid, &ch_1c, t_rel + 70)["decision"],
        "HOLD"
    );

    // 5 confirmations -> still `released` (`< 6` blocks).
    for i in 0..4 {
        regtest.mine_block((t_rel + 100 + i * 20) as u32, vec![], 0);
    }
    let ch_5c = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        t_rel + 200,
        "boot-1",
        base_up + DAY + 900,
        true,
    )
    .unwrap();
    let v_5c = app.view_synced(t_rel + 200, ch_5c.chain.mtp, &Recent::of(&ch_5c));
    assert_eq!(v_5c["approvals"][0]["status"], "released");
    assert!(v_5c["approvals"][0]["seen"]
        .as_str()
        .unwrap()
        .contains("5 of 6 confirmations"));

    // 6 confirmations -> transitions to `mined`.
    regtest.mine_block((t_rel + 220) as u32, vec![], 0);
    let ch_6c = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        t_rel + 240,
        "boot-1",
        base_up + DAY + 940,
        true,
    )
    .unwrap();
    let v_6c = app.view_synced(t_rel + 240, ch_6c.chain.mtp, &Recent::of(&ch_6c));
    assert_eq!(v_6c["approvals"][0]["status"], "mined");
}

#[test]
fn j1_cancel_during_hold_restores_limits_and_change_offline() {
    let (w, mut app, mut disk, _regtest, ftx, ch0, _base_up) = setup_wallet(60_000, 20, 10_000);
    let (psbt, unsigned) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((0, 107_920)),
        FINAL_RBF,
        0,
    );
    let txid = txid_display(&unsigned.txid());
    assert_eq!(
        app.confirm_as(&mut disk, &psbt, &ch0, T0, "", "WAIT")["result"],
        "held"
    );
    assert_wallet_24h_counted(&app, &w, &ftx, &ch0, T0, 72_080);

    // Failed storage write must NOT cancel or drop reservations (Promise 7).
    disk.fail = true;
    assert_eq!(app.cancel(&mut disk, &txid, 0)["result"], "error");
    disk.fail = false;
    assert_wallet_24h_counted(&app, &w, &ftx, &ch0, T0, 72_080);

    // Offline pre-release cancel with `now = 0` (mirroring `Native.appCancel` unset-clock fallback)
    // requires no biometric unlock (`disk.auth == false`) and restores full limits immediately.
    assert_eq!(app.cancel(&mut disk, &txid, 0)["result"], "ok");
    assert_eq!(disk.last_config_changed, Some(false));
    assert_wallet_24h_counted(&app, &w, &ftx, &ch0, T0 + 10, 0);
    assert!(
        app.view_synced(T0 + 10, ch0.chain.mtp, &Recent::default())["approvals"]
            .as_array()
            .unwrap()
            .is_empty()
    );
}

#[test]
fn j2_restart_during_hold_distinguishes_elapsed_uptime_from_displayed_release_time() {
    let (w, mut app, mut disk, mut regtest, ftx, ch0, base_up) = setup_wallet(60_000, 20, 10_000);
    let (psbt, unsigned) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((0, 107_920)),
        FINAL_RBF,
        0,
    );
    let txid = txid_display(&unsigned.txid());
    assert_eq!(
        app.confirm_as(&mut disk, &psbt, &ch0, T0, "", "WAIT")["result"],
        "held"
    );

    // 1. Same-boot process death & restart after 10,000s recovers 100% of elapsed uptime;
    //    earliest displayed `release_at` remains `T0 + 86,400`.
    let mut app_same = App::open_at(
        Some(&disk.config),
        Some(&disk.ledger),
        base_up + 10_000,
        "boot-1",
    )
    .unwrap();
    assert_eq!(app_same.save_timer(&mut disk)["result"], "ok");
    let v_same = app_same.view_synced(T0 + 10_000, ch0.chain.mtp, &Recent::default());
    assert_eq!(v_same["approvals"][0]["waited"], 10_000);
    assert_eq!(v_same["approvals"][0]["release_at"], T0 + DAY);

    // 2. Phone OS reboot (`boot-2`): 9,800s of unsaved/power-off wall time passes (`wall = T0 + 20,000`,
    //    post-boot `uptime = 200` -> `waited = 10,200`, `left = 76,200`).
    //    - Pre-reboot `chain.json` is immediately clamped stale (`HOLD` before post-boot sync).
    //    - Earliest displayed `release_at` shifts forward by exact `9,800`s to `T0 + 96,200`.
    let app_boot2 = App::open_at(Some(&disk.config), Some(&disk.ledger), 200, "boot-2").unwrap();
    let pre_sync_chain = app_boot2.chain(&disk.chain_json, T0 + 20_000).unwrap();
    assert_eq!(
        app_boot2.review(&txid, &pre_sync_chain, T0 + 20_000)["decision"],
        "HOLD"
    );
    let v_boot2 = app_boot2.view_synced(T0 + 20_000, ch0.chain.mtp, &Recent::default());
    assert_eq!(v_boot2["approvals"][0]["waited"], 10_200);
    assert_eq!(v_boot2["approvals"][0]["left"], 76_200);
    assert_eq!(v_boot2["approvals"][0]["release_at"], T0 + 96_200);

    // 3. Even at original `T0 + 86,400` with fresh sync & MTP >= `T0 + 86,400` (and under +48h fast phone clock),
    //    release stays blocked until full `86,400`s of monotonic uptime elapses (`T0 + 96,200`).
    let mut app_boot2 = app_boot2;
    for i in 0..11 {
        regtest.mine_block((T0 + DAY + 60 + i * 60) as u32, vec![], 0);
    }
    // At wall = T0 + 96,199 (`uptime = 76,399` -> `waited = 86,399`, 1s short): still `too_early`!
    let ch_short = sync_and_observe(
        &mut app_boot2,
        &mut disk,
        &regtest,
        T0 + 96_199,
        "boot-2",
        76_399,
        true,
    )
    .unwrap();
    assert_eq!(
        app_boot2.release(&mut disk, &txid, &ch_short, T0 + 96_199)["result"],
        "too_early"
    );
    // Rolling phone wall clock backward below `T0 + DAY` after `waited == 86,400` also blocks release:
    app_boot2.tick(76_400);
    assert_eq!(
        app_boot2.release(&mut disk, &txid, &ch_short, T0 + 40_000)["result"],
        "too_early"
    );
    // At exact `T0 + 96,200` (`waited == 86,400`): releases cleanly!
    let ch_due = sync_and_observe(
        &mut app_boot2,
        &mut disk,
        &regtest,
        T0 + 96_200,
        "boot-2",
        76_400,
        true,
    )
    .unwrap();
    assert_eq!(
        app_boot2.release(&mut disk, &txid, &ch_due, T0 + 96_200)["result"],
        "show"
    );
}

#[test]
fn j3_interrupted_two_input_signing_sets_exposure_and_allows_idempotent_retry() {
    let (w, mut app, mut disk, _regtest, ftx, ch0, base_up) = setup_wallet(100_000, 20, 10_000);
    let (psbt, unsigned) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((0, 107_920)),
        FINAL_RBF,
        0,
    );
    let txid = txid_display(&unsigned.txid());
    assert_eq!(
        app.confirm_as(&mut disk, &psbt, &ch0, T0, "", "MATCH")["result"],
        "show"
    );

    // 1. Begin 2-input USB signing and disconnect right after input 0's partial signature!
    let (ended, none_raw) =
        drive_trezor_two_input_signing(&w, &mut app, &mut disk, &txid, &ch0, T0 + 5, true);
    assert!(none_raw.is_none());
    assert_eq!(ended["events"][0]["type"], "ended");
    assert_eq!(ended["events"][0]["signature_may_exist"], true);

    // 2. Restart process from disk: `72,080` stays counted, post-release cancel is blocked,
    //    and retrying the IDENTICAL 2-input transaction succeeds without double-counting limits
    //    or self-conflicting on reserved change `1/0`.
    let mut app_restarted = App::open_at(
        Some(&disk.config),
        Some(&disk.ledger),
        base_up + 20,
        "boot-1",
    )
    .unwrap();
    assert_eq!(
        app_restarted.cancel(&mut disk, &txid, T0 + 20)["result"],
        "already_exposed"
    );
    assert_wallet_24h_counted(&app_restarted, &w, &ftx, &ch0, T0 + 20, 72_080);
    assert_eq!(
        app_restarted.redisplay(&mut disk, &txid, &ch0, T0 + 20)["result"],
        "show"
    );

    let (_, signed_opt) = drive_trezor_two_input_signing(
        &w,
        &mut app_restarted,
        &mut disk,
        &txid,
        &ch0,
        T0 + 25,
        false,
    );
    let signed_raw = signed_opt.expect("completed retry signing");
    assert_eq!(
        app_restarted.check_signed(&mut disk, &txid, &signed_raw, Some(&ch0), T0 + 25)["decision"],
        "MATCH"
    );
    // Re-scanning the identical signed tx is accepted as a rescan, not a nonce-reuse attack.
    assert_eq!(
        app_restarted.check_signed(&mut disk, &txid, &signed_raw, Some(&ch0), T0 + 26)["decision"],
        "MATCH"
    );
    assert_wallet_24h_counted(&app_restarted, &w, &ftx, &ch0, T0 + 26, 72_080);
}

#[test]
fn j4_lost_receipt_resync_and_identical_retry_vs_rbf_replacement() {
    let (w, mut app, mut disk, _, _, _ch_init, base_up) = setup_wallet(100_000, 20, 10_000);
    // Start with two 45,000-sat coins (`0/0` and `0/1`) so `app.build(70_000)` deterministically
    // constructs a 2-input `built: true` PSBT (`SendScreen` broadcast path).
    let mut regtest = RegtestChain::new((T0 - 120) as u32);
    let ftx_two = fund_wallet_utxos(&w, &[(0, 45_000), (1, 45_000)], 0x22);
    regtest.mine_block((T0 - 60) as u32, vec![ftx_two.clone()], 0);
    disk.header_store = None;
    let ch_build =
        sync_and_observe(&mut app, &mut disk, &regtest, T0, "boot-1", base_up, false).unwrap();

    let built = app.build(
        &json!({
            "payee": "Alice",
            "script": ALICE_SCRIPT_HEX,
            "sats": 70_000,
            "fee_rate": "10",
            "use_committed": false,
            "again": false
        })
        .to_string(),
        &ch_build,
        T0,
    );
    assert_eq!(built["result"], "ok", "{built}");
    let psbt_a = unhex_bytes(built["psbt"].as_str().unwrap());
    let instr_a = built["intended"].to_string();

    // Mine a separate 300,000-sat probe coin at vout 2 (`0/2`) so `assert_wallet_24h_counted`
    // probes headroom on an unspent coin disjoint from `psbt_a` (`0/0` and `0/1`).
    let ftx = fund_wallet_utxos(&w, &[(3, 10_000), (4, 10_000), (2, 300_000)], 0x33);
    regtest.mine_block((T0 - 30) as u32, vec![ftx.clone()], 0);
    let ch0 = sync_and_observe(&mut app, &mut disk, &regtest, T0, "boot-1", base_up, true).unwrap();

    let checked_a = app.check(&psbt_a, &ch0, T0, None);
    assert_eq!(checked_a["decision"], "MATCH", "{checked_a}");
    let txid_a = checked_a["txid"].as_str().unwrap().to_string();
    let debit_a = checked_a["debit"].as_u64().unwrap();
    assert_eq!(
        app.confirm_as(&mut disk, &psbt_a, &ch0, T0, &instr_a, "MATCH")["result"],
        "show"
    );

    let (_, signed_opt) =
        drive_trezor_two_input_signing(&w, &mut app, &mut disk, &txid_a, &ch0, T0 + 5, false);
    let signed_a = signed_opt.unwrap();
    assert_eq!(
        app.check_signed(&mut disk, &txid_a, &signed_a, Some(&ch0), T0 + 5)["decision"],
        "MATCH"
    );

    // 1. Lose the submission receipt mid-broadcast (`drop_after_writes = Some(2)`: write 1 is
    //    `server.version`, write 2 is `blockchain.transaction.broadcast` whose response is lost).
    let sync_plan = SyncPlan::parse(&app.sync_plan().unwrap().to_json()).unwrap();
    let mut dropped_link = MemLink::new(&regtest);
    dropped_link.drop_after_writes = Some(2);
    let lost = sync::broadcast(
        &mut dropped_link,
        &sync_plan,
        &regtest_settings(),
        &signed_a,
    );
    assert_eq!(lost["result"], "error");
    assert_eq!(lost["code"], "unknown");

    // 2. Resync when `TxA` is NOT observed: `"not observed" != "not paid"`, `debit_a` stays counted!
    let ch_unseen = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        T0 + 20,
        "boot-1",
        base_up + 20,
        true,
    )
    .unwrap();
    assert_wallet_24h_counted(&app, &w, &ftx, &ch_unseen, T0 + 20, debit_a);
    assert_eq!(
        app.build(
            &json!({
                "payee": "Alice",
                "script": ALICE_SCRIPT_HEX,
                "sats": 70_000,
                "fee_rate": "10",
                "use_committed": false,
                "again": false
            })
            .to_string(),
            &ch_unseen,
            T0 + 20,
        )["result"],
        "already"
    );

    // 3. Resync when `TxA` IS in 0-conf mempool: `Seen::Pending` shown, identical retry still allowed,
    //    AND `0`-conf mempool output does NOT pollute `ChainState.used` (so an external-wallet RBF
    //    fee replacement spending the same inputs and reusing `internal/0` is NOT falsely `REJECT`ed!).
    let parsed_tx_a = aegis_check::tx::parse_tx(&signed_a, true).unwrap();
    regtest.mempool.push(parsed_tx_a.clone());
    let ch_mem = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        T0 + 30,
        "boot-1",
        base_up + 30,
        true,
    )
    .unwrap();
    assert_eq!(
        app.check_signed(&mut disk, &txid_a, &signed_a, Some(&ch_mem), T0 + 30)["decision"],
        "MATCH"
    );

    let DecodeResult::Ok(dec_a) = decode(&psbt_a) else {
        panic!("decode psbt_a");
    };
    let mut rbf_inputs = Vec::new();
    let mut in_sum = 0u64;
    for inp in &dec_a.inputs {
        let vout = inp.prevout.vout;
        in_sum += ftx_two.outputs[vout as usize].value;
        rbf_inputs.push((0usize, vout, 0u32, vout));
    }
    let fee_rbf = 3_120u64; // bumped fee <= cap
    let (psbt_rbf, _) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx_two),
        &rbf_inputs,
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((0, in_sum - 70_000 - fee_rbf)), // reuses `internal/0` while `TxA` is 0-conf!
        FINAL_RBF,
        0,
    );
    let chk_rbf = app.check(&psbt_rbf, &ch_mem, T0 + 30, None);
    assert_eq!(chk_rbf["decision"], "MATCH", "{chk_rbf}");
    assert_eq!(chk_rbf["conflicts"].as_array().unwrap().len(), 1);
    assert_eq!(
        app.confirm_as(&mut disk, &psbt_rbf, &ch_mem, T0 + 30, "", "MATCH")["result"],
        "show"
    );
    // Both `TxA` (`debit_a`) and `TxA_rbf` (`73,120`) count simultaneously until 6 confirmations!
    assert_wallet_24h_counted(&app, &w, &ftx, &ch_mem, T0 + 30, debit_a + 73_120);
}

#[test]
fn j5_competing_spend_at_1_5_6_confs_sub6_reorg_and_same_height_higher_work_switch() {
    let (w, mut app, mut disk, mut regtest, ftx, ch0, base_up) = setup_wallet(100_000, 20, 10_000);
    let (psbt_a, unsigned_a) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((0, 107_920)),
        FINAL_RBF,
        0,
    );
    let txid_a = txid_display(&unsigned_a.txid());
    assert_eq!(
        app.confirm_as(&mut disk, &psbt_a, &ch0, T0, "", "MATCH")["result"],
        "show"
    );
    let fork_height = regtest.tip_height();

    // External competing spend `TxB` spending `0/0` (`100,000` sats) outside the phone.
    let tx_b_unsigned = Tx {
        version: 2,
        inputs: vec![TxIn {
            prevout: OutPoint {
                txid: ftx.txid(),
                vout: 0,
            },
            script_sig: vec![],
            sequence: FINAL_RBF,
            witness: vec![],
        }],
        outputs: vec![TxOut {
            value: 98_500,
            script: unhex_bytes(EXTERNAL_SCRIPT_HEX),
        }],
        locktime: 0,
    };
    let signed_b = sign_tx_with_wallet(&w, &tx_b_unsigned, &[(0, 0)], &[ftx.outputs[0].clone()]);

    // 1. At 1 confirmation of `TxB`: `TxA` is `HOLD` (`signable = false`), BOTH `72,080 + 100,000 = 172,080` count on clean continuous state,
    //    whereas a freshly restored wallet (no prior `ledger.json`) counts only `100,000`!
    regtest.mine_block((T0 + 60) as u32, vec![signed_b], 1);
    let ch_1 = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        T0 + 70,
        "boot-1",
        base_up + 70,
        true,
    )
    .unwrap();
    assert_eq!(
        app.view_synced(T0 + 70, ch_1.chain.mtp, &Recent::of(&ch_1))["approvals"][0]["signable"],
        false
    );
    assert_eq!(
        app.redisplay(&mut disk, &txid_a, &ch_1, T0 + 70)["decision"],
        "HOLD"
    );
    assert_wallet_24h_counted(&app, &w, &ftx, &ch_1, T0 + 70, 172_080);

    // Compare restored wallet on identical 1-conf chain:
    let mut disk_restored = Disk::authed();
    let mut app_restored = App::open_at(None, None, 1_000, "boot-r").unwrap();
    assert_eq!(
        app_restored.enroll(
            &mut disk_restored,
            &wallet_descriptor(&w),
            Network::Regtest,
            T0 - 20 * DAY
        )["result"],
        "ok"
    );
    assert_eq!(
        app_restored.add_payee(
            &mut disk_restored,
            "Alice",
            &alice_addr(),
            Method::Scanned,
            DAY,
            T0 - 10 * DAY,
            T0 - 10 * DAY - 600,
            PerChain {
                external: None,
                internal: None,
            },
        )["result"],
        "ok"
    );
    app_restored.tick(base_up);
    for setting in [
        Setting::FeeRateCap(20),
        Setting::FeeCap(10_000),
        Setting::PaymentCap(200_000),
        Setting::DayCap(200_000),
        Setting::MonthCap(500_000),
        Setting::PayeeCap("Alice".into(), Some(200_000)),
        Setting::PayeeDayCap("Alice".into(), Some(300_000)),
        Setting::PayeeMonthCap("Alice".into(), Some(500_000)),
    ] {
        assert_eq!(
            app_restored.set_rule(
                &mut disk_restored,
                setting,
                T0 - 5 * DAY,
                T0 - 5 * DAY - 600
            )["result"],
            "ok"
        );
    }
    disk_restored.auth = false;
    let ch_restored_1 = sync_and_observe(
        &mut app_restored,
        &mut disk_restored,
        &regtest,
        T0 + 70,
        "boot-r",
        base_up + 70,
        false,
    )
    .unwrap();
    assert_wallet_24h_counted(&app_restored, &w, &ftx, &ch_restored_1, T0 + 70, 100_000);

    // 2. Test SAME-HEIGHT tip change (`rt_same_h` at equal height with fixed Regtest `bits = 0x207f_ffff`):
    //    - Against the saved header store (`use_saved_store = true`), `HeaderChain::take` detects the
    //      same-height tip hash change and rejects the equal-work fork (`code == "shorter"` / `NotMoreWork`).
    //    - Starting over from checkpoint (`use_saved_store = false`) adopts the same-height fork,
    //      dropping unapproved `TxB` (`100,000 -> 0`) and healing `TxA` back to `signable = true` (`72,080` counted).
    let mut app_same_h = App::open_at(
        Some(&disk.config),
        Some(&disk.ledger),
        base_up + 75,
        "boot-1",
    )
    .unwrap();
    let mut disk_same_h = disk.clone();
    let mut rt_same_h = regtest.clone();
    rt_same_h.truncate_to(fork_height);
    rt_same_h.mine_block((T0 + 65) as u32, vec![], 2);
    assert_eq!(rt_same_h.tip_height(), regtest.tip_height());
    let equal_work_err = sync_and_observe(
        &mut app_same_h,
        &mut disk_same_h,
        &rt_same_h,
        T0 + 75,
        "boot-1",
        base_up + 75,
        true,
    )
    .expect_err("equal-work same-height fork must be rejected without checkpoint reset");
    assert_eq!(equal_work_err["code"], "server");
    assert!(equal_work_err["error"]
        .as_str()
        .unwrap()
        .contains("have less proof of work"));

    let ch_same_h = sync_and_observe(
        &mut app_same_h,
        &mut disk_same_h,
        &rt_same_h,
        T0 + 76,
        "boot-1",
        base_up + 76,
        false,
    )
    .unwrap();
    assert_eq!(
        app_same_h.view_synced(T0 + 76, ch_same_h.chain.mtp, &Recent::of(&ch_same_h))["approvals"]
            [0]["signable"],
        true
    );
    assert_wallet_24h_counted(&app_same_h, &w, &ftx, &ch_same_h, T0 + 76, 72_080);

    // 3. Advance Branch 1 to 5 confirmations of `TxB`: BOTH `72,080 + 100,000 = 172,080` still count,
    //    and a 6-block heavier reorg from 5 confirmations heals `TxA` cleanly!
    for i in 0..4 {
        regtest.mine_block((T0 + 100 + i * 20) as u32, vec![], 1);
    }
    let ch_5 = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        T0 + 200,
        "boot-1",
        base_up + 200,
        true,
    )
    .unwrap();
    assert_wallet_24h_counted(&app, &w, &ftx, &ch_5, T0 + 200, 172_080);

    let mut app_reorg5 = App::open_at(
        Some(&disk.config),
        Some(&disk.ledger),
        base_up + 210,
        "boot-1",
    )
    .unwrap();
    let mut disk_reorg5 = disk.clone();
    let mut rt_reorg5 = regtest.clone();
    rt_reorg5.truncate_to(fork_height);
    for i in 0..6 {
        rt_reorg5.mine_block((T0 + 110 + i * 15) as u32, vec![], 3);
    }
    let ch_reorg5 = sync_and_observe(
        &mut app_reorg5,
        &mut disk_reorg5,
        &rt_reorg5,
        T0 + 220,
        "boot-1",
        base_up + 220,
        true,
    )
    .unwrap();
    assert_eq!(
        app_reorg5.view_synced(T0 + 220, ch_reorg5.chain.mtp, &Recent::of(&ch_reorg5))["approvals"]
            [0]["signable"],
        true
    );
    assert_wallet_24h_counted(&app_reorg5, &w, &ftx, &ch_reorg5, T0 + 220, 72_080);

    // 4. Advance Branch 1 to 6 confirmations of `TxB`: `TxA` transitions `Released -> Voided`
    //    and stops counting early (`172,080 -> 100,000`), converging with `restored_wallet`!
    regtest.mine_block((T0 + 230) as u32, vec![], 1);
    let ch_6 = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        T0 + 250,
        "boot-1",
        base_up + 250,
        true,
    )
    .unwrap();
    assert_eq!(
        app.view_synced(T0 + 250, ch_6.chain.mtp, &Recent::of(&ch_6))["approvals"][0]["status"],
        "voided"
    );
    assert_wallet_24h_counted(&app, &w, &ftx, &ch_6, T0 + 250, 100_000);
}

#[test]
fn j6_cancelled_payment_observed_in_block_recounts_even_after_1block_reorg_until_6conf_replacement()
{
    let (w, mut app, mut disk, mut regtest, ftx, ch0, base_up) = setup_wallet(60_000, 20, 10_000);
    let (psbt_c, unsigned_c) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((0, 107_920)),
        FINAL_RBF,
        0,
    );
    let txid_c = txid_display(&unsigned_c.txid());
    assert_eq!(
        app.confirm_as(&mut disk, &psbt_c, &ch0, T0, "", "WAIT")["result"],
        "held"
    );
    assert_eq!(app.cancel(&mut disk, &txid_c, T0 + 10)["result"], "ok");
    assert_wallet_24h_counted(&app, &w, &ftx, &ch0, T0 + 10, 0);

    let fork_h = regtest.tip_height();
    let signed_c = sign_tx_with_wallet(
        &w,
        &unsigned_c,
        &[(0, 0), (0, 1)],
        &[ftx.outputs[0].clone(), ftx.outputs[1].clone()],
    );

    // 1. Cancelled tx appears in 1 block (signed outside phone) -> `Cancelled -> OnChain`, `72,080` counts again!
    regtest.mine_block((T0 + 60) as u32, vec![signed_c], 1);
    let ch_in = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        T0 + 70,
        "boot-1",
        base_up + 70,
        true,
    )
    .unwrap();
    assert_wallet_24h_counted(&app, &w, &ftx, &ch_in, T0 + 70, 72_080);
    let chk_again = app.check(&psbt_c, &ch_in, T0 + 70, None);
    assert_eq!(chk_again["decision"], "HOLD");
    assert!(chk_again["findings"][0]
        .as_str()
        .unwrap()
        .contains("signed another way"));

    // 2. 2-block heavier reorg removes that block (`spends = []`): per `phone-verifier.md` §5.2,
    //    `72,080` STAYS counted until a conflicting spend of one of its inputs reaches 6 confirmations!
    regtest.truncate_to(fork_h);
    regtest.mine_block((T0 + 80) as u32, vec![], 2);
    regtest.mine_block((T0 + 90) as u32, vec![], 2);
    let ch_out = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        T0 + 100,
        "boot-1",
        base_up + 100,
        true,
    )
    .unwrap();
    assert_wallet_24h_counted(&app, &w, &ftx, &ch_out, T0 + 100, 72_080);

    // 3. Conflicting external spend of `0/0` (`100,000` sats) reaches 6 confirmations -> clears `TxC` (`72,080` dropped, only `100,000` counted).
    let tx_replace = Tx {
        version: 2,
        inputs: vec![TxIn {
            prevout: OutPoint {
                txid: ftx.txid(),
                vout: 0,
            },
            script_sig: vec![],
            sequence: FINAL_RBF,
            witness: vec![],
        }],
        outputs: vec![TxOut {
            value: 98_500,
            script: unhex_bytes(EXTERNAL_SCRIPT_HEX),
        }],
        locktime: 0,
    };
    let signed_rep = sign_tx_with_wallet(&w, &tx_replace, &[(0, 0)], &[ftx.outputs[0].clone()]);
    regtest.mine_block((T0 + 120) as u32, vec![signed_rep], 2);
    for i in 0..5 {
        regtest.mine_block((T0 + 130 + i * 10) as u32, vec![], 2);
    }
    let ch_cleared = sync_and_observe(
        &mut app,
        &mut disk,
        &regtest,
        T0 + 200,
        "boot-1",
        base_up + 200,
        true,
    )
    .unwrap();
    assert_wallet_24h_counted(&app, &w, &ftx, &ch_cleared, T0 + 200, 100_000);
}

#[test]
fn j7_fee_cap_exact_boundaries_with_change_without_change_and_replacements() {
    // `fee_rate_cap = 20` sat/vB, `fee_cap = 10,000` sats:
    // - With change (`208` vB): `fee_limit = min(20 * 208, 10,000) = 4,160` sats (`4,161` -> REJECT).
    // - Without change (`177` vB): `fee_limit = min(20 * 177, 10,000) = 3,540` sats (`3,541` -> REJECT).
    let (w, mut app, mut disk, _regtest, ftx, ch0, _base_up) = setup_wallet(200_000, 20, 10_000);

    // 1. With change (`208` vB): `4,160` MATCH vs `4,161` REJECT.
    let (psbt_4160, _) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 150_000)],
        Some((0, 180_000 - 150_000 - 4_160)),
        FINAL_RBF,
        0,
    );
    let (psbt_4161, _) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 150_000)],
        Some((0, 180_000 - 150_000 - 4_161)),
        FINAL_RBF,
        0,
    );
    assert_eq!(app.check(&psbt_4160, &ch0, T0, None)["decision"], "MATCH");
    let rej_4161 = app.check(&psbt_4161, &ch0, T0, None);
    assert_eq!(rej_4161["decision"], "REJECT");
    assert_eq!(rej_4161["tampering"], false);
    assert_eq!(
        rej_4161["findings"],
        json!(["The fee of 4161 sats is above your cap of 4160 sats."])
    );

    // 2. Without change (`177` vB): `3,540` MATCH vs `3,541` REJECT (even though `3,541 < 4,160`).
    let (psbt_nc_3540, tx_nc_3540) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 180_000 - 3_540)],
        None,
        FINAL_RBF,
        0,
    );
    let (psbt_nc_3541, _) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 180_000 - 3_541)],
        None,
        FINAL_RBF,
        0,
    );
    let DecodeResult::Ok(dec_nc) = decode(&psbt_nc_3540) else {
        panic!("valid changeless PSBT");
    };
    assert_eq!(nominal_vsize(ScriptKind::P2wpkh, &dec_nc), 177);
    assert_eq!(
        app.check(&psbt_nc_3540, &ch0, T0, None)["decision"],
        "MATCH"
    );
    let rej_3541 = app.check(&psbt_nc_3541, &ch0, T0, None);
    assert_eq!(rej_3541["decision"], "REJECT");
    assert_eq!(
        rej_3541["findings"],
        json!(["The fee of 3541 sats is above your cap of 3540 sats."])
    );

    // Post-sign `check_signed` also enforces exact `Approved.fee_cap` (`3,540` MATCH vs `3,539` REJECT).
    let signed_nc = sign_tx_with_wallet(
        &w,
        &tx_nc_3540,
        &[(0, 0), (0, 1)],
        &[ftx.outputs[0].clone(), ftx.outputs[1].clone()],
    );
    let appr_exact = Approved::from_parts(
        tx_nc_3540.clone(),
        vec![ftx.outputs[0].clone(), ftx.outputs[1].clone()],
        3_540,
    )
    .unwrap();
    assert_eq!(
        check_signed(&appr_exact, &signed_nc.serialize()).decision,
        Decision::Matched
    );
    let appr_one_below = Approved::from_parts(
        tx_nc_3540,
        vec![ftx.outputs[0].clone(), ftx.outputs[1].clone()],
        3_539,
    )
    .unwrap();
    assert_eq!(
        check_signed(&appr_one_below, &signed_nc.serialize()).findings,
        vec![SignedFinding::FeeOverCap {
            fee: 3_540,
            cap: 3_539
        }]
    );

    // 3. Fee replacement checks standalone replacement fee (`4,160 <= 4,160` passes even when
    //    `F_orig(2,080) + F_rbf(4,160) = 6,240 > 4,160`, while `4,161` rejects even when delta `+2,081 <= 4,160`).
    let (psbt_orig, _) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((0, 180_000 - 70_000 - 2_080)),
        FINAL_RBF,
        0,
    );
    assert_eq!(
        app.confirm_as(&mut disk, &psbt_orig, &ch0, T0, "", "MATCH")["result"],
        "show"
    );
    let (psbt_rbf_at_cap, _) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((1, 180_000 - 70_000 - 4_160)),
        FINAL_RBF,
        0,
    );
    let (psbt_rbf_over_cap, _) = build_custom_psbt(
        &w,
        std::slice::from_ref(&ftx),
        &[(0, 0, 0, 0), (0, 1, 0, 1)],
        &[(ALICE_SCRIPT_HEX, 70_000)],
        Some((1, 180_000 - 70_000 - 4_161)),
        FINAL_RBF,
        0,
    );
    assert_eq!(
        app.check(&psbt_rbf_at_cap, &ch0, T0 + 5, None)["decision"],
        "MATCH"
    );
    assert_eq!(
        app.check(&psbt_rbf_over_cap, &ch0, T0 + 5, None)["decision"],
        "REJECT"
    );
}
