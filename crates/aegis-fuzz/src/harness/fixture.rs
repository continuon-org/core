//! Fixed enrolled test contexts (`Context` + `Enrollment` + verified funding transactions)
//! cached once per process so the PSBT fuzzer executes pure byte decoding and rule checks.

use aegis_check::bip32::{Enrollment, Xpub};
use aegis_check::relay::{write_psbt_v0, Field};
use aegis_check::rules::{
    Chain, ChainState, Context, DerivedKey, OutPoint, Payee, PerChain, Rules, ScriptKind, TxOut,
};
use aegis_check::tx::{write_compact, write_txout, write_var_bytes, Tx, TxIn};
use std::sync::OnceLock;

const HARDENED: u32 = 0x8000_0000;
pub const NOW: u64 = 1_800_000_000;
pub const FINGERPRINT: [u8; 4] = [0x73, 0xc5, 0xda, 0x0a];

/// BIP 84 official test vector account 0 extended public key (`m/84'/0'/0'`).
pub const BIP84_ZPUB: &str = "zpub6rFR7y4Q2AijBEqTUquhVz398htDFrtymD9xYYfG1m4wAcvPhXNfE3EfH1r1ADqtfSdVCToUG868RvUUkgDKf31mGDtKsAYz2oz2AGutZYs";

/// BIP 86 official test vector account 0 extended public key (`m/86'/0'/0'`).
pub const BIP86_XPUB: &str = "xpub6BgBgsespWvERF3LHQu6CnqdvfEvtMcQjYrcRzx53QJjSxarj2afYWcLteoGVky7D3UKDP9QyrLprQ3VCECoY49yfdDEHGCtMMj92pReUsQ";

/// BIP 173 example P2WPKH output script (`bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4`).
pub const ALICE_SCRIPT: [u8; 22] = [
    0x00, 0x14, 0x75, 0x1e, 0x76, 0xe8, 0x19, 0x91, 0x96, 0xd4, 0x54, 0x94, 0x1c, 0x45, 0xd1, 0xb3,
    0xa3, 0x23, 0xf1, 0x43, 0x3b, 0xd6,
];

/// Secondary enrolled P2PKH output script in cooling-off (`Decision::Wait` fixture).
pub const BOB_SCRIPT: [u8; 25] = [
    0x76, 0xa9, 0x14, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd,
    0xee, 0xff, 0x01, 0x02, 0x03, 0x04, 0x05, 0x88, 0xac,
];

pub struct EnrolledFixture {
    pub enrollment: Enrollment,
    pub ctx: Context,
    pub chain_txs: Vec<Tx>,
    pub funding_tx: Tx,
    pub unsigned_tx: Tx,
    pub matched_psbt_v0: Vec<u8>,
    pub matched_with_own_xpub: Vec<u8>,
    pub matched_psbt_v2: Vec<u8>,
    pub foreign_xpub_psbt: Vec<u8>,
    pub wait_psbt_v0: Vec<u8>,
}

pub fn fixtures() -> &'static [EnrolledFixture] {
    static FIXTURES: OnceLock<Vec<EnrolledFixture>> = OnceLock::new();
    FIXTURES.get_or_init(|| {
        let list: Vec<EnrolledFixture> = [
            build_fixture(ScriptKind::P2wpkh),
            build_fixture(ScriptKind::P2tr),
        ]
        .into_iter()
        .flatten()
        .collect();
        assert_eq!(list.len(), 2, "BIP 84 and BIP 86 fixtures must initialize");
        list
    })
}

fn origin_bytes(dk: &DerivedKey) -> Vec<u8> {
    let mut out = dk.origin.fingerprint.to_vec();
    for step in &dk.origin.path {
        out.extend_from_slice(&step.to_le_bytes());
    }
    out
}

fn derivation_fields(kind: ScriptKind, dk: &DerivedKey, types: (u8, u8, u8)) -> Vec<Field> {
    if kind == ScriptKind::P2tr {
        let mut val = Vec::new();
        write_compact(&mut val, 0);
        val.extend_from_slice(&origin_bytes(dk));
        let mut tap_key = vec![types.1];
        tap_key.extend_from_slice(&dk.origin.key);
        vec![(tap_key, val), (vec![types.2], dk.origin.key.clone())]
    } else {
        let mut key = vec![types.0];
        key.extend_from_slice(&dk.origin.key);
        vec![(key, origin_bytes(dk))]
    }
}

fn serialize_xpub_78(x: &Xpub) -> [u8; 78] {
    let mut out = [0u8; 78];
    out[..4].copy_from_slice(&x.version);
    out[4] = x.depth;
    out[5..9].copy_from_slice(&x.parent_fingerprint);
    out[9..13].copy_from_slice(&x.child_number.to_be_bytes());
    out[13..45].copy_from_slice(&x.chain_code);
    out[45..78].copy_from_slice(&x.key);
    out
}

fn enrollment_origin(e: &Enrollment) -> Vec<u8> {
    let mut out = e.fingerprint.to_vec();
    for step in &e.account_path {
        out.extend_from_slice(&step.to_le_bytes());
    }
    out
}

fn prepend_global_record(psbt_v0: &[u8], key: &[u8], val: &[u8]) -> Option<Vec<u8>> {
    let body = psbt_v0.strip_prefix(b"psbt\xff")?;
    let mut out = Vec::with_capacity(psbt_v0.len() + key.len() + val.len() + 4);
    out.extend_from_slice(b"psbt\xff");
    write_var_bytes(&mut out, key);
    write_var_bytes(&mut out, val);
    out.extend_from_slice(body);
    Some(out)
}

fn build_psbt_v2(
    kind: ScriptKind,
    unsigned: &Tx,
    funding: &Tx,
    funding_out: &TxOut,
    in_dk: &DerivedKey,
    chg_dk: &DerivedKey,
) -> Option<Vec<u8>> {
    let tx_in = unsigned.inputs.first()?;
    let out_payee = unsigned.outputs.first()?;
    let out_change = unsigned.outputs.get(1)?;

    let mut out = b"psbt\xff".to_vec();
    let put = |buf: &mut Vec<u8>, k: &[u8], v: &[u8]| {
        write_var_bytes(buf, k);
        write_var_bytes(buf, v);
    };

    // Global map (BIP 370): TX_VERSION, FALLBACK_LOCKTIME, INPUT_COUNT, OUTPUT_COUNT, VERSION=2
    put(&mut out, &[0x02], &unsigned.version.to_le_bytes());
    put(&mut out, &[0x03], &unsigned.locktime.to_le_bytes());
    put(&mut out, &[0x04], &[0x01]);
    put(&mut out, &[0x05], &[0x02]);
    put(&mut out, &[0xfb], &2u32.to_le_bytes());
    out.push(0x00);

    // Input 0 map
    if kind == ScriptKind::P2wpkh {
        put(&mut out, &[0x00], &funding.serialize_no_witness());
    }
    let mut wu = Vec::new();
    write_txout(&mut wu, funding_out);
    put(&mut out, &[0x01], &wu);
    put(&mut out, &[0x0e], &tx_in.prevout.txid);
    put(&mut out, &[0x0f], &tx_in.prevout.vout.to_le_bytes());
    put(&mut out, &[0x10], &tx_in.sequence.to_le_bytes());
    for (k, v) in derivation_fields(kind, in_dk, (0x06, 0x16, 0x17)) {
        put(&mut out, &k, &v);
    }
    out.push(0x00);

    // Output 0 map (payee)
    put(&mut out, &[0x03], &out_payee.value.to_le_bytes());
    put(&mut out, &[0x04], &out_payee.script);
    out.push(0x00);

    // Output 1 map (change)
    put(&mut out, &[0x03], &out_change.value.to_le_bytes());
    put(&mut out, &[0x04], &out_change.script);
    for (k, v) in derivation_fields(kind, chg_dk, (0x02, 0x07, 0x05)) {
        put(&mut out, &k, &v);
    }
    out.push(0x00);

    Some(out)
}

fn build_fixture(kind: ScriptKind) -> Option<EnrolledFixture> {
    let (raw_xpub, purpose) = match kind {
        ScriptKind::P2wpkh => (BIP84_ZPUB, 84),
        ScriptKind::P2tr => (BIP86_XPUB, 86),
        _ => return None,
    };
    let xpub = Xpub::parse(raw_xpub).ok()?;
    let enrollment = Enrollment {
        kind,
        xpub,
        fingerprint: FINGERPRINT,
        account_path: vec![purpose | HARDENED, HARDENED, HARDENED],
    };
    let in_dk = enrollment.derive(Chain::External, 0).ok()?;
    let in_dk_1 = enrollment.derive(Chain::External, 1).ok()?;
    let chg_dk = enrollment.derive(Chain::Internal, 0).ok()?;

    let funding_out = TxOut {
        value: 100_000,
        script: in_dk.script.clone(),
    };
    let funding_tx = Tx {
        version: 2,
        inputs: vec![TxIn {
            prevout: OutPoint {
                txid: [0x42; 32],
                vout: 0,
            },
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: vec![vec![0x30; 71], vec![0x02; 33]],
        }],
        outputs: vec![
            funding_out.clone(),
            TxOut {
                value: 40_000,
                script: in_dk_1.script.clone(),
            },
        ],
        locktime: 0,
    };
    let ftxid = funding_tx.txid();
    let prevout = OutPoint {
        txid: ftxid,
        vout: 0,
    };

    let unsigned_tx = Tx {
        version: 2,
        inputs: vec![TxIn {
            prevout,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Vec::new(),
        }],
        outputs: vec![
            TxOut {
                value: 50_000,
                script: ALICE_SCRIPT.to_vec(),
            },
            TxOut {
                value: 48_500,
                script: chg_dk.script.clone(),
            },
        ],
        locktime: 150,
    };

    let mut wu = Vec::new();
    write_txout(&mut wu, &funding_out);
    let mut in_fields = vec![(vec![0x01], wu.clone())];
    if kind == ScriptKind::P2wpkh {
        in_fields.push((vec![0x00], funding_tx.serialize_no_witness()));
    }
    in_fields.extend(derivation_fields(kind, &in_dk, (0x06, 0x16, 0x17)));

    let chg_fields = derivation_fields(kind, &chg_dk, (0x02, 0x07, 0x05));
    let matched_psbt_v0 = write_psbt_v0(
        &unsigned_tx,
        std::slice::from_ref(&in_fields),
        &[Vec::new(), chg_fields.clone()],
    );

    let own_raw = serialize_xpub_78(&enrollment.xpub);
    let mut own_key = vec![0x01];
    own_key.extend_from_slice(&own_raw);
    let own_origin = enrollment_origin(&enrollment);
    let matched_with_own_xpub = prepend_global_record(&matched_psbt_v0, &own_key, &own_origin)?;

    let mut foreign_raw = own_raw;
    foreign_raw[77] ^= 0x01;
    let mut foreign_key = vec![0x01];
    foreign_key.extend_from_slice(&foreign_raw);
    let foreign_xpub_psbt = prepend_global_record(&matched_psbt_v0, &foreign_key, &own_origin)?;

    let matched_psbt_v2 = build_psbt_v2(
        kind,
        &unsigned_tx,
        &funding_tx,
        &funding_out,
        &in_dk,
        &chg_dk,
    )?;

    let wait_unsigned = Tx {
        outputs: vec![
            TxOut {
                value: 50_000,
                script: BOB_SCRIPT.to_vec(),
            },
            TxOut {
                value: 48_500,
                script: chg_dk.script.clone(),
            },
        ],
        ..unsigned_tx.clone()
    };
    let wait_psbt_v0 = write_psbt_v0(&wait_unsigned, &[in_fields], &[Vec::new(), chg_fields]);

    let account = enrollment.account(
        PerChain {
            external: Some(1),
            internal: None,
        },
        PerChain {
            external: 4,
            internal: 4,
        },
    );
    let ctx = Context {
        now: NOW,
        account,
        payees: vec![
            Payee {
                name: "Alice".into(),
                scripts: vec![ALICE_SCRIPT.to_vec()],
                enrolled_at: NOW - 30 * 86_400,
                cooling_off: 86_400,
                cap: None,
                day_cap: None,
                month_cap: None,
            },
            Payee {
                name: "Bob".into(),
                scripts: vec![BOB_SCRIPT.to_vec()],
                enrolled_at: NOW - 1_000,
                cooling_off: 86_400,
                cap: None,
                day_cap: None,
                month_cap: None,
            },
        ],
        rules: Rules {
            fee_rate_cap: 25,
            fee_cap: 10_000,
            payment_cap: 1_000_000,
            day_cap: 2_000_000,
            month_cap: 10_000_000,
            allow_rbf: false,
        },
        history: Vec::new(),
        chain: ChainState {
            tip: 200,
            synced_at: NOW - 60,
            utxos: vec![(prevout, funding_out)],
            used: vec![in_dk.script, in_dk_1.script],
            reserved: Vec::new(),
            confirmations: vec![(prevout, 6)],
            mtp: NOW - 3_600,
        },
        intended: None,
        hold: None,
    };

    Some(EnrolledFixture {
        enrollment,
        ctx,
        chain_txs: vec![funding_tx.clone()],
        funding_tx,
        unsigned_tx,
        matched_psbt_v0,
        matched_with_own_xpub,
        matched_psbt_v2,
        foreign_xpub_psbt,
        wait_psbt_v0,
    })
}
