//! Valid and edge-case seed corpora and AFL++ dictionary tokens for the four Aegis targets.

use super::fixture::{fixtures, ALICE_SCRIPT, BIP84_ZPUB, BOB_SCRIPT};
use super::Target;
use aegis_check::address::{address, Network};
use aegis_check::rules::{OutPoint, TxOut};
use aegis_check::tx::{Tx, TxIn};
use aegis_qr::bbqr::{self, Encoding, FileType};
use aegis_qr::cbor;
use aegis_qr::text::{base32_encode, hex_encode_upper};
use aegis_qr::ur::{encode_single, UrEncoder};

const B64_TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// Padded RFC 4648 Base64 encoder for PSBT seed generation.
pub fn base64_encode(data: &[u8]) -> String {
    let mut out = String::with_capacity(data.len().div_ceil(3) * 4);
    for chunk in data.chunks(3) {
        let b0 = chunk.first().copied().unwrap_or(0) as u32;
        let b1 = chunk.get(1).copied().unwrap_or(0) as u32;
        let b2 = chunk.get(2).copied().unwrap_or(0) as u32;
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(B64_TABLE[((triple >> 18) & 0x3f) as usize] as char);
        out.push(B64_TABLE[((triple >> 12) & 0x3f) as usize] as char);
        if chunk.len() > 1 {
            out.push(B64_TABLE[((triple >> 6) & 0x3f) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(B64_TABLE[(triple & 0x3f) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

/// AFL++ dictionary tokens covering PSBT magic, BC-UR, BBQr, Base64 PSBT, BIP 21,
/// Bech32/Bech32m HRPs, Base58 prefixes, and Bitcoin wire/PSBT delimiters.
pub fn dictionary() -> Vec<&'static [u8]> {
    vec![
        b"psbt\xff",
        b"ur:crypto-psbt/",
        b"ur:psbt/",
        b"UR:CRYPTO-PSBT/",
        b"ur:crypto-account/",
        b"B$",
        b"B$HP0100",
        b"B$2P0100",
        b"B$ZP0100",
        b"B$HT0100",
        b"B$2T0100",
        b"cHNidP",
        b"bitcoin:",
        b"BITCOIN:",
        b"?amount=",
        b"&label=",
        b"&message=",
        b"&req-",
        b"bc1q",
        b"bc1p",
        b"bc1z",
        b"BC1Q",
        b"BC1P",
        b"tb1q",
        b"tb1p",
        b"bcrt1q",
        b"bcrt1p",
        b"1",
        b"3",
        b"m",
        b"n",
        b"2",
        b"xpub",
        b"zpub",
        b"tpub",
        b"vpub",
        b"\x00\x01",
        b"\xfd",
        b"\xfe",
        b"\xff",
        b"\xfb\x04\x02\x00\x00\x00",
        b"Change",
        b"yourself",
    ]
}

/// Initial seed corpus for `target`. Every returned seed is non-empty (`>= 1` byte)
/// so `afl-fuzz -i` accepts the seed directory directly.
pub fn inputs(target: Target) -> Vec<Vec<u8>> {
    let list = match target {
        Target::Qr => qr_seeds(),
        Target::Psbt => psbt_seeds(),
        Target::Tx => tx_seeds(),
        Target::Address => address_seeds(),
    };
    assert!(!list.is_empty(), "every target needs seeds");
    for seed in &list {
        assert!(!seed.is_empty(), "AFL++ refuses 0-byte seed files");
    }
    list
}

fn qr_seeds() -> Vec<Vec<u8>> {
    let fxs = fixtures();
    let Some(p2wpkh) = fxs.first() else {
        return vec![b"cHNidP8=".to_vec()];
    };
    let psbt = &p2wpkh.matched_psbt_v0;
    let raw_tx = p2wpkh.funding_tx.serialize();
    let mut out = Vec::new();

    // 1. Valid single-part UR (`ur:crypto-psbt/...`).
    if let Ok(mut enc) = UrEncoder::psbt(psbt, psbt.len() + 64) {
        out.push(enc.next_part().into_bytes());
        out.push(enc.next_part_qr().into_bytes());
    }

    // 2. Valid alternate `ur:psbt/...` single-part UR.
    out.push(encode_single("psbt", &cbor::encode_bytes(psbt)).into_bytes());

    // 3. Valid multi-part UR (`1-N` .. `N-N`), newline-separated.
    if let Ok(mut enc) = UrEncoder::psbt(psbt, 40) {
        let n = enc.seq_len();
        let frames: Vec<String> = (0..n).map(|_| enc.next_part()).collect();
        out.push(frames.join("\n").into_bytes());

        // 4. Fountain mixed-part sequence (skip part 1, recover via mixed fountain XOR parts).
        if let Ok(mut mixed_enc) = UrEncoder::psbt(psbt, 40) {
            let _skipped = mixed_enc.next_part();
            let mixed: Vec<String> = (0..n + 4).map(|_| mixed_enc.next_part()).collect();
            out.push(mixed.join("\n").into_bytes());
        }

        // 5. Edge case: valid multipart UR frames interleaved with a corrupt frame (progress kept).
        if frames.len() >= 2 {
            let mut noisy = Vec::new();
            if let Some(first) = frames.first() {
                noisy.push(first.as_str());
            }
            noisy.push("ur:crypto-psbt/1-99/notbytewords");
            for rest in frames.iter().skip(1) {
                noisy.push(rest.as_str());
            }
            out.push(noisy.join("\n").into_bytes());
        }
    }

    // 6. Valid BBQr PSBT in Base32 (`2`) and Hex (`H`), single and multi-frame.
    if let Some(frames) = bbqr::split(psbt, FileType::Psbt, Encoding::Base32, 64) {
        out.push(frames.join("\n").into_bytes());
    }
    if let Some(frames) = bbqr::split(psbt, FileType::Psbt, Encoding::Hex, 80) {
        out.push(frames.join("\n").into_bytes());
    }

    // 7. Valid BBQr signed transaction (`T`) in Hex and Base32.
    if let Some(frames) = bbqr::split(&raw_tx, FileType::Transaction, Encoding::Hex, 96) {
        out.push(frames.join("\n").into_bytes());
    }
    if let Some(frames) = bbqr::split(&raw_tx, FileType::Transaction, Encoding::Base32, 96) {
        out.push(frames.join("\n").into_bytes());
    }

    // 8. Valid BBQr raw-deflate (`Z`) PSBT frame using a stored deflate block (`BFINAL=1, BTYPE=00`).
    if let Ok(len16) = u16::try_from(psbt.len()) {
        let mut deflate = Vec::with_capacity(5 + psbt.len());
        deflate.push(0x01);
        deflate.extend_from_slice(&len16.to_le_bytes());
        deflate.extend_from_slice(&(!len16).to_le_bytes());
        deflate.extend_from_slice(psbt);
        let zframe = format!("B$ZP0100{}", base32_encode(&deflate));
        out.push(zframe.into_bytes());
    }

    // 9. Valid Base64 PSBT and bare Hex PSBT / Transaction frames.
    out.push(base64_encode(psbt).into_bytes());
    out.push(hex_encode_upper(psbt).into_bytes());
    out.push(hex_encode_upper(&raw_tx).to_lowercase().into_bytes());

    // 10. Edge cases: format switch, KindMismatch (`B$HT` with PSBT magic), unsupported UR type,
    //     empty frames, and two consecutive scans in one multi-frame stream.
    out.push(b"ur:crypto-psbt/1-2/aeadaolazmjendeoti\nB$HP010070736274FF".to_vec());
    out.push(format!("B$HT0100{}", hex_encode_upper(b"psbt\xff\x00")).into_bytes());
    out.push(b"ur:crypto-account/aeadaolazmjendeoti".to_vec());
    out.push(format!("{}\n{}", base64_encode(psbt), hex_encode_upper(&raw_tx)).into_bytes());
    out.push(b"\n".to_vec());

    out
}

fn psbt_seeds() -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for fx in fixtures() {
        out.push(fx.matched_psbt_v0.clone());
        out.push(fx.matched_with_own_xpub.clone());
        out.push(fx.matched_psbt_v2.clone());
        out.push(fx.foreign_xpub_psbt.clone());
        out.push(fx.wait_psbt_v0.clone());
    }

    // Edge cases:
    // - Unsupported PSBT version 1 (`0xfb` -> `1u32`)
    out.push(b"psbt\xff\x01\xfb\x04\x01\x00\x00\x00\x00".to_vec());
    // - Duplicate global key
    out.push(b"psbt\xff\x01\xfb\x04\x00\x00\x00\x00\x01\xfb\x04\x00\x00\x00\x00\x00".to_vec());
    // - Truncated after magic
    out.push(b"psbt\xff".to_vec());
    // - Non-minimal CompactSize inside global map
    out.push(b"psbt\xff\xfd\x01\x00\xfb\x04\x00\x00\x00\x00\x00".to_vec());
    // - Trailing byte after empty maps
    if let Some(fx) = fixtures().first() {
        let mut trailing = fx.matched_psbt_v0.clone();
        trailing.push(0x00);
        out.push(trailing);
    }

    out
}

fn tx_seeds() -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for fx in fixtures() {
        // Valid non-witness transaction (`allow_witness = false` and `true`).
        out.push(fx.unsigned_tx.serialize_no_witness());
        // Valid BIP 144 SegWit transaction (`allow_witness = true`).
        out.push(fx.funding_tx.serialize());
    }

    // Valid transaction with a 260-byte output script (`0xfd` 3-byte CompactSize).
    let wide_tx = Tx {
        version: 2,
        inputs: vec![TxIn {
            prevout: OutPoint {
                txid: [0x99; 32],
                vout: 1,
            },
            script_sig: vec![0x51; 253],
            sequence: 0xffff_ffff,
            witness: vec![vec![0xaa; 64]],
        }],
        outputs: vec![TxOut {
            value: 50_000,
            script: vec![0x6a; 260],
        }],
        locktime: 500_000_000,
    };
    out.push(wide_tx.serialize());
    out.push(wide_tx.serialize_no_witness());

    // Edge case: 0-input, 1-output non-witness transaction (`0x00, 0x01` after version:
    // valid under `parse_tx(..., false)` and rejected as `BadWitness` under `parse_tx(..., true)`).
    let zero_in = Tx {
        version: 2,
        inputs: Vec::new(),
        outputs: vec![TxOut {
            value: 1_000,
            script: ALICE_SCRIPT.to_vec(),
        }],
        locktime: 0,
    };
    out.push(zero_in.serialize_no_witness());

    // Edge case: SegWit marker + flag with all-empty witness (`BadWitness`).
    let mut empty_wit = vec![2, 0, 0, 0, 0x00, 0x01, 0x01];
    empty_wit.extend_from_slice(&[0x33; 32]);
    empty_wit.extend_from_slice(&[0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff]);
    empty_wit.extend_from_slice(&[0x01, 0xe8, 0x03, 0, 0, 0, 0, 0, 0, 0x01, 0x51]);
    empty_wit.extend_from_slice(&[0x00, 0, 0, 0, 0]);
    out.push(empty_wit);

    // Edge case: non-minimal CompactSize input count (`0xfd, 0x01, 0x00`).
    out.push(vec![2, 0, 0, 0, 0xfd, 1, 0]);

    // Edge case: forged huge CompactSize input count (`0xff` + `u64::MAX`) rejected by `Reader::count(41)`.
    out.push(vec![
        2, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    ]);

    out
}

fn address_seeds() -> Vec<Vec<u8>> {
    let mut out = Vec::new();

    // 1. Raw scripts across P2WPKH, P2WSH, P2TR, witness v2, P2PKH, P2SH, OP_RETURN.
    let mut p2wsh = vec![0x00, 0x20];
    p2wsh.extend_from_slice(&[0x44; 32]);
    let mut p2tr = vec![0x51, 0x20];
    p2tr.extend_from_slice(&[0x55; 32]);
    let mut wit_v2 = vec![0x52, 0x10];
    wit_v2.extend_from_slice(&[0x66; 16]);
    let mut p2sh = vec![0xa9, 0x14];
    p2sh.extend_from_slice(&[0x77; 20]);
    p2sh.push(0x87);
    let mut p2pkh_zeros = vec![0x76, 0xa9, 0x14];
    p2pkh_zeros.extend_from_slice(&[0x00; 20]);
    p2pkh_zeros.extend_from_slice(&[0x88, 0xac]);

    let scripts = [
        ALICE_SCRIPT.to_vec(),
        BOB_SCRIPT.to_vec(),
        p2wsh,
        p2tr,
        wit_v2,
        p2sh,
        p2pkh_zeros,
        vec![0x6a, 0x04, b't', b'e', b's', b't'],
    ];
    for s in &scripts {
        out.push(s.clone());
        for net in [
            Network::Mainnet,
            Network::Testnet,
            Network::Signet,
            Network::Regtest,
        ] {
            if let Some(addr) = address(net, s) {
                out.push(addr.as_bytes().to_vec());
            }
        }
    }

    // 2. Uppercase Bech32, mixed-case Bech32, and BIP 32 Base58Check extended key.
    out.push(b"BC1QW508D6QEJXTDG4Y5R3ZARVARY0C5XW7KV8F3T4".to_vec());
    out.push(b"bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3T4".to_vec());
    out.push(BIP84_ZPUB.as_bytes().to_vec());

    // 3. Payee names: valid ASCII, NFC/NFD accents, RTL script, confusables, reserved app labels,
    //    disallowed punctuation/BiDi overrides, and over-length strings.
    out.push("Alice Bakery".as_bytes().to_vec());
    out.push("Caf\u{00e9}".as_bytes().to_vec());
    out.push("Cafe\u{0301}".as_bytes().to_vec());
    out.push("\u{05d3}\u{05d5}\u{05d3}".as_bytes().to_vec());
    out.push("\u{0391}lice".as_bytes().to_vec());
    out.push(b"Change".to_vec());
    out.push(b"To yourself".to_vec());
    out.push(b"Change address 5".to_vec());
    out.push(b"Exchange address".to_vec());
    out.push(b"Alice: 1 BTC".to_vec());
    out.push(b"Alice | Bob".to_vec());
    out.push("Evil\u{202e}Payee".as_bytes().to_vec());
    out.push("A".repeat(45).into_bytes());

    // 4. BIP 21 URIs: valid payment requests + edge cases.
    out.push(
        b"bitcoin:bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4?amount=0.005&label=Alice%20Shop&message=Order%2042"
            .to_vec(),
    );
    out.push(b"BITCOIN:BC1QW508D6QEJXTDG4Y5R3ZARVARY0C5XW7KV8F3T4?AMOUNT=21000000".to_vec());
    out.push(b"0.00000001".to_vec());
    out.push(b"21000000".to_vec());
    out.push(b"bitcoin:bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4?amount=1&AMOUNT=2".to_vec());
    out.push(b"bitcoin:bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4?req-unknown=1".to_vec());
    out.push(b"bitcoin:bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4?label=%E2%80%AE".to_vec());
    out.push(b"bitcoin:bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4?amount=0".to_vec());

    out
}
