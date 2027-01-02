//! Replays `vectors/valid_block_vectors.json`, which
//! `lean/consensus-rules/ExportValidBlockVectors.lean` computes from `ValidBlockSpec.lean`,
//! against `core_types::chain_rules`, which joins the rules of `core_types::block` and
//! `core_types::spend` for the node.
//!
//! [`ask`] puts its questions as the block store does. The answers give no reason, so [`connect`]
//! joins the same rules here and checks why a block is invalid. The rows use the toy hashes and
//! signature of `ValidBlockVectors.lean`, so they test the rules and how they are joined, never the
//! primitives.

#[allow(dead_code)]
mod support;

use core_types::block::*;
use core_types::chain_rules::{self, Ancestors, BlockLink};
use core_types::chainwork::{block_work, ChainWork};
use core_types::codec::{self, *};
use core_types::spend::{connect_block, Coins, Env, Failure, SpendError, UtxoEntry};
use core_types::weight::ExtraSigWeight;
use core_types::Hash32;
use std::collections::HashMap;
use std::convert::Infallible;
use support::Json;

const VALID_BLOCK_VECTORS: &str = include_str!("../../../vectors/valid_block_vectors.json");

/// Four 64-bit FNV-style lanes over `tag ‖ data`. Not a cryptographic hash.
fn toy_hash(tag: u8, data: &[u8]) -> Hash32 {
    let mut out = [0; 32];
    for (seed, lane) in (1u64..).zip(out.chunks_exact_mut(8)) {
        let x = std::iter::once(&tag).chain(data).fold(seed, |x, &b| {
            x.wrapping_add(u64::from(b) + 1)
                .wrapping_mul(0x100_0000_01b3)
        });
        lane.copy_from_slice(&x.to_le_bytes());
    }
    out
}

fn toy_blake3(data: &[u8]) -> Hash32 {
    toy_hash(0xb3, data)
}

/// The first 32 signature bytes are the toy hash of `0xff ‖ scheme ‖ pubkey ‖ message`.
fn toy_verify(
    scheme: SchemeId,
    pubkey: &[u8; 32],
    message: &Hash32,
    signature: &[u8; SIGNATURE_BYTES],
) -> bool {
    let data = [&[scheme.byte()][..], pubkey, message].concat();
    signature[..32] == toy_hash(0xff, &data)
}

#[derive(Debug, Clone, PartialEq, Default)]
struct Utxo(HashMap<OutPoint, UtxoEntry>);

impl Coins for Utxo {
    type Error = Infallible;

    fn take(&mut self, outpoint: &OutPoint) -> Result<Option<UtxoEntry>, Infallible> {
        Ok(self.0.remove(outpoint))
    }

    fn add(&mut self, outpoint: OutPoint, entry: UtxoEntry) -> Result<bool, Infallible> {
        Ok(self.0.insert(outpoint, entry).is_none())
    }
}

/// Every header from genesis to the tip, and the coins after the tip. Without headers, the state
/// before genesis.
#[derive(Debug, Clone, PartialEq, Default)]
struct State {
    headers: Vec<BlockHeader>,
    utxo: Utxo,
}

#[derive(Debug, PartialEq)]
enum Fault {
    NoChain,
    Encoding,
    Body(BodyError),
    Header(HeaderError),
    Weight,
    Spend(SpendError),
}

/// Work of the chain with these headers. Genesis adds nothing.
fn work(headers: &[BlockHeader]) -> ChainWork {
    headers.iter().skip(1).fold(ChainWork::ZERO, |sum, h| {
        let target = core_types::asert::expand(h.n_bits.get()).unwrap();
        sum.checked_add(&block_work(&target).unwrap()).unwrap()
    })
}

/// Lean `validBlock`, or `validGenesis` before genesis, as `core_types::chain_rules` answers it.
fn ask(genesis_id: Hash32, extra: &ExtraSigWeight, state: &State, bytes: &[u8]) -> Option<State> {
    let link = chain_rules::link(&toy_hash, bytes)?;
    let links: Vec<BlockLink> = state
        .headers
        .iter()
        .map(|h| BlockLink {
            id: codec::block_id(&toy_hash, h),
            parent: h.prev_hash,
            timestamp: h.timestamp.get(),
            n_bits: h.n_bits.get(),
        })
        .collect();
    let height = links.len() as u64;
    let chain = links.first().map(|genesis| Ancestors {
        height,
        parent_work: work(&state.headers),
        genesis: *genesis,
        recent: &links[links.len().saturating_sub(31)..],
    });
    let total =
        chain_rules::chain_work(&toy_hash, &toy_blake3, &genesis_id, chain.as_ref(), bytes)?;
    let net = Env {
        hash: toy_hash,
        verify: toy_verify,
        genesis_id,
    };
    let mut after = state.clone();
    let Ok(valid) = chain_rules::connect(&net, extra, height, &mut after.utxo, bytes);
    if !valid {
        return None;
    }
    let header = Block::decode(bytes).unwrap().header;
    assert_eq!(link.id, codec::block_id(&toy_hash, &header));
    assert_eq!(link.parent, header.prev_hash);
    after.headers.push(header);
    assert_eq!(total, work(&after.headers));
    Some(after)
}

/// Lean `validBlock`, with the reason why a block is invalid.
fn connect(
    genesis_id: Hash32,
    extra: &ExtraSigWeight,
    state: &State,
    bytes: &[u8],
) -> Result<State, Fault> {
    let block = read_block(&toy_hash, bytes).map_err(|e| match e {
        BodyError::Codec(_) => Fault::Encoding,
        e => Fault::Body(e),
    })?;
    let (Some(genesis), Some(parent)) = (state.headers.first(), state.headers.last()) else {
        return Err(Fault::NoChain);
    };
    let height = state.headers.len() as u64;
    let timestamps: Vec<u64> = state.headers.iter().map(|h| h.timestamp.get()).collect();
    let context = HeaderContext {
        parent_id: codec::block_id(&toy_hash, parent),
        parent_work: work(&state.headers),
        height,
        genesis_timestamp: genesis.timestamp.get(),
        genesis_n_bits: genesis.n_bits.get(),
        timestamps: &timestamps[timestamps.len().saturating_sub(31)..],
    };
    check_header(&toy_hash, &toy_blake3, &context, &block.header).map_err(Fault::Header)?;
    if !body_weight_valid(extra, block.txs.as_slice()) {
        return Err(Fault::Weight);
    }
    let env = Env {
        hash: toy_hash,
        verify: toy_verify,
        genesis_id,
    };
    let mut utxo = state.utxo.clone();
    connect_block(&env, height, &mut utxo, block.txs.as_slice()).map_err(|e| match e {
        Failure::Invalid(e) => Fault::Spend(e),
        Failure::Local(e) => match e {},
    })?;
    let mut headers = state.headers.clone();
    headers.push(block.header);
    Ok(State { headers, utxo })
}

fn int<T: std::str::FromStr<Err: std::fmt::Debug>>(j: &Json) -> T {
    j.str().parse().unwrap()
}

fn utxo(j: &Json) -> Utxo {
    let entries = j.arr().iter().map(|e| {
        let prevout = OutPoint {
            txid: e.get("txid").hash(),
            vout: int(e.get("vout")),
        };
        let entry = UtxoEntry {
            output: Spendable {
                amount: Amount::new(int(e.get("amount"))).unwrap(),
                locking_digest: e.get("locking_digest").hash(),
            },
            create_height: int(e.get("create_height")),
            is_coinbase: e.get("coinbase").bool(),
        };
        (prevout, entry)
    });
    let set: HashMap<_, _> = entries.collect();
    assert_eq!(set.len(), j.arr().len(), "an OutPoint is listed twice");
    Utxo(set)
}

/// The rule each invalid row breaks, judged from its name and not from the code.
fn reason(name: &str) -> Fault {
    match name {
        "empty" | "trailing byte" | "last byte missing" | "timestamp 2^40 + 1" => Fault::Encoding,
        "tx_merkle_root of another body" => Fault::Body(BodyError::TxRoot),
        "witness_commitment_root of another body" => Fault::Body(BodyError::WitnessRoot),
        "no chain" => Fault::NoChain,
        "prev_hash of the grandparent" | "genesis after genesis" => {
            Fault::Header(HeaderError::WrongParent)
        }
        "timestamp one second before the parent" | "seventh block in one second" => {
            Fault::Header(HeaderError::Timestamp)
        }
        "n_bits of genesis"
        | "n_bits of the parent"
        | "n_bits one step harder than required"
        | "n_bits from the parent's timestamp" => Fault::Header(HeaderError::NBits),
        "proof of work above the target" => Fault::Header(HeaderError::ProofOfWork),
        "scheme 0x01 surcharge one above the limit"
        | "scheme 0x02 surcharge one above the limit"
        | "surcharge of a second signature one above the limit" => Fault::Weight,
        "coinbase of height 11" | "coinbase of height 13" => {
            Fault::Spend(SpendError::CoinbaseHeightMismatch)
        }
        "claim one atom above the subsidy" | "claim one atom above the subsidy and the fees" => {
            Fault::Spend(SpendError::CoinbaseAboveLimit)
        }
        "missing input" => Fault::Spend(SpendError::MissingInput),
        "signature for another network" | "invalid spend before a valid one" => {
            Fault::Spend(SpendError::InvalidSignature)
        }
        "no coinbase" => Fault::Spend(SpendError::MissingCoinbase),
        other => panic!("no reason for the invalid row {other}"),
    }
}

#[test]
fn toy_hashes_match_lean() {
    let vectors = Json::parse(VALID_BLOCK_VECTORS);
    assert_eq!(toy_hash(b'a', b"bc"), vectors.get("toy_hash_abc").hash());
    assert_eq!(toy_blake3(b"abc"), vectors.get("toy_blake3_abc").hash());
}

#[test]
fn valid_blocks_match_lean() {
    let vectors = Json::parse(VALID_BLOCK_VECTORS);
    let genesis_id = vectors.get("genesis_id").hash();
    let state = |name: &str| {
        let states = vectors.get("valid_block_states").arr();
        let found = states.iter().find(|s| s.get("name").str() == name).unwrap();
        let headers = found.get("headers").arr().iter();
        State {
            headers: headers
                .map(|h| BlockHeader::decode(&h.bytes()).unwrap())
                .collect(),
            utxo: utxo(found.get("utxo")),
        }
    };
    let rows = vectors.get("valid_blocks").arr();
    assert_eq!(rows.len(), 37);
    for row in rows {
        let name = row.get("name").str();
        let before = state(row.get("state").str());
        let [sha2, shake] = row.get("extra_sig_weight").arr() else {
            panic!("{name}: two surcharges expected")
        };
        let extra = ExtraSigWeight {
            sha2_128s: int(sha2),
            shake_128s: int(shake),
        };
        let bytes = row.get("block").bytes();
        let want = if row.get("valid").bool() {
            let mut headers = before.headers.clone();
            headers.push(Block::decode(&bytes).unwrap().header);
            Ok(State {
                headers,
                utxo: utxo(row.get("next")),
            })
        } else {
            Err(reason(name))
        };
        let got = ask(genesis_id, &extra, &before, &bytes);
        assert_eq!(got.as_ref(), want.as_ref().ok(), "{name}");
        assert_eq!(connect(genesis_id, &extra, &before, &bytes), want, "{name}");
    }
}

#[test]
fn genesis_blocks_match_lean() {
    let vectors = Json::parse(VALID_BLOCK_VECTORS);
    let rows = vectors.get("valid_genesis").arr();
    assert_eq!(rows.len(), 11);
    for row in rows {
        let got = ask(
            row.get("genesis_id").hash(),
            &ExtraSigWeight::TESTNET_V0,
            &State::default(),
            &row.get("block").bytes(),
        );
        assert_eq!(
            got.is_some(),
            row.get("valid").bool(),
            "{}",
            row.get("name").str()
        );
    }
}

#[test]
fn chains_match_lean() {
    let vectors = Json::parse(VALID_BLOCK_VECTORS);
    let genesis_id = vectors.get("genesis_id").hash();
    let rows = vectors.get("valid_chains").arr();
    assert_eq!(rows.len(), 9);
    for row in rows {
        let mut blocks = row.get("blocks").arr().iter();
        let end = blocks.try_fold(State::default(), |state, block| {
            ask(
                genesis_id,
                &ExtraSigWeight::TESTNET_V0,
                &state,
                &block.bytes(),
            )
        });
        assert_eq!(
            end.is_some_and(|state| !state.headers.is_empty()),
            row.get("valid").bool(),
            "{}",
            row.get("name").str()
        );
    }
}
