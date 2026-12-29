//! Random reorganizations under the real block rules (#528).
//!
//! `ReorgStmt` in `ValidBlockSpec.lean` says that undoing blocks and connecting others gives the
//! coins of the new branch alone. Here the block store must do the same, on both index backends.
//! `tests/chain.rs` tests the store the same way under toy rules. Here the locks, the maturity of a
//! coinbase and the age of a coin depend on the branch too.
//!
//! Expected results come from [`Model`], which undoes nothing: the coins of each block are those of
//! its parent, changed by its own transactions. It has its own copy of the spending rules. Only the
//! signature check is not the real one, because signing this many payments would take too long.
//! `tests/spending.rs` tests that one.
//!
//! The second store drops signatures all the time, sometimes up to its tip. It must still agree with
//! the first one, which keeps them.

mod common;

use common::{open_index, Fault, SimDisk};
use core_types::asert::expand;
use core_types::block::{expected_n_bits, pow_hash, pow_valid};
use core_types::chainwork::{block_work, ChainWork};
use core_types::codec::{self, *};
use core_types::emission::subsidy_at_height;
use core_types::Hash32;
use node::archive::{BlockArchive, Position, Record};
use node::chain::{Added, ChainRules, ChainStore};
use node::error::StoreError;
use node::index::{IndexContents, MemoryIndex, OutPoint, UtxoIndex};
use node::rules::{blake3, sha3, Rules};
use node::spending::Spending;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The target `2^249`, which about every 128th nonce meets. Slow blocks ease it up to `2^252`.
const N_BITS: u32 = 0x2002_0000;
const CACHE_BYTES: usize = 1 << 22;
/// Small, so that signatures are often dropped.
const SEGMENT_BYTES: u64 = 1 << 15;
const PUBKEY: [u8; 32] = [7; 32];
const SCHEME: SchemeId = SchemeId::Sha2_128s;
/// Blocks that every branch has, so that the first coinbases can be spent soon after.
const TRUNK: u64 = 725;

/// The first 32 bytes of a test signature. The rest is zero.
fn seal(scheme: SchemeId, pubkey: &[u8; 32], message: &Hash32) -> Hash32 {
    sha3(0xff, &[&[scheme.byte()][..], pubkey, message].concat())
}

fn seal_valid(
    scheme: SchemeId,
    pubkey: &[u8; 32],
    message: &Hash32,
    signature: &[u8; SIGNATURE_BYTES],
) -> bool {
    signature[..32] == seal(scheme, pubkey, message)
}

fn next(random: &mut u64, below: usize) -> usize {
    *random = random
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    ((*random >> 33) as usize) % below
}

#[derive(Debug, Clone, Copy)]
struct Coin {
    atoms: u64,
    height: u64,
    /// 0, or 720 and 262,980 for the coins of a coinbase.
    wait: u64,
}

type CoinMap = BTreeMap<OutPoint, Coin>;

/// What the index must hold: amount, locking digest, height and origin.
fn stored(coins: &CoinMap, owner: &Hash32) -> BTreeMap<OutPoint, Vec<u8>> {
    let bytes = |coin: &Coin| {
        let mut out = coin.atoms.to_le_bytes().to_vec();
        out.extend(owner);
        out.extend(coin.height.to_le_bytes());
        out.push(match coin.wait {
            0 => 0,
            720 => 1,
            262_980 => 5,
            wait => panic!("no coin of this test waits {wait} blocks"),
        });
        out
    };
    coins.iter().map(|(at, coin)| (*at, bytes(coin))).collect()
}

/// A payment, and whether its signature was spoiled.
#[derive(Debug, Clone)]
struct Payment {
    tx: Transaction,
    forged: bool,
}

/// Why the model refuses a transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Refusal {
    MissingCoin,
    Immature,
    TooYoung,
    TooEarly,
    TooMuch,
    Forged,
    Greedy,
}

fn add_outputs(coins: &mut CoinMap, tx: &Transaction, outputs: &[TxOut], height: u64) -> u64 {
    let id = txid(&sha3, tx.base());
    let mut total = 0;
    for (vout, output) in (0..).zip(outputs) {
        match output {
            TxOut::Spendable(output) => {
                let coin = Coin {
                    atoms: output.amount.get(),
                    height,
                    // The first output of every coinbase here is the whole locked part.
                    wait: match tx.base() {
                        BaseTx::Coinbase(_) if vout == 0 => 262_980,
                        BaseTx::Coinbase(_) => 720,
                        BaseTx::Spend(_) => 0,
                    },
                };
                total += coin.atoms;
                assert!(coins.insert(OutPoint { txid: id, vout }, coin).is_none());
            }
            TxOut::BurnData(burn) => total += burn.amount.get(),
        }
    }
    total
}

/// Applies a payment in a block at `height` and returns its fee.
fn pay(coins: &mut CoinMap, payment: &Payment, height: u64) -> Result<u64, Refusal> {
    let BaseTx::Spend(spend) = payment.tx.base() else {
        panic!("a payment is not a coinbase")
    };
    if height < spend.min_spend_height {
        return Err(Refusal::TooEarly);
    }
    let mut total_in = 0;
    for input in spend.inputs.as_slice() {
        let coin = coins.remove(&key(&input.prevout));
        let coin = coin.ok_or(Refusal::MissingCoin)?;
        let age = height - coin.height;
        if age < coin.wait {
            return Err(Refusal::Immature);
        }
        if age < u64::from(input.min_input_age_blocks) {
            return Err(Refusal::TooYoung);
        }
        total_in += coin.atoms;
    }
    let total_out = add_outputs(coins, &payment.tx, spend.outputs.as_slice(), height);
    if payment.forged {
        return Err(Refusal::Forged);
    }
    total_in.checked_sub(total_out).ok_or(Refusal::TooMuch)
}

fn key(outpoint: &codec::OutPoint) -> OutPoint {
    OutPoint {
        txid: outpoint.txid,
        vout: outpoint.vout,
    }
}

/// A block that was offered. The coins are those after it, or `None` if its chain is invalid.
struct Known {
    id: Hash32,
    parent: usize,
    height: u64,
    timestamp: u64,
    work: ChainWork,
    coins: Option<Rc<CoinMap>>,
    /// What is wrong with the block itself, and how many payments follow it there.
    faults: Vec<(Refusal, usize)>,
}

struct Model {
    genesis: Vec<u8>,
    owner: Hash32,
    blocks: Vec<Known>,
    /// The bytes of the same blocks.
    mined: Vec<Vec<u8>>,
    /// Payments of any branch, to be offered again on others.
    payments: Vec<Payment>,
    refusals: BTreeMap<Refusal, usize>,
    /// Payments that are in valid blocks of two branches, at different heights.
    moved: usize,
    mined_at: BTreeMap<Hash32, u64>,
}

fn output(atoms: u64, owner: Hash32) -> TxOut {
    TxOut::Spendable(Spendable {
        amount: Amount::new(atoms).unwrap(),
        locking_digest: owner,
    })
}

fn coinbase(height: u64, outputs: Vec<TxOut>) -> Transaction {
    let tag = BoundedVec::new(vec![]).unwrap();
    let coinbase = Coinbase::new(height, tag, BoundedVec::new(outputs).unwrap()).unwrap();
    Transaction::new(BaseTx::Coinbase(coinbase), BoundedVec::new(vec![]).unwrap()).unwrap()
}

fn block(prev_hash: Hash32, timestamp: u64, n_bits: u32, txs: Vec<Transaction>) -> Block {
    let txids: Vec<_> = txs.iter().map(|tx| txid(&sha3, tx.base())).collect();
    let wtxids: Vec<_> = txs.iter().map(|tx| wtxid(&sha3, tx)).collect();
    Block {
        header: BlockHeader {
            nonce: [0; 32],
            prev_hash,
            tx_merkle_root: tx_merkle_root(&sha3, &txids).unwrap(),
            witness_commitment_root: witness_commitment_root(&sha3, &wtxids).unwrap(),
            timestamp: Timestamp::new(timestamp).unwrap(),
            n_bits: NBits::new(n_bits).unwrap(),
        },
        txs: BoundedVec::new(txs).unwrap(),
    }
}

impl Model {
    fn new() -> Model {
        let genesis = block([0; 32], 0, N_BITS, vec![coinbase(0, vec![])]);
        Model {
            genesis: genesis.encode(),
            mined: vec![genesis.encode()],
            owner: single_sig_locking_digest(&sha3, SCHEME, &PUBKEY),
            blocks: vec![Known {
                id: block_id(&sha3, &genesis.header),
                parent: 0,
                height: 0,
                timestamp: 0,
                work: ChainWork::ZERO,
                coins: Some(Rc::default()),
                faults: vec![],
            }],
            payments: vec![],
            refusals: BTreeMap::new(),
            moved: 0,
            mined_at: BTreeMap::new(),
        }
    }

    fn open<I: UtxoIndex>(
        &self,
        disk: &SimDisk,
        index: I,
    ) -> ChainStore<SimDisk, I, Rules<Spending>> {
        self.try_open(disk, index).unwrap()
    }

    fn rules(&self) -> Rules<Spending> {
        Rules {
            genesis_id: self.blocks[0].id,
            spending: Spending::with_test_signatures(seal_valid),
        }
    }

    fn try_open<I: UtxoIndex>(
        &self,
        disk: &SimDisk,
        index: I,
    ) -> Result<ChainStore<SimDisk, I, Rules<Spending>>, StoreError> {
        let (id, genesis) = (self.blocks[0].id, &self.genesis);
        ChainStore::open(
            disk.clone(),
            SEGMENT_BYTES,
            index,
            self.rules(),
            id,
            genesis,
        )
    }

    /// Builds the index from an archive with the chain up to `parent`, `block` and then `other`, which
    /// has the same parent and work. Returns the tip, which is `other` only if `block` was refused.
    fn rebuild(
        &self,
        parent: usize,
        block: &[u8],
        other: &[u8],
        with_signatures: bool,
    ) -> Result<Hash32, StoreError> {
        let mut chain = vec![];
        let mut on = parent;
        while on != 0 {
            chain.push(&self.mined[on][..]);
            on = self.blocks[on].parent;
        }
        chain.push(&self.genesis);
        let disk = SimDisk::new(Fault::Never);
        let open = |segment_bytes| {
            BlockArchive::open(disk.clone(), self.blocks[0].id, segment_bytes, None).unwrap()
        };
        let mut archive = open(1 << 30);
        for block in chain.into_iter().rev() {
            archive.append(block).unwrap();
        }
        // From here on, each block gets a segment of its own.
        drop(archive);
        let mut archive = open(1);
        let segment = archive.append(block).unwrap().start.segment;
        assert_eq!(segment, 1);
        archive.append(other).unwrap();
        if !with_signatures {
            let rules = self.rules();
            let cuts = |record: &Record| Ok(rules.signatures(&record.block));
            let cut = archive.thin_out(segment, SIGNATURE_BYTES as u32, cuts);
            cut.unwrap();
        }
        drop(archive);
        Ok(self.try_open(&disk, MemoryIndex::default())?.tip())
    }

    /// The first offered of the valid blocks with the most work.
    fn best(&self) -> usize {
        let mut best = 0;
        for (i, block) in self.blocks.iter().enumerate() {
            if block.coins.is_some() && block.work > self.blocks[best].work {
                best = i;
            }
        }
        best
    }

    /// Blocks that a chain from `old` to `new` undoes.
    fn undone(&self, mut old: usize, mut new: usize) -> u64 {
        let height = self.blocks[old].height;
        while old != new {
            let deeper = self.blocks[old].height >= self.blocks[new].height;
            let node = if deeper { &mut old } else { &mut new };
            *node = self.blocks[*node].parent;
        }
        height - self.blocks[old].height
    }

    /// Spends one or two of `coins`, sometimes with a lock or a fault.
    fn new_payment(&self, random: &mut u64, coins: &CoinMap, height: u64) -> Option<Payment> {
        // Coins of the first coinbases, which are about to mature, and coins of payments. One time
        // in three, only coins that this block made.
        let same_block = next(random, 3) == 0;
        let near: Vec<_> = coins
            .iter()
            .filter(|(_, coin)| coin.wait == 0 || coin.height + coin.wait < height + 3)
            .filter(|(_, coin)| !same_block || coin.height == height)
            .collect();
        if near.is_empty() {
            return None;
        }
        let first = next(random, near.len());
        let inputs: Vec<_> = near[first..].iter().take(1 + next(random, 2)).collect();
        let total: u64 = inputs.iter().map(|(_, coin)| coin.atoms).sum();
        // Some age locks end with this block, and some only with the next one.
        let newest = inputs.iter().map(|(_, coin)| coin.height).max()?;
        let age = (height - newest) as u32;
        let min_input_age_blocks = [0, 0, 0, age, age + 1][next(random, 5)];
        let min_spend_height = [0, 0, 0, height, height + 1][next(random, 5)];
        // The fee, or one atom too much.
        let paid = match next(random, 12) {
            0 => total + 1,
            _ => total - next(random, 3) as u64,
        };
        let burned = next(random, 2) as u64;
        let half = paid / 2;
        // Two outputs of at least the smallest coin.
        if half < MIN_SPENDABLE_ATOMS + burned {
            return None;
        }
        let mut outputs = vec![
            output(half, self.owner),
            output(paid - half - burned, self.owner),
        ];
        if burned > 0 {
            let burn = Burn {
                amount: BurnAmount::new(burned).unwrap(),
                payload: BoundedVec::new(vec![]).unwrap(),
            };
            outputs.insert(1, TxOut::BurnData(burn));
        }
        let input = |outpoint: &OutPoint| TxIn {
            prevout: codec::OutPoint {
                txid: outpoint.txid,
                vout: outpoint.vout,
            },
            min_input_age_blocks,
        };
        let body = Spend {
            min_spend_height,
            inputs: BoundedVec::new(inputs.iter().map(|(at, _)| input(at)).collect()).unwrap(),
            outputs: BoundedVec::new(outputs).unwrap(),
        };
        let spent = inputs.iter().map(|(_, coin)| Spendable {
            amount: Amount::new(coin.atoms).unwrap(),
            locking_digest: self.owner,
        });
        let digests = SpendDigests::compute(&sha3, &body, &spent.collect::<Vec<_>>()).unwrap();
        let forged = next(random, 12) == 0;
        let witness = (0..inputs.len()).map(|input_index| {
            let preimage = SighashPreimage {
                genesis_id: self.blocks[0].id,
                min_spend_height,
                digests,
                total_input_atoms: total,
                fee_atoms: total.saturating_sub(paid),
                input_index: input_index as u32,
                scheme: SCHEME,
            };
            let mut signature = Box::new([0; SIGNATURE_BYTES]);
            signature[..32].copy_from_slice(&seal(SCHEME, &PUBKEY, &preimage.message(&sha3)));
            signature[0] ^= u8::from(forged);
            InputWitness {
                scheme: SCHEME,
                pubkey: PUBKEY,
                signature,
            }
        });
        let witness = BoundedVec::new(witness.collect()).unwrap();
        let tx = Transaction::new(BaseTx::Spend(body), witness).unwrap();
        Some(Payment { tx, forged })
    }

    /// Mines a block after `parent` and notes what it does. About one in eight is invalid.
    fn mine(&mut self, random: &mut u64, parent: usize, seconds: u64) -> Vec<u8> {
        let height = self.blocks[parent].height + 1;
        let chain_valid = self.blocks[parent].coins.is_some();
        let mut coins = self.blocks[parent].coins.as_deref().cloned();
        let mut state = coins.take().unwrap_or_default();
        let (mut txs, mut fees, mut refusal) = (vec![], 0, None);
        let mut faults: Vec<(Refusal, usize)> = vec![];
        if height > TRUNK {
            for _ in 0..next(random, 6) {
                let old = self.payments.len();
                let payment = if old > 0 && next(random, 2) == 0 {
                    // One of the last payments, of whichever branch.
                    Some(self.payments[old - 1 - next(random, old.min(40))].clone())
                } else {
                    self.new_payment(random, &state, height)
                };
                let Some(payment) = payment else { continue };
                let mut after = state.clone();
                match pay(&mut after, &payment, height) {
                    Ok(fee) => {
                        state = after;
                        fees += fee;
                    }
                    // Most blocks leave out what is invalid. Coins that are one block too young
                    // are rare, so those stay in more often.
                    Err(why) => {
                        let young = matches!(why, Refusal::Immature | Refusal::TooYoung);
                        if next(random, if young { 3 } else { 12 }) > 0 {
                            continue;
                        }
                        refusal = refusal.or(Some(why));
                        faults.push((why, txs.len()));
                    }
                }
                self.payments.push(payment.clone());
                txs.push(payment);
            }
        }
        // The same coinbase is often on two branches.
        let mut claim = subsidy_at_height(height) + fees;
        if height > TRUNK && next(random, 40) == 0 {
            claim += 1;
            refusal = refusal.or(Some(Refusal::Greedy));
            faults.push((Refusal::Greedy, txs.len()));
        }
        for (_, place) in &mut faults {
            *place = txs.len().saturating_sub(*place + 1);
        }
        // Three quarters of the subsidy come free later (wave 2 §4.3).
        let locked = subsidy_at_height(height) * 3 / 4;
        let outputs = [locked, 1_000_000, 2_000_000, claim - locked - 3_000_000]
            .map(|atoms| output(atoms, self.owner));
        let miner = coinbase(height, outputs.to_vec());
        add_outputs(&mut state, &miner, &outputs, height);

        let valid = chain_valid && refusal.is_none();
        if chain_valid {
            if let Some(why) = refusal {
                *self.refusals.entry(why).or_default() += 1;
            }
        }
        if valid {
            for payment in &txs {
                let id = txid(&sha3, payment.tx.base());
                let before = self.mined_at.insert(id, height);
                self.moved += usize::from(before.is_some_and(|before| before != height));
            }
        }

        let before = &self.blocks[parent];
        let n_bits = expected_n_bits(N_BITS, 0, before.timestamp, height).unwrap();
        // Blocks mined after the same parent differ at least in their time.
        let twins = self.blocks.iter().filter(|b| b.parent == parent).count();
        let timestamp = before.timestamp + seconds + twins as u64;
        let txs = std::iter::once(miner).chain(txs.into_iter().map(|payment| payment.tx));
        let mut block = block(before.id, timestamp, n_bits, txs.collect());
        let found = (0..u64::MAX).any(|nonce| {
            block.header.nonce[..8].copy_from_slice(&nonce.to_le_bytes());
            pow_valid(&pow_hash(&sha3, &blake3, &block.header), n_bits)
        });
        assert!(found);
        let own_work = block_work(&expand(n_bits).unwrap()).unwrap();
        self.blocks.push(Known {
            id: block_id(&sha3, &block.header),
            parent,
            height,
            timestamp,
            work: before.work.checked_add(&own_work).unwrap(),
            coins: valid.then(|| Rc::new(state)),
            faults,
        });
        self.mined.push(block.encode());
        block.encode()
    }

    /// The store must be at the best block, with exactly its coins.
    fn check(&self, tip: Hash32, contents: &IndexContents, what: &str) {
        let best = &self.blocks[self.best()];
        assert_eq!(tip, best.id, "{what}");
        let coins = stored(best.coins.as_ref().unwrap(), &self.owner);
        assert!(contents.coins == coins, "{what}: other coins");
        // One undo record for each block of the active chain.
        assert_eq!(contents.undo.len() as u64, best.height + 1, "{what}");
    }
}

#[test]
fn a_reorganized_store_has_the_coins_of_its_branch_alone() {
    let (mut random, mut drops) = (6, 1);
    let mut model = Model::new();
    let (disk_a, disk_b) = (SimDisk::new(Fault::Never), SimDisk::new(Fault::Never));
    let mut memory = model.open(&disk_a, MemoryIndex::default());
    let mut redb = model.open(&disk_b, open_index(&disk_b, CACHE_BYTES).unwrap());
    for parent in 0..TRUNK as usize {
        let block = model.mine(&mut random, parent, 120);
        assert_eq!(memory.add_block(&block).unwrap(), Added::Active);
        assert_eq!(redb.add_block(&block).unwrap(), Added::Active);
    }

    let (mut switches, mut shorter, mut deepest, mut failed_switches) = (0, 0, 0, 0);
    let mut dropped = BTreeSet::new();
    let mut parent = TRUNK as usize;
    for n in 0..400 {
        let known = model.blocks.len();
        // Goes on with the last block, or with another one of the last few. A block after an invalid
        // one is rare.
        let is_valid = |i: usize| model.blocks[i].coins.is_some();
        let range = [4, 4, 25][next(&mut random, 3)];
        let mut again = next(&mut random, 3) == 0;
        while again || !is_valid(parent) && next(&mut random, 8) > 0 {
            parent = known - 1 - next(&mut random, (known - TRUNK as usize).min(range));
            again = false;
        }
        // After a slow block the next ones are easier, so the longest branch may have less work.
        let seconds = match next(&mut random, 30) {
            0 => 100_000,
            1..=14 => 1,
            _ => 120,
        };
        let old = model.best();
        let block = model.mine(&mut random, parent, seconds);
        let new = model.best();
        parent = known;

        let what = format!("block {n}");
        let added = memory.add_block(&block).unwrap();
        assert_eq!(redb.add_block(&block).unwrap(), added, "{what}");
        assert_eq!(added == Added::Active, new == known, "{what}");
        let is_valid = |i: usize| model.blocks[i].coins.is_some();
        assert!(added != Added::Invalid || !is_valid(known), "{what}");
        let contents = memory.index().contents().unwrap();
        model.check(memory.tip(), &contents, &what);
        assert_eq!(redb.tip(), memory.tip(), "{what}");

        let undone = model.undone(old, new);
        // Reading this index is slow.
        if undone > 0 || n % 10 == 0 {
            assert!(redb.index().contents().unwrap() == contents, "{what}");
        }
        switches += usize::from(undone > 0);
        shorter += usize::from(model.blocks[new].height < model.blocks[old].height);
        deepest = deepest.max(undone);
        // The store refuses a block after an invalid one at once, without a switch.
        let on = model.blocks[known].parent;
        failed_switches += usize::from(added == Added::Invalid && on != old && is_valid(on));
        let keep = [0, 0, 5, 30][next(&mut drops, 4)];
        while redb.drop_signatures(keep).unwrap() {}
        let mut on = new;
        for _ in 0..keep {
            assert!(redb.block(&model.blocks[on].id).unwrap().is_some() || dropped.contains(&on));
            on = model.blocks[on].parent;
        }
        let is_gone = |i: &usize| redb.block(&model.blocks[*i].id).unwrap().is_none();
        dropped.extend((known.saturating_sub(60)..=known).filter(is_gone));
        if n % 50 == 0 {
            // Both forget which blocks were refused. The first is also built again from its archive.
            memory = model.open(&disk_a, MemoryIndex::default());
            drop(redb);
            redb = model.open(&disk_b, open_index(&disk_b, CACHE_BYTES).unwrap());
        }
    }

    // Built again from the archive alone.
    let contents = redb.index().contents().unwrap();
    let rebuilt = model.open(&disk_b.after_kill(Fault::Never), MemoryIndex::default());
    assert!(rebuilt.index().contents().unwrap() == contents);

    // Only blocks that were accepted lack their signatures. The rest are complete.
    let mut without = 0;
    for block in &model.blocks {
        let (kept, whole) = (redb.block(&block.id), memory.block(&block.id).unwrap());
        assert_eq!(
            redb.block_size(&block.id).unwrap().is_some(),
            kept.as_ref().unwrap().is_some()
        );
        if let (None, Some(whole)) = (kept.as_ref().unwrap(), &whole) {
            assert!(block.coins.is_some());
            without += 1;
            let mut header = [0; HEADER_BYTES];
            redb.read_part(&block.id, 0, &mut header).unwrap();
            assert_eq!(header, whole[..HEADER_BYTES]);
            let mut all = vec![0; whole.len()];
            assert!(redb.read_part(&block.id, 0, &mut all).is_err());
        } else {
            assert!(kept.unwrap() == whole);
        }
    }

    // Enough of everything to mean something.
    let size = |disk: &SimDisk| -> usize {
        let files = disk.contents().into_iter();
        files
            .filter(|(name, _)| name.ends_with(".dat"))
            .map(|(_, bytes)| bytes.len())
            .sum()
    };
    let sizes = (size(&disk_a), size(&disk_b));
    println!("{without} without signatures, {sizes:?} bytes");
    assert!(without >= 50);
    let (moved, refusals) = (model.moved, &model.refusals);
    assert!(
        switches >= 25 && shorter >= 1 && deepest >= 10 && failed_switches >= 8 && moved >= 75,
        "{switches} switches, {shorter} to a shorter chain, {deepest} blocks undone at most, \
         {failed_switches} refused, {moved} payments in blocks of two heights"
    );
    // Every reason to refuse a block was met on a valid chain.
    assert_eq!(refusals.len(), 7, "{refusals:?}");
}

/// Leaves a branch whose signatures are gone, and comes back to it, also after a restart. The other
/// branch keeps its signatures, and a block there with a bad one is refused although it is old.
#[test]
fn returns_to_a_branch_without_signatures() {
    let mut random = 5;
    let mut model = Model::new();
    let disk = SimDisk::new(Fault::Never);
    let mut store = model.open(&disk, MemoryIndex::default());
    for parent in 0..TRUNK as usize {
        let block = model.mine(&mut random, parent, 120);
        assert_eq!(store.add_block(&block).unwrap(), Added::Active);
    }
    let mut branches = [TRUNK as usize; 2];
    let (mut returned, mut refused, mut undone) = (0, 0, 0);
    for round in 0..8 {
        // Overtakes the other branch by some blocks.
        let side = round % 2;
        let old = model.best();
        let target = model.blocks[old].height + 6;
        let mut offered = Vec::new();
        while model.blocks[branches[side]].height < target {
            let known = model.blocks.len();
            offered.push((known, model.mine(&mut random, branches[side], 120)));
            if model.blocks[known].coins.is_some() {
                branches[side] = known;
            }
        }
        for (i, block) in offered {
            let before = store.tip();
            let added = store.add_block(&block).unwrap();
            if model.blocks[i].coins.is_none() && added == Added::Invalid {
                refused += 1;
                assert_eq!(store.tip(), before);
            }
            // While the other branch is still the best one, its signatures go as well.
            while store.drop_signatures(0).unwrap() {}
        }
        let mut on = model.best();
        assert_eq!(store.tip(), model.blocks[on].id);
        model.check(
            store.tip(),
            &store.index().contents().unwrap(),
            "after a switch",
        );
        undone = undone.max(model.undone(old, on));
        while model.blocks[on].height > model.blocks[old].height - 6 {
            on = model.blocks[on].parent;
        }
        while model.blocks[on].height > TRUNK {
            returned += usize::from(store.block(&model.blocks[on].id).unwrap().is_none());
            on = model.blocks[on].parent;
        }
        if round % 3 == 2 {
            let contents = store.index().contents().unwrap();
            store = model.open(&disk, MemoryIndex::default());
            assert!(store.index().contents().unwrap() == contents);
        }
    }

    // Exactly the signatures are gone: a block decodes, and has zeros there and the rest as before.
    let genesis_id = model.blocks[0].id;
    let archive = BlockArchive::open(disk.clone(), genesis_id, SEGMENT_BYTES, None).unwrap();
    let (mut at, mut offered) = (Position::START, model.mined.iter());
    while let Some(record) = archive.read(at).unwrap() {
        at = record.mark.end;
        let id = block_id(&sha3, &Block::decode(&record.block).unwrap().header);
        let mut whole = loop {
            let block = Block::decode(offered.next().unwrap()).unwrap();
            if block_id(&sha3, &block.header) == id {
                break block;
            }
        };
        if !record.is_whole {
            let txs = whole.txs.as_slice().iter().map(|tx| {
                let unsigned = |witness: &InputWitness| InputWitness {
                    signature: Box::new([0; SIGNATURE_BYTES]),
                    ..witness.clone()
                };
                let witness = tx.witness().as_slice().iter().map(unsigned).collect();
                let witness = BoundedVec::new(witness).unwrap();
                Transaction::new(tx.base().clone(), witness).unwrap()
            });
            whole.txs = BoundedVec::new(txs.collect()).unwrap();
        }
        assert!(record.block == whole.encode());
    }

    println!("{returned} returned, {refused} refused, {undone} undone at most");
    assert!(returned >= 40 && refused >= 5 && undone >= 40);
}

/// Without its signatures, a block still has to follow every rule when the index is built again. Only
/// a wrong signature is not noticed any more, which is why the store never drops one it did not check.
#[test]
fn a_rebuild_checks_everything_but_the_dropped_signatures() {
    let mut random = 6;
    let mut model = Model::new();
    for parent in 0..TRUNK as usize {
        model.mine(&mut random, parent, 120);
    }
    let mut tip = TRUNK as usize;
    let mut seen = BTreeSet::new();
    let mut good = None;
    while seen.len() < 7 || good.is_none() {
        let i = model.blocks.len();
        assert!(i < 5_000, "only {seen:?}");
        let block = model.mine(&mut random, tip, 120);
        let signatures = model.rules().signatures(&block);
        if model.blocks[i].coins.is_some() {
            if !signatures.is_empty() {
                good = Some((i, block));
            }
            tip = i;
            continue;
        }
        // One fault only. Without its signature check a forged payment would change the coins for the
        // payments after it, so there must be none.
        let why = match model.blocks[i].faults[..] {
            [(Refusal::Forged, 0)] => Refusal::Forged,
            [(why, _)] if why != Refusal::Forged => why,
            _ => continue,
        };
        if signatures.is_empty() || !seen.insert(why) {
            continue;
        }
        let (other, other_id) = twin(&mut model, &mut random, tip);
        let rebuild = |with| model.rebuild(tip, &block, &other, with).unwrap();
        assert_eq!(rebuild(true), other_id, "{why:?}");
        let expected = match why {
            Refusal::Forged => model.blocks[i].id,
            _ => other_id,
        };
        assert_eq!(rebuild(false), expected, "{why:?}");
    }

    let (i, block) = good.unwrap();
    let (id, parent) = (model.blocks[i].id, model.blocks[i].parent);
    let (other, _) = twin(&mut model, &mut random, parent);
    for with_signatures in [true, false] {
        let rebuild = |block: &[u8]| model.rebuild(parent, block, &other, with_signatures);
        assert_eq!(rebuild(&block).unwrap(), id);
        // The receiver of an output, which the header commits to.
        let receiver = block.windows(32).position(|bytes| *bytes == model.owner);
        let mut damaged = block.clone();
        damaged[receiver.unwrap()] ^= 1;
        assert!(rebuild(&damaged).is_err());
        let mut damaged = block.clone();
        damaged[model.rules().signatures(&block)[0] as usize + 5_000] ^= 1;
        assert_eq!(rebuild(&damaged).is_err(), with_signatures);
        // Without proof of work.
        let mut lazy = Block::decode(&block).unwrap();
        let n_bits = lazy.header.n_bits.get();
        while pow_valid(&pow_hash(&sha3, &blake3, &lazy.header), n_bits) {
            lazy.header.nonce[31] += 1;
        }
        let lazy_id = block_id(&sha3, &lazy.header);
        assert!(rebuild(&lazy.encode()).map_or(true, |tip| tip != lazy_id));
    }
}

/// A valid block after `parent`, and its ID.
fn twin(model: &mut Model, random: &mut u64, parent: usize) -> (Vec<u8>, Hash32) {
    loop {
        let block = model.mine(random, parent, 120);
        let known = model.blocks.last().unwrap();
        if known.coins.is_some() {
            return (block, known.id);
        }
    }
}
