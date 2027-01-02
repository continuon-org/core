//! What a wrong bit in the index does, and how it ends. The disk is right in most of these tests: the
//! bit is wrong only in what one read of it gives, as from a fault of the memory or the bus.
//!
//! Expected results come from the archive, which such a fault does not reach: an index that is made
//! from it anew.

mod common;

use common::{open_index, Fault, SimDisk};
use core_types::chainwork::ChainWork;
use core_types::u256::U256;
use core_types::Hash32;
use node::archive::Position;
use node::chain::{Added, Ancestors, BlockLink, ChainRules, ChainStore, Coins, KEEP_UNDO};
use node::error::StoreError;
use node::index::{CoinChanges, IndexChange, IndexContents, MemoryIndex, OutPoint, UtxoIndex};
use node::redb_index::RedbIndex;
use std::collections::BTreeMap;

/// A block is its number and that of its parent, 32 times each, and has 1 work. It makes one coin.
/// Below 100, it also spends that of the block three numbers before it, whose content it knows, as a
/// signature does.
struct Rules;

/// Bytes that are nowhere else in the index.
fn coin(n: u8) -> Vec<u8> {
    [&b"COIN"[..], &[n; 8]].concat()
}

fn outpoint(n: u8) -> OutPoint {
    OutPoint {
        txid: [n; 32],
        vout: 0,
    }
}

fn block(n: u8, parent: u8) -> Vec<u8> {
    [[n; 32], [parent; 32]].concat()
}

impl ChainRules for Rules {
    fn link(&self, block: &[u8]) -> Option<BlockLink> {
        let (id, parent) = block.split_first_chunk()?;
        Some(BlockLink {
            id: *id,
            parent: parent.try_into().ok()?,
            timestamp: 0x7469_6d65,
            n_bits: 1,
        })
    }

    fn chain_work(&self, ancestors: Option<&Ancestors<'_>>, _: &[u8]) -> Option<ChainWork> {
        match ancestors {
            None => Some(ChainWork::ZERO),
            Some(chain) => chain.parent_work().checked_add(&U256::ONE),
        }
    }

    fn outworks(&self, a: &ChainWork, b: &ChainWork) -> bool {
        a > b
    }

    fn connect(&self, block: &[u8], _: u64, coins: &mut Coins<'_>) -> Result<bool, StoreError> {
        let n = block[0];
        if (4..100).contains(&n) {
            let old = n - 3;
            if coins.set(outpoint(old), None)? != Some(coin(old)) {
                return Ok(false);
            }
        }
        coins.set(outpoint(n), Some(coin(n)))?;
        Ok(true)
    }
}

type Store<I> = ChainStore<SimDisk, I, Rules>;

fn open_with<I: UtxoIndex>(disk: &SimDisk, index: I) -> Result<Store<I>, StoreError> {
    let genesis: Hash32 = [0; 32];
    ChainStore::open(disk.clone(), 1 << 20, index, Rules, genesis, &block(0, 0))
}

/// No page cache, as for an index that is much larger than the cache.
fn open(disk: &SimDisk) -> Result<Store<RedbIndex>, StoreError> {
    open_with(disk, open_index(disk, 0)?)
}

/// What the archive gives alone.
fn anew(disk: &SimDisk) -> IndexContents {
    let copy = disk.after_kill(Fault::Never);
    let store = open_with(&copy, MemoryIndex::default()).unwrap();
    store.index().contents().unwrap()
}

/// The next start either finds the damage or has the right index, wherever the bit was wrong and
/// however often it was copied since.
#[test]
fn a_wrong_bit_does_not_survive_a_restart() {
    wrong_bits_do_not_survive(KEEP_UNDO);
}

/// The same when old undo data is dropped, and the other branch is connected from genesis on.
#[test]
fn a_wrong_bit_does_not_survive_without_old_undo_data() {
    wrong_bits_do_not_survive(1);
}

fn wrong_bits_do_not_survive(keep_undo: u64) {
    let id = |n: u8| vec![n; 32];
    // Bytes to look for in the pages, and which byte after their start is wrong.
    let rows = [
        ("the content of a coin", coin(6), 8),
        ("a coin in the undo data", coin(4), 8),
        ("the name of a coin", [id(6), vec![0; 4]].concat(), 31),
        ("the height of a block", block(4, 3), 144),
        ("the position of a block", block(4, 3), 128),
        ("a block's parent", block(4, 3), 40),
    ];
    for (what, bytes, at) in rows {
        let (mut wrong_bits, mut found) = (0, 0);
        for read in 0.. {
            let disk = SimDisk::new(Fault::Never);
            let mut store = open(&disk).unwrap();
            store.set_keep_undo(keep_undo);
            for n in 1..=6 {
                store.add_block(&block(n, n - 1)).unwrap();
            }
            disk.flip_in_read(&bytes, at, read);
            // Goes on, then changes to another branch, which starts at block 6.
            for (n, parent) in [(7, 6), (8, 7), (107, 6), (108, 107), (109, 108)] {
                let _ = store.add_block(&block(n, parent));
            }
            drop(store);
            if disk.has_flip() {
                break;
            }
            wrong_bits += 1;
            match open(&disk) {
                Ok(store) => {
                    let mut contents = store.index().contents().unwrap();
                    let mut expected = anew(&disk);
                    if keep_undo < KEEP_UNDO {
                        contents.undo.clear();
                        expected.undo.clear();
                    }
                    assert_eq!(contents, expected, "{what}, read {read}");
                }
                Err(StoreError::IndexCorrupt(_)) => found += 1,
                Err(e) => panic!("{what}, read {read}: {e}"),
            }
        }
        println!("{what}: {wrong_bits} wrong bits, {found} of them found at the start");
        assert!(wrong_bits > 0, "{what}");
    }
}

/// While the node runs, a coin with a wrong bit is an error of this computer. It says nothing about the
/// block that spends the coin.
#[test]
fn a_wrong_coin_is_no_verdict_on_a_block() {
    let disk = SimDisk::new(Fault::Never);
    let mut store = open(&disk).unwrap();
    for n in 1..=5 {
        store.add_block(&block(n, n - 1)).unwrap();
    }
    disk.flip_in_read(&coin(3), 8, 0);
    let added = store.add_block(&block(6, 5));
    assert!(
        matches!(added, Err(StoreError::IndexCorrupt(_))),
        "{added:?}"
    );
    // Nobody knows what else is wrong.
    let again = store.add_block(&block(6, 5));
    assert!(matches!(again, Err(StoreError::NeedsReopen)), "{again:?}");
    drop(store);
    // The disk was right.
    let mut store = open(&disk).unwrap();
    assert_eq!(store.add_block(&block(6, 5)).unwrap(), Added::Active);
    assert_eq!(store.index().contents().unwrap(), anew(&disk));
}

/// The bit was wrong before the index got the coin, so no checksum can tell. The node refuses a good
/// block, and has to say so for as long as that block's chain is the better one.
#[test]
fn a_refused_chain_with_more_work_is_known() {
    let disk = SimDisk::new(Fault::Never);
    let mut store = open(&disk).unwrap();
    for n in 1..=5 {
        store.add_block(&block(n, n - 1)).unwrap();
    }
    assert_eq!(store.refused().unwrap(), None);
    drop(store);

    let mut index = open_index(&disk, 0).unwrap();
    let wrong = CoinChanges::from([(outpoint(3), Some(coin(33)))]);
    let change = IndexChange {
        state: index.state().unwrap().unwrap(),
        new_blocks: &[],
        shared: 6,
        connected: &[],
        coins: &wrong,
        undo: &BTreeMap::new(),
        undo_from: Position::START,
    };
    index.commit(change).unwrap();
    drop(index);

    let mut store = open(&disk).unwrap();
    assert_eq!(store.add_block(&block(6, 5)).unwrap(), Added::Invalid);
    assert_eq!(store.refused().unwrap(), Some([6; 32]));
    // Its chain goes on, and the first refused block is the one to name.
    assert_eq!(store.add_block(&block(7, 6)).unwrap(), Added::Invalid);
    assert_eq!(store.refused().unwrap(), Some([6; 32]));
    // It is checked again after a restart.
    drop(store);
    let mut store = open(&disk).unwrap();
    assert_eq!(
        (store.height(), store.refused().unwrap()),
        (5, Some([6; 32]))
    );

    // Another chain reaches the same work, so nothing is better than the active one any more. This is
    // also how it ends if the refused block was bad.
    assert_eq!(store.add_block(&block(106, 5)).unwrap(), Added::Active);
    assert_eq!(store.refused().unwrap(), None);
    drop(store);
    // Without the index, the blocks are good.
    let store = open_with(&disk, MemoryIndex::default()).unwrap();
    assert_eq!((store.tip(), store.refused().unwrap()), ([6; 32], None));
}

/// Dropping signatures reads the index too. A wrong bit there stops the store like any other. If it
/// went on, it would build the next blocks on an index of which it knows that something is wrong.
#[test]
fn a_wrong_bit_while_signatures_go() {
    let mut found = 0;
    for n in 0.. {
        let disk = SimDisk::new(Fault::Never);
        // One block in each file.
        let index = open_index(&disk, 0).unwrap();
        let genesis = block(0, 0);
        let mut store =
            ChainStore::open(disk.clone(), 100, index, Rules, [0; 32], &genesis).unwrap();
        for n in 1..=5 {
            store.add_block(&block(n, n - 1)).unwrap();
        }
        disk.flip_in_read(&[3; 32], 40, n);
        let dropped = store.drop_signatures(2);
        if disk.has_flip() {
            break;
        }
        let added = store.add_block(&block(6, 5));
        if let Err(e) = dropped {
            found += 1;
            assert!(matches!(e, StoreError::IndexCorrupt(_)), "{n}: {e:?}");
            assert!(
                matches!(added, Err(StoreError::NeedsReopen)),
                "{n}: {added:?}"
            );
        }
    }
    assert!(found > 0);
}

/// A bad block can come long before the node looks at it. All blocks on it are refused at once then,
/// and the one with the most work decides how long the node says so.
#[test]
fn the_refused_chain_with_the_most_work_counts() {
    let disk = SimDisk::new(Fault::Never);
    let mut store = open(&disk).unwrap();
    for n in 1..=5 {
        store.add_block(&block(n, n - 1)).unwrap();
    }
    // Blocks 50 and 60 spend coins that nobody has. The first chain gets 4, 5 and 6 work, and the
    // second one 5 and 6.
    for (n, parent, expected) in [
        (50, 3, Added::SideBranch),
        (101, 50, Added::SideBranch),
        (102, 101, Added::Invalid),
        (60, 4, Added::SideBranch),
        (103, 60, Added::Invalid),
    ] {
        assert_eq!(store.add_block(&block(n, parent)).unwrap(), expected, "{n}");
    }
    assert_eq!(
        (store.height(), store.refused().unwrap()),
        (5, Some([50; 32]))
    );
    assert_eq!(store.add_block(&block(106, 5)).unwrap(), Added::Active);
    assert_eq!(store.refused().unwrap(), None);
}
