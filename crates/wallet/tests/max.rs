// Synthetic test fixture for ordinary wallet operation; no network or real coins.
mod support;
use core_types::codec::{OutPoint, SchemeId, TxOut};
use support::{regtest_wallet, spendable};
use wallet::{
    file::Wallet,
    keys::{Branch, KeyPath, Network},
    pay::{pay, Fee, MIN_OUTPUT},
    scan::{Coin, Found, Unused},
    text::Address,
};

fn fixture(amounts: &[u64], owner: Option<&Wallet>) -> Found {
    Found {
        height: 1000,
        unused: Unused::default(),
        coins: amounts
            .iter()
            .enumerate()
            .map(|(i, &a)| {
                let path = KeyPath {
                    scheme: SchemeId::Sha2_128s,
                    branch: Branch::Receive,
                    index: i as u32,
                };
                Coin {
                    at: OutPoint {
                        txid: [i as u8; 32],
                        vout: 0,
                    },
                    output: spendable(a, owner.map_or([0; 32], |w| w.key(&path).locking_digest())),
                    path,
                    height: 1000,
                    is_coinbase: i % 4 == 3,
                }
            })
            .collect(),
    }
}
fn fee(n: u64, rate: u64) -> u64 {
    (528 + n * 7930).saturating_mul(rate).div_ceil(1000)
}
fn amount(sum: u64, n: u64, rate: u64) -> u64 {
    sum.saturating_sub(fee(n, rate))
}
fn oracle(f: &Found, rate: u64) -> u64 {
    (1..1usize << f.coins.len())
        .filter_map(|mask| {
            let selected: Vec<_> = f
                .coins
                .iter()
                .enumerate()
                .filter(|(i, _)| mask >> i & 1 != 0)
                .map(|(_, c)| c)
                .collect();
            if selected.iter().any(|c| !c.spendable_at(f.height + 1)) {
                return None;
            }
            let n = selected.len() as u64;
            Some(amount(
                selected.iter().map(|c| c.output.amount.get()).sum(),
                n,
                rate,
            ))
        })
        .max()
        .unwrap_or(0)
}
fn prefixes(f: &Found, rate: u64) -> u64 {
    let mut amounts: Vec<_> = f
        .coins
        .iter()
        .filter(|c| c.spendable_at(f.height + 1))
        .map(|c| c.output.amount.get())
        .collect();
    amounts.sort_unstable_by(|a, b| b.cmp(a));
    let mut sum = 0;
    amounts
        .iter()
        .take(33)
        .enumerate()
        .map(|(i, a)| {
            sum += a;
            amount(sum, (i + 1) as u64, rate)
        })
        .max()
        .unwrap_or(0)
}

#[test]
fn exhaustive_sweep() {
    let wallet = regtest_wallet([5; 32]);
    let dest = Address {
        network: Network::Regtest,
        locking_digest: [9; 32],
    };
    let mut valid = 0;
    let amounts = [7930, 8000, 16000, 50000];
    for i in 0..256usize {
        let coins: Vec<_> = (0..4).map(|j| amounts[(i >> (2 * j)) & 3]).collect();
        let f = fixture(&coins, None);
        for rate in [1000, 1700, 5000] {
            let a = oracle(&f, rate);
            assert_eq!(prefixes(&f, rate), a);
            if a < MIN_OUTPUT {
                assert!(pay(
                    &wallet,
                    &f,
                    &dest,
                    MIN_OUTPUT,
                    Fee::Rate(rate),
                    SchemeId::Sha2_128s,
                    None
                )
                .is_err());
            } else {
                valid += 1;
                let req = pay(
                    &wallet,
                    &f,
                    &dest,
                    a,
                    Fee::Rate(rate),
                    SchemeId::Sha2_128s,
                    None,
                )
                .unwrap();
                assert_eq!(req.spend.outputs.as_slice().len(), 1);
                assert!(req.change.as_slice().is_empty());
                assert!(pay(
                    &wallet,
                    &f,
                    &dest,
                    a + 1,
                    Fee::Rate(rate),
                    SchemeId::Sha2_128s,
                    None
                )
                .is_err());
                let sum: u64 = req
                    .sources
                    .as_slice()
                    .iter()
                    .map(|c| c.spent.amount.get())
                    .sum();
                assert_eq!(sum - a, fee(req.sources.as_slice().len() as u64, rate));
            }
        }
    }
    println!("768 cases, {valid} positive relayable maxima");
}

#[test]
fn sign_maximum() {
    let wallet = regtest_wallet([5; 32]);
    let dest = Address {
        network: Network::Regtest,
        locking_digest: [9; 32],
    };
    let f = fixture(&[50000, 7930, 8000, 500000], Some(&wallet));
    let a = oracle(&f, 1000);
    let req = pay(
        &wallet,
        &f,
        &dest,
        a,
        Fee::Rate(1000),
        SchemeId::Sha2_128s,
        None,
    )
    .unwrap();
    let review = req.review(&wallet).unwrap();
    assert_eq!(
        review.fee_atoms(),
        fee(req.sources.as_slice().len() as u64, 1000)
    );
    let tx = review.sign().unwrap();
    assert_eq!(tx.witness().as_slice().len(), req.sources.as_slice().len());
    match &req.spend.outputs.as_slice()[0] {
        TxOut::Spendable(out) => assert_eq!(out.amount.get(), a),
        _ => panic!("expected payment"),
    };
    println!(
        "reviewed and signed {a} atoms; inputs {}",
        tx.witness().as_slice().len()
    );
}

#[test]
fn capped_input_count() {
    let wallet = regtest_wallet([5; 32]);
    let dest = Address {
        network: Network::Regtest,
        locking_digest: [9; 32],
    };
    let f = fixture(&[50000; 48], None); // 36 mature outputs and 12 immature coinbase outputs
    let a = prefixes(&f, 1000);
    assert_eq!(a, 33 * 50000 - fee(33, 1000));
    let req = pay(
        &wallet,
        &f,
        &dest,
        a,
        Fee::Rate(1000),
        SchemeId::Sha2_128s,
        None,
    )
    .unwrap();
    assert_eq!(req.sources.as_slice().len(), 33);
    assert!(pay(
        &wallet,
        &f,
        &dest,
        a + 1,
        Fee::Rate(1000),
        SchemeId::Sha2_128s,
        None
    )
    .is_err());
}
