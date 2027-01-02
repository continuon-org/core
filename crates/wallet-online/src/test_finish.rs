use super::*;
use core_types::codec::{block_id, Block, BoundedVec, OutPoint, SchemeId, TxOut, SIGNATURE_BYTES};
use serde::{Deserialize, Serialize};
use std::fs::{File, OpenOptions};
use std::path::Path;
use wallet::keys::{Network, Seed};
use wallet::request::Outcome;

#[derive(Serialize, Deserialize, PartialEq, Eq, Clone)]
#[serde(deny_unknown_fields)]
struct Plan {
    genesis: Hex<Hash32>,
    sender: Hex<Hash32>,
    recipient: String,
    total: u64,
    test: u64,
    fee: u64,
    start: u64,
    nonce: Hex<Hash32>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Challenge {
    plan: Plan,
    tx: Hex<Hash32>,
    height: u64,
    block: Hex<Hash32>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Proof {
    pubkey: Hex<Hash32>,
    signature: String,
    scheme: u8,
}
fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}
fn file(dir: &str, name: &str) -> String {
    Path::new(dir).join(name).to_string_lossy().into_owned()
}
fn load<T: serde::de::DeserializeOwned>(path: &str) -> Result<T> {
    serde_json::from_str(&read_file(path, 500_000)?).map_err(err)
}
fn save<T: Serialize>(path: &str, v: &T) -> Result<()> {
    let data = serde_json::to_vec(v).map_err(err)?;
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut opts, 0o600);
    let mut f = opts.open(path).map_err(err)?;
    f.write_all(&data)
        .and_then(|()| f.sync_all())
        .map_err(err)?;
    #[cfg(unix)]
    File::open(
        Path::new(path)
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new(".")),
    )
    .and_then(|d| d.sync_all())
    .map_err(err)?;
    Ok(())
}
fn sender(w: &Wallet) -> Hash32 {
    w.key(&KeyPath {
        scheme: SchemeId::Shake128s,
        branch: Branch::Receive,
        index: 0,
    })
    .locking_digest()
}
fn network(n: SocketAddr, w: &Wallet) -> Result<()> {
    #[derive(Deserialize)]
    struct Spec {
        network: String,
        genesis_id: Hex<Hash32>,
    }
    let s: Spec = call(n, "getchainspec", json!({})).map_err(err)?;
    if w.network != Network::Regtest || s.network != "regtest" || s.genesis_id.0 != w.genesis_id {
        return Err("regtest only; wallet and node must agree".into());
    }
    Ok(())
}
impl Plan {
    fn check(&self, w: &Wallet, source: bool) -> Result<Address> {
        let to = Address::parse_for(Network::Regtest, &self.recipient).map_err(err)?;
        if self.genesis.0 != w.genesis_id
            || w.network != Network::Regtest
            || (source && self.sender.0 != sender(w))
            || self.test < wallet::pay::MIN_OUTPUT
            || self
                .total
                .checked_sub(self.test)
                .is_none_or(|x| x < wallet::pay::MIN_OUTPUT)
            || self.fee < 20_000
            || self
                .total
                .checked_add(self.fee.checked_mul(2).ok_or("fee overflow")?)
                .is_none()
        {
            return Err("invalid plan".into());
        }
        Ok(to)
    }
}
impl Challenge {
    fn digest(&self, w: &Wallet) -> Result<Hash32> {
        let to = self.plan.check(w, false)?;
        let p = &self.plan;
        let mut b = b"est & Finish/CLI/v1/regtest/control-only".to_vec();
        b.extend_from_slice(&p.genesis.0);
        b.extend_from_slice(&p.sender.0);
        b.extend_from_slice(&to.locking_digest);
        b.extend_from_slice(&p.nonce.0);
        b.extend_from_slice(&self.tx.0);
        b.extend_from_slice(&self.block.0);
        for v in [p.total, p.test, p.fee, p.start, self.height] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        Ok(tagged_sha3(b'T', &b))
    }
}
fn ask(input: &mut dyn BufRead, output: &mut dyn Write, expected: &str) -> Result<()> {
    print(output, &format!("Type {expected}: "))?;
    output.flush().map_err(err)?;
    let mut line = String::new();
    input.read_line(&mut line).map_err(err)?;
    if line.trim() != expected {
        return Err("stopped".into());
    }
    Ok(())
}
fn payment(n: SocketAddr, h: u64, id: Hash32) -> Result<(Hash32, Transaction)> {
    let at: Option<BlockAt> = call(n, "getblock", json!({"height":h})).map_err(err)?;
    let block =
        Block::decode(&at.ok_or("missing active block")?.block.0).map_err(|_| "block decode")?;
    let tx = block
        .txs
        .as_slice()
        .iter()
        .find(|t| txid(&tagged_sha3, t.base()) == id)
        .ok_or("test not in active block")?;
    Ok((block_id(&tagged_sha3, &block.header), tx.clone()))
}
fn check_paid(t: &Transaction, to: Address, amount: u64) -> Result<()> {
    let BaseTx::Spend(s) = t.base() else {
        return Err("not a payment".into());
    };
    if s.outputs.as_slice().iter().filter(|o|matches!(o,TxOut::Spendable(x) if x.locking_digest==to.locking_digest&&x.amount.get()==amount)).count()!=1{return Err("exact tested payment missing".into())}
    Ok(())
}
fn valid_challenge(n: SocketAddr, w: &Wallet, c: &Challenge) -> Result<Transaction> {
    let (b, t) = payment(n, c.height, c.tx.0)?;
    if b != c.block.0 {
        return Err("test inclusion changed".into());
    }
    check_paid(&t, c.plan.check(w, false)?, c.plan.test)?;
    Ok(t)
}
fn prepare(
    w: &Wallet,
    found: &Found,
    p: &Plan,
    parent: Option<OutPoint>,
) -> Result<wallet::request::Reviewed> {
    let to = p.check(w, true)?;
    let amount = if parent.is_some() {
        p.total - p.test
    } else {
        p.test
    };
    let mut req = pay(
        w,
        found,
        &to,
        amount,
        Fee::Atoms(p.fee),
        SchemeId::Shake128s,
        None,
    )
    .map_err(err)?;
    if let Some(parent) = parent {
        let [i] = req.spend.inputs.as_slice() else {
            return Err("need exclusively the test change".into());
        };
        if i.prevout != parent {
            return Err("wrong change".into());
        }
        let mut i = *i;
        i.min_input_age_blocks = 1;
        req.spend.inputs = BoundedVec::new(vec![i]).map_err(|_| "input count")?;
    }
    let r = req.review(w).map_err(err)?;
    let outs = r.outcomes();
    if outs.len() != 2
        || outs
            .iter()
            .filter(|o| matches!(o,Outcome::Pays{to:t,atoms} if *t==to&&*atoms==amount))
            .count()
            != 1
        || outs
            .iter()
            .filter(|o| matches!(o,Outcome::Change{atoms,..} if *atoms>=wallet::pay::MIN_OUTPUT))
            .count()
            != 1
        || r.fee_atoms() != p.fee
    {
        return Err("need exact payment, fee and owned change".into());
    }
    if parent.is_none() && r.outcomes().iter().all(|o|!matches!(o,Outcome::Change{atoms,..} if *atoms>=(p.total-p.test).saturating_add(p.fee).saturating_add(wallet::pay::MIN_OUTPUT))){return Err("test must leave enough owned change for completion".into())}
    Ok(r)
}
pub(super) fn run(
    n: SocketAddr,
    cmd: &str,
    args: &mut Args,
    input: &mut dyn BufRead,
    out: &mut dyn Write,
) -> Result<()> {
    match cmd {
        "test-start" => {
            let [w, to, total, test, fee, dir] = args.files([
                "sender wallet",
                "recipient address",
                "total",
                "test",
                "fee each",
                "new session directory",
            ])?;
            let wallet = read_wallet(&w)?;
            network(n, &wallet)?;
            let atoms = |s: &str| atoms_from_text(s).ok_or("bad amount");
            let found = find(n, GAP, &w, &wallet, None)?;
            let p = Plan {
                genesis: Hex(wallet.genesis_id),
                sender: Hex(sender(&wallet)),
                recipient: to,
                total: atoms(&total)?,
                test: atoms(&test)?,
                fee: atoms(&fee)?,
                start: found.height,
                nonce: Hex(*Seed::random().map_err(err)?.as_bytes()),
            };
            p.check(&wallet, true)?;
            let reviewed = prepare(&wallet, &found, &p, None)?;
            print(out,&format!("REGTEST ONLY. Total {}, test {}, remaining {}, fee each {}. No automatic finish.\n",coins_text(p.total),coins_text(p.test),coins_text(p.total-p.test),coins_text(p.fee)))?;
            std::fs::create_dir(&dir).map_err(err)?;
            save(&file(&dir, "plan"), &p)?;
            let path = file(&dir, "test.tx");
            sign_reviewed(&wallet, reviewed, &path, false, input, out)?;
            submit_file(n, &path, None, out)
        }
        "test-challenge" => {
            let [w, dir] = args.files(["sender wallet", "session directory"])?;
            let wallet = read_wallet(&w)?;
            network(n, &wallet)?;
            let p: Plan = load(&file(&dir, "plan"))?;
            p.check(&wallet, true)?;
            let tx = Payment::read(&file(&dir, "test.tx"))?;
            let tip: Info = call(n, "getchaininfo", json!({})).map_err(err)?;
            let start = p.start.checked_add(1).ok_or("invalid height")?;
            let (height, block, actual) = (start..=tip.height)
                .take(10_000)
                .find_map(|h| payment(n, h, tx.txid).ok().map(|(b, t)| (h, b, t)))
                .ok_or("test not found; wait; never start a fresh payment automatically")?;
            check_paid(&actual, p.check(&wallet, true)?, p.test)?;
            let c = Challenge {
                plan: p,
                tx: Hex(tx.txid),
                height,
                block: Hex(block),
            };
            save(&file(&dir, "challenge"), &c)?;
            print(out, "Share ONLY challenge with receiver.\n")
        }
        "test-prove" => {
            let [w, challenge, proof] =
                args.files(["receiver wallet", "challenge file", "new proof file"])?;
            let wallet = read_wallet(&w)?;
            network(n, &wallet)?;
            let c: Challenge = load(&challenge)?;
            let to = c.plan.check(&wallet, false)?;
            valid_challenge(n, &wallet, &c)?;
            let found = find(n, GAP, &w, &wallet, None)?;
            let coin = found
                .coins
                .iter()
                .find(|x| {
                    x.at.txid == c.tx.0
                        && x.output.locking_digest == to.locking_digest
                        && x.output.amount.get() == c.plan.test
                        && x.height == c.height
                })
                .ok_or("test not found by receiver wallet")?;
            let key = wallet.key(&coin.path);
            if key.locking_digest() != to.locking_digest {
                return Err("not receiver key".into());
            }
            print(out,&format!("REGTEST: received {} at {}. This proves current key control only, not identity or future receipt.\n",coins_text(c.plan.test),to))?;
            ask(input, out, "PROVE")?;
            valid_challenge(n, &wallet, &c)?;
            let sig = key
                .sign(&c.digest(&wallet)?)
                .ok_or("proof signing failed")?;
            save(
                &proof,
                &Proof {
                    pubkey: Hex(key.public()),
                    signature: to_hex(&*sig),
                    scheme: key.scheme().byte(),
                },
            )?;
            print(out, "Send ONLY proof back to sender.\n")
        }
        "test-finish" => {
            let [w, dir] = args.files(["sender wallet", "session directory"])?;
            let wallet = read_wallet(&w)?;
            network(n, &wallet)?;
            let path = file(&dir, "finish.tx");
            if Path::new(&path).exists() {
                return Err("signed finish already exists; reconcile or submit exact signed file; never sign another".into());
            }
            let p: Plan = load(&file(&dir, "plan"))?;
            let to = p.check(&wallet, true)?;
            let c: Challenge = load(&file(&dir, "challenge"))?;
            let proof: Proof = load(&file(&dir, "proof"))?;
            let original = Payment::read(&file(&dir, "test.tx"))?;
            if c.plan != p || c.tx.0 != original.txid {
                return Err("challenge differs from local plan".into());
            }
            let scheme = match proof.scheme {
                1 => SchemeId::Sha2_128s,
                2 => SchemeId::Shake128s,
                _ => return Err("bad scheme".into()),
            };
            let sig: [u8; SIGNATURE_BYTES] = from_hex(&proof.signature)
                .ok_or("bad proof")?
                .try_into()
                .map_err(|_| "bad signature length")?;
            if single_sig_locking_digest(&tagged_sha3, scheme, &proof.pubkey.0) != to.locking_digest
                || !wallet::keys::verify_control(scheme, &proof.pubkey.0, &c.digest(&wallet)?, &sig)
            {
                return Err("proof refused".into());
            }
            let active = valid_challenge(n, &wallet, &c)?;
            let BaseTx::Spend(spend) = active.base() else {
                return Err("not payment".into());
            };
            let [a, b] = spend.outputs.as_slice() else {
                return Err("expected one payment and change".into());
            };
            let index = if matches!(a,TxOut::Spendable(x) if x.locking_digest==to.locking_digest&&x.amount.get()==p.test)
            {
                1
            } else if matches!(b,TxOut::Spendable(x) if x.locking_digest==to.locking_digest&&x.amount.get()==p.test)
            {
                0
            } else {
                return Err("test missing".into());
            };
            let parent = OutPoint {
                txid: c.tx.0,
                vout: index,
            };
            let mut funds = find(n, GAP, &w, &wallet, None)?;
            funds.coins.retain(|x| x.at == parent);
            let reviewed = prepare(&wallet, &funds, &p, Some(parent))?;
            let path = file(&dir, "finish.tx");
            if Path::new(&path).exists() {
                return Err("signed finish already exists; reconcile or submit exact signed file; never sign another".into());
            }
            print(
                out,
                "Receiver control checked. Not identity or exchange credit.\n",
            )?;
            print(out, &wallet::cli::describe(&wallet, &reviewed))?;
            ask(
                input,
                out,
                &format!("FINISH {}", coins_text(p.total - p.test)),
            )?;
            network(n, &wallet)?;
            valid_challenge(n, &wallet, &c)?;
            sign_reviewed(&wallet, reviewed, &path, true, input, out)?;
            submit_file(n, &path, None, out)
        }
        _ => Err("unknown test command".into()),
    }
}
