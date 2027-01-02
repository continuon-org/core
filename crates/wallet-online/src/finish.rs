//! One local regtest session. See docs/test-finish.md and models/FinishOrder.lean.
use super::*;
use core_types::codec::{block_id, Block, BoundedVec, SchemeId, TxOut};
use serde::{de::DeserializeOwned, Serialize};
use std::io::Read;
use std::path::Path;
use wallet::cli::{create_file, describe};
use wallet::keys::{receipt_nonce, verifies_receipt, Network};
use wallet::pay::MIN_OUTPUT;

#[derive(Deserialize)]
struct Chain {
    network: String,
    genesis_id: Hex<Hash32>,
}

#[derive(Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Plan {
    genesis: Hash32,
    recipient: Hash32,
    total: u64,
    test: u64,
    fee: u64,
    parent: Hash32,
    change: u32,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Challenge {
    plan: Plan,
    nonce: Hash32,
    height: u64,
    block: Hash32,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    public: Hash32,
    signature: String,
}

fn load<T: DeserializeOwned>(file: &str) -> Result<T> {
    serde_json::from_str(&read_file(file, 32_768)?).map_err(|_| format!("Invalid file {file}"))
}

fn store(file: &str, value: &impl Serialize) -> Result<()> {
    create_file(file, &serde_json::to_vec(value).map_err(|e| e.to_string())?)
}

impl Plan {
    fn address(&self) -> Address {
        Address {
            network: Network::Regtest,
            locking_digest: self.recipient,
        }
    }

    fn remainder(&self) -> Result<u64> {
        self.total
            .checked_sub(self.test)
            .filter(|n| *n >= MIN_OUTPUT && self.test >= MIN_OUTPUT)
            .ok_or_else(|| "Both payments must be large enough to relay".into())
    }

    fn check_parent(&self, node: SocketAddr, height: u64) -> Result<Hash32> {
        let bytes = blocks(node)?(height)?.ok_or("Test block missing")?;
        let block = Block::decode(&bytes).map_err(|_| "Invalid test block")?;
        let tx = block
            .txs
            .as_slice()
            .iter()
            .find(|tx| txid(&tagged_sha3, tx.base()) == self.parent)
            .ok_or("Test payment missing")?;
        let BaseTx::Spend(spend) = tx.base() else {
            return Err("Expected a payment".into());
        };
        let outputs = spend.outputs.as_slice();
        if self.change > 1
            || outputs.len() != 2
            || !matches!(
                &outputs[1 - self.change as usize], TxOut::Spendable(o)
                    if o.locking_digest == self.recipient && o.amount.get() == self.test
            )
        {
            return Err("Test payment does not match the plan".into());
        }
        Ok(block_id(&tagged_sha3, &block.header))
    }
}

impl Challenge {
    fn message(&self) -> Result<Hash32> {
        let mut bytes = b"Continuon/regtest/TestFinish/receipt/v1\0".to_vec();
        serde_json::to_writer(&mut bytes, self).map_err(|e| e.to_string())?;
        Ok(tagged_sha3(0xff, &bytes))
    }

    fn current(&self, node: SocketAddr, wallet: &Wallet) -> Result<()> {
        if self.plan.genesis != wallet.genesis_id
            || self.plan.check_parent(node, self.height)? != self.block
        {
            return Err("The challenged test block changed. Stop and reconcile.".into());
        }
        Ok(())
    }
}

struct Operator<'a> {
    node: SocketAddr,
    path: String,
    wallet: Wallet,
    input: &'a mut dyn BufRead,
    output: &'a mut dyn Write,
}

impl Operator<'_> {
    fn scan(&self) -> Result<Found> {
        find(self.node, GAP, &self.path, &self.wallet, None)
    }

    fn confirm(&mut self, phrase: &str) -> Result<()> {
        print(self.output, &format!("Type {phrase} to continue: "))?;
        self.output.flush().map_err(|e| e.to_string())?;
        let mut answer = String::new();
        self.input
            .take(100)
            .read_line(&mut answer)
            .map_err(|e| e.to_string())?;
        if answer.trim() != phrase {
            return Err("Stopped before signing".into());
        }
        Ok(())
    }

    fn broadcast(&mut self, file: &str) -> Result<()> {
        // Ordinary submit can suggest replacing a payment. This session must
        // only retry the original file, even if the node refused it.
        submit_file(self.node, file, None, self.output).map_err(|_| format!(
            "Uncertain payment. Preserve this session. Retry only with submit {file}. Never sign again."
        ))
    }

    fn start(&mut self, dir: &str, to: &str, total: u64, test: u64, fee: u64) -> Result<()> {
        let address = Address::parse_for(Network::Regtest, to).map_err(|e| e.to_string())?;
        let amount = total.checked_sub(test).ok_or("Test exceeds total")?;
        if amount < MIN_OUTPUT || test < MIN_OUTPUT || fee < 16 + 7_930 + 2 * 512 {
            return Err("Amounts or fee below minimum for the two payments".into());
        }
        let required = total
            .checked_add(fee)
            .and_then(|v| v.checked_add(fee))
            .ok_or("Total overflow")?;
        // Select a single mature funding coin, with no implicit excess fee.
        let mut found = self.scan()?;
        found.coins.retain(|coin| {
            let value = coin.output.amount.get();
            value == required || value.saturating_sub(required) >= MIN_OUTPUT
        });
        let request = pay(
            &self.wallet,
            &found,
            &address,
            test,
            Fee::Atoms(fee),
            SchemeId::Shake128s,
            None,
        )
        .map_err(|e| e.to_string())?;
        let [change] = request.change.as_slice() else {
            return Err("Test needs change".into());
        };
        let review = request.review(&self.wallet).map_err(|e| e.to_string())?;
        if review.fee_atoms() != fee || review.total_input_atoms() < required {
            return Err("Insufficient change for finish".into());
        }
        let plan = Plan {
            genesis: self.wallet.genesis_id,
            recipient: address.locking_digest,
            total,
            test,
            fee,
            parent: txid(&tagged_sha3, &BaseTx::Spend(review.spend().clone())),
            change: change.vout,
        };
        std::fs::create_dir(dir).map_err(|e| format!("Need a new directory: {e}"))?;
        store(&format!("{dir}/plan"), &plan)?;
        print(
            self.output,
            &format!(
                "Regtest total {}. Later payment {}. Fee per payment {}.\n",
                coins_text(total),
                coins_text(amount),
                coins_text(fee)
            ),
        )?;
        let file = format!("{dir}/test.tx");
        sign_reviewed(&self.wallet, review, &file, false, self.input, self.output)?;
        self.broadcast(&file)
    }

    fn challenge(&self, dir: &str) -> Result<()> {
        let plan: Plan = load(&format!("{dir}/plan"))?;
        let test = Payment::read(&format!("{dir}/test.tx"))?;
        if test.txid != plan.parent || plan.genesis != self.wallet.genesis_id {
            return Err("Wrong plan or network".into());
        }
        let height = self
            .scan()?
            .coins
            .iter()
            .find(|c| c.at.txid == plan.parent && c.at.vout == plan.change)
            .ok_or("Wait for the test change to be available")?
            .height;
        let block = plan.check_parent(self.node, height)?;
        let nonce = receipt_nonce().map_err(|e| e.to_string())?;
        store(
            &format!("{dir}/challenge"),
            &Challenge {
                plan,
                height,
                block,
                nonce,
            },
        )
    }

    fn prove(&mut self, file: &str, out: &str) -> Result<()> {
        let c: Challenge = load(file)?;
        c.current(self.node, &self.wallet)?;
        let p = &c.plan;
        let coins = self.scan()?;
        let coin = coins
            .coins
            .iter()
            .find(|coin| {
                coin.at.txid == p.parent
                    && coin.at.vout != p.change
                    && coin.height == c.height
                    && coin.output.locking_digest == p.recipient
            })
            .ok_or("This wallet has no matching test coin")?;
        print(
            self.output,
            &format!(
                "Received {} at {} in block {}. Test {}. Proposed remainder {}.\n",
                coins_text(p.test),
                p.address(),
                c.height,
                to_hex(&p.parent),
                coins_text(p.remainder()?)
            ),
        )?;
        self.confirm("PROVE")?;
        c.current(self.node, &self.wallet)?;
        let key = self.wallet.key(&coin.path);
        let sig = key.sign(&c.message()?).ok_or("Could not sign receipt")?;
        store(
            out,
            &Receipt {
                public: key.public(),
                signature: to_hex(sig.as_slice()),
            },
        )
    }

    fn finish(&mut self, dir: &str) -> Result<()> {
        let lock = format!("{dir}/reserved");
        let file = format!("{dir}/finish.tx");
        if Path::new(&lock).exists() || Path::new(&file).exists() {
            return Err("Finish already reserved. Stop. Only the original saved transaction may be submitted.".into());
        }
        let c: Challenge = load(&format!("{dir}/challenge"))?;
        let p = &c.plan;
        let receipt: Receipt = load(&format!("{dir}/receipt"))?;
        let sig = from_hex(&receipt.signature).ok_or("Invalid signature encoding")?;
        if *p != load::<Plan>(&format!("{dir}/plan"))?
            || p.parent != Payment::read(&format!("{dir}/test.tx"))?.txid
            || !verifies_receipt(p.recipient, &receipt.public, &c.message()?, &sig)
        {
            return Err("Receipt or plan mismatch".into());
        }
        c.current(self.node, &self.wallet)?;
        let mut funds = self.scan()?;
        funds.coins.retain(|coin| {
            coin.at.txid == p.parent
                && coin.at.vout == p.change
                && coin.height == c.height
                && coin.path.branch == Branch::Change
        });
        let rest = p.remainder()?;
        let mut req = pay(
            &self.wallet,
            &funds,
            &p.address(),
            rest,
            Fee::Atoms(p.fee),
            SchemeId::Shake128s,
            None,
        )
        .map_err(|e| e.to_string())?;
        let [input] = req.spend.inputs.as_slice() else {
            return Err("Expected exactly the test change".into());
        };
        let mut aged = *input;
        aged.min_input_age_blocks = 1;
        req.spend.inputs = BoundedVec::new(vec![aged]).map_err(|_| "Bad finish input")?;
        let review = req.review(&self.wallet).map_err(|e| e.to_string())?;
        if review.fee_atoms() != p.fee {
            return Err("Unexpected fee".into());
        }
        print(
            self.output,
            &format!(
                "Test {} in block {}. Total {}. Receipt verified.\n{}",
                coins_text(p.test),
                c.height,
                coins_text(p.total),
                describe(&self.wallet, &review)
            ),
        )?;
        self.confirm(&format!("FINISH {}", coins_text(rest)))?;
        c.current(self.node, &self.wallet)?;
        create_file(&lock, b"One attempt only. Preserve this file.\n")?;
        sign_reviewed(&self.wallet, review, &file, true, self.input, self.output)?;
        self.broadcast(&file)
    }
}

pub(super) fn run(
    node: SocketAddr,
    cmd: &str,
    args: &mut Args,
    input: &mut dyn BufRead,
    output: &mut dyn Write,
) -> Result<()> {
    let (path, action) = match cmd {
        "test-start" => {
            let [path, to, total, test, fee, dir] =
                args.files(["wallet", "address", "total", "test", "fee", "new directory"])?;
            let amount = |s: &str| atoms_from_text(s).ok_or("Invalid amount");
            (
                path,
                Action::Start(dir, to, amount(&total)?, amount(&test)?, amount(&fee)?),
            )
        }
        "test-prove" => {
            let [path, c, r] = args.files(["wallet", "challenge", "new receipt"])?;
            (path, Action::Prove(c, r))
        }
        _ => {
            let [path, dir] = args.files(["wallet", "directory"])?;
            (
                path,
                if cmd == "test-challenge" {
                    Action::Challenge(dir)
                } else {
                    Action::Finish(dir)
                },
            )
        }
    };
    let wallet = read_wallet(&path)?;
    if wallet.network != Network::Regtest {
        return Err("Regtest wallets only".into());
    }
    let chain: Chain = call(node, "getchainspec", json!({})).map_err(|e| e.to_string())?;
    if chain.network != "regtest" || chain.genesis_id.0 != wallet.genesis_id {
        return Err("Expected matching regtest node".into());
    }
    let mut op = Operator {
        node,
        path,
        wallet,
        input,
        output,
    };
    match action {
        Action::Start(dir, to, total, test, fee) => op.start(&dir, &to, total, test, fee),
        Action::Challenge(dir) => op.challenge(&dir),
        Action::Prove(c, r) => op.prove(&c, &r),
        Action::Finish(dir) => op.finish(&dir),
    }
}

enum Action {
    Start(String, String, u64, u64, u64),
    Challenge(String),
    Prove(String, String),
    Finish(String),
}
