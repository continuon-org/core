//! Coin control uses the same scan and next-block eligibility rule as automatic payments.
use super::{find, gap};
use core_types::codec::OutPoint;
use std::io::Write;
use std::net::SocketAddr;
use wallet::cli::{print, read_wallet, Args, Result};
use wallet::file::{hash_from_hex, to_hex};
use wallet::pay::MAX_COINS;
use wallet::text::coins_text;

pub(super) fn list(node: SocketAddr, args: &mut Args, output: &mut dyn Write) -> Result<()> {
    let gap = gap(args)?;
    let [path] = args.files(["the wallet file"])?;
    let found = find(node, gap, &path, &read_wallet(&path)?, None)?;
    let next = found.height.saturating_add(1);
    print(output, &format!("Height   {}\n", found.height))?;
    for coin in found.coins {
        let status = if coin.spendable_at(next) {
            "Ready"
        } else if coin.is_coinbase {
            "Immature"
        } else {
            "Pending"
        };
        let amount = coins_text(coin.output.amount.get());
        let id = to_hex(&coin.at.txid);
        print(
            output,
            &format!("{status:8} {amount} {id}:{}\n", coin.at.vout),
        )?;
    }
    Ok(())
}

pub(super) fn parse(text: &str) -> Result<Vec<OutPoint>> {
    let invalid = "--coins needs comma-separated txid:index values from coins";
    let mut points = Vec::new();
    for part in text.split(',') {
        if points.len() >= MAX_COINS {
            return Err(format!("--coins accepts at most {MAX_COINS} coins"));
        }
        let (id, index) = part.split_once(':').ok_or(invalid)?;
        let txid = hash_from_hex(id).map_err(|_| invalid)?;
        if !index.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(invalid.into());
        }
        let vout = index.parse().map_err(|_| invalid)?;
        let point = OutPoint { txid, vout };
        if points.contains(&point) {
            return Err("--coins repeats a coin".into());
        }
        points.push(point);
    }
    Ok(points)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_bad_selections() {
        let id = "ab".repeat(32);
        for bad in [
            "",
            ":0",
            "aa:0",
            &id,
            &format!("{id}:0,"),
            &format!("{id}:+1"),
            &format!("{id}:4294967296"),
            &format!("{id}:0,{}:00", id.to_uppercase()),
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
        let many = |n| {
            (0..n)
                .map(|i| format!("{id}:{i}"))
                .collect::<Vec<_>>()
                .join(",")
        };
        assert_eq!(parse(&many(33)).unwrap().len(), 33);
        assert!(parse(&many(34)).is_err());
    }
}
