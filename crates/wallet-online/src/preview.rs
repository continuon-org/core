//! Read-only saved balance preview. This command has no node dependency and never derives keys.

use crate::saved::SavedScan;
use std::io::Write;
use wallet::cli::{print, read_wallet, Args, Result};
use wallet::file::to_hex;
use wallet::text::coins_text;

pub(crate) fn run(args: &mut Args, output: &mut dyn Write) -> Result<()> {
    let [path] = args.files(["the wallet file"])?;
    let wallet = read_wallet(&path)?;
    let history = SavedScan::of(&path).read_preview(&wallet)?;
    let saved = history
        .saved_balance()
        .ok_or("No saved balance: invalid stored total. Run balance with a node to refresh.")?;
    let [shake_receive, shake_change, sha2_receive, sha2_change] = saved.checked_keys;
    let amount = coins_text(saved.unspent_atoms);
    let id = to_hex(&saved.tip);
    let count = saved.unspent_outputs;
    let text = format!(
        "Offline preview — NOT a current balance.\n\
         Last scanned height: {}\n\
         Last scanned block: {id}\n\
         Recorded unspent at this scan: {amount} in {count} output(s)\n\
         Pending payments are omitted; funds may have moved, and some may have been immature.\n\
         Checked key indexes (exclusive end, starting at zero):\n\
         shake receive 0..{shake_receive}, change 0..{shake_change}\n\
         sha2 receive 0..{sha2_receive}, change 0..{sha2_change}\n\
         Other addresses may hold funds; a zero here does not prove none exist.\n\
         Includes all searched keys, including extra ones outside the usual gap.\n\
         The saved scan is not independent chain verification. Run balance with a node to refresh.\n",
        saved.height,
    );
    print(output, &text)
}
