//! Opt-in local issuance. The markers are not a scan cache: losing one can repeat a request.
use super::{Result, SocketAddr, Wallet, Write};
use core_types::codec::SchemeId;

#[cfg(not(unix))]
pub(super) fn issue(
    _: SocketAddr,
    _: &str,
    _: &Wallet,
    _: SchemeId,
    _: &str,
    _: &mut dyn Write,
) -> Result<()> {
    Err("--reserve needs a Unix filesystem with directory sync".into())
}

#[cfg(unix)]
pub(super) fn issue(
    node: SocketAddr,
    path: &str,
    wallet: &Wallet,
    scheme: SchemeId,
    dir: &str,
    output: &mut dyn Write,
) -> Result<()> {
    use super::{address_of, find_in, print, waiting, Branch, GAP};
    use core_types::codec::TxOut;
    use std::fs::{DirBuilder, File, OpenOptions};
    use std::io::ErrorKind;
    use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
    use std::path::Path;

    let dir = Path::new(dir);
    let failed = |e| format!("Cannot reserve in {}: {e}", dir.display());
    match DirBuilder::new().mode(0o700).create(dir) {
        Err(e) if e.kind() != ErrorKind::AlreadyExists => return Err(failed(e)),
        _ => {}
    }
    let folder = File::open(dir).map_err(failed)?;
    // Serialize the scans too, so simultaneous reservations share the first one's cached keys.
    folder.lock().map_err(failed)?;
    let parent = dir
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    File::open(parent)
        .and_then(|f| f.sync_all())
        .map_err(failed)?;

    // Waiting payments can disappear. Skip their addresses but never use them to extend reach.
    let pending = waiting(node)?;
    let confirmed = find_in(node, GAP, path, wallet, None, vec![])?;
    let mut key = confirmed.unused.next(scheme, Branch::Receive);
    fn outputs(tx: &core_types::codec::Transaction) -> &[TxOut] {
        match tx.base() {
            super::BaseTx::Coinbase(c) => c.outputs(),
            super::BaseTx::Spend(s) => s.outputs.as_slice(),
        }
    }
    let label = match scheme {
        SchemeId::Shake128s => "shake",
        SchemeId::Sha2_128s => "sha2",
    };
    for index in (key.index..=u32::MAX).take(GAP as usize) {
        let marker = dir.join(format!("{label}-{index}"));
        if marker.try_exists().map_err(failed)? {
            continue;
        }
        key.index = index;
        let address = address_of(wallet, &key);
        if pending.iter().flat_map(outputs).any(|out| {
            matches!(out, TxOut::Spendable(coin) if coin.locking_digest == address.locking_digest)
        }) {
            continue;
        }
        // Never overwrite a marker or roll one back if printing fails.
        let file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(marker)
            .map_err(failed)?;
        file.sync_all()
            .and_then(|_| folder.sync_all())
            .map_err(failed)?;
        return print(output, &format!("{address}\n"));
    }
    Err("No free address within the default search. Wait for a reserved address to receive a confirmed payment; do not delete reservations.".into())
}
