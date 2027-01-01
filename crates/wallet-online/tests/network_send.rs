//! The user-facing send command rejects a destination from the wrong test network before RPC.
use node_rpc::jsonrpc::{Params, RpcError, Service};
use node_rpc::server::Server;
use serde_json::value::RawValue;
use std::net::Ipv4Addr;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc,
};
use wallet::keys::Network;
use wallet::text::Address;

struct CountCalls(AtomicUsize);
impl Service for CountCalls {
    fn call(&self, _: &str, _: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        self.0.fetch_add(1, Ordering::Relaxed);
        Err(RpcError::new(
            RpcError::TRANSACTION_REFUSED,
            "unexpected RPC",
        ))
    }
}

#[test]
fn all_cross_network_addresses_are_refused_before_rpc() {
    // A local counting service makes accidental RPC observable without a real node.
    let calls = Arc::new(CountCalls(AtomicUsize::new(0)));
    let service = calls.clone();
    let server = Server::bind((Ipv4Addr::LOCALHOST, 0).into()).unwrap();
    let port = server.address().unwrap().port().to_string();
    std::thread::spawn(move || server.serve(service));
    let dir = std::env::temp_dir().join(format!("pqr-network-send-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    struct Cleanup(std::path::PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let cleanup = Cleanup(dir.clone());
    let mut cases = 0;
    for payer in Network::ALL {
        let path = dir.join(payer.name());
        let file = path.to_str().unwrap();
        let genesis = "01".repeat(32);
        let args = [
            "new",
            file,
            "--network",
            payer.name(),
            "--genesis",
            &genesis,
        ]
        .map(String::from);
        wallet::cli::run(&args, &mut std::io::empty(), &mut Vec::new()).unwrap();
        for payee in Network::ALL {
            if payer == payee {
                continue;
            }
            let out = dir.join("signed");
            let address = Address {
                network: payee,
                locking_digest: [0x33; 32],
            }
            .to_string();
            for address in [address.clone(), address.to_ascii_uppercase()] {
                let args = [
                    "send",
                    file,
                    &address,
                    "1",
                    "--out",
                    out.to_str().unwrap(),
                    "--port",
                    &port,
                ]
                .map(String::from);
                let mut printed = Vec::new();
                let error =
                    wallet_online::run(&args, &mut "yes\n".as_bytes(), &mut printed).unwrap_err();
                assert!(error.ends_with("it belongs to another network"), "{error}");
                assert!(printed.is_empty());
                assert!(!out.exists());
                assert_eq!(calls.0.load(Ordering::Relaxed), 0);
                cases += 1;
            }
        }
    }
    assert!(cases >= 4);
    assert_eq!(cases, Network::ALL.len() * (Network::ALL.len() - 1) * 2);
    drop(cleanup);
    assert!(!dir.exists());
}
