//! Serves JSON-RPC to programs on the same computer.

use crate::http::{read_request, respond, Refusal};
use crate::jsonrpc::{handle, Service};
use crate::limits::MAX_CONNECTIONS;
use std::io;
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::Duration;

/// How long a connection can wait for a place. A caller that has its answer makes its next call at once,
/// and on a busy computer the server notices the end of the earlier one later. It is longer than the server
/// reads on after a response, so all places whose calls are answered are free by then.
const PLACE_TIME: Duration = Duration::from_secs(2);

pub struct Server(TcpListener);

impl Server {
    /// Listens on `address`, which must be a loopback one. The interface has no password, so other
    /// computers must not reach it.
    pub fn bind(address: SocketAddr) -> io::Result<Server> {
        if !address.ip().is_loopback() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "the interface has no password, so it listens on this computer only",
            ));
        }
        TcpListener::bind(address).map(Server)
    }

    pub fn address(&self) -> io::Result<SocketAddr> {
        self.0.local_addr()
    }

    /// Serves until the program ends.
    pub fn serve<S: Service + Send + 'static>(self, service: Arc<S>) -> ! {
        let open = Arc::new(Places::default());
        loop {
            let Ok((stream, _)) = self.0.accept() else {
                // Too many open files, for example. Do not spin until one is free.
                std::thread::sleep(Duration::from_millis(100));
                continue;
            };
            let Some(slot) = Slot::take(&open) else {
                refuse(stream);
                continue;
            };
            let service = service.clone();
            // If no thread can start, the closure is dropped, which ends the connection.
            let _ = std::thread::Builder::new().spawn(move || {
                let _slot = slot;
                answer(&stream, &*service);
            });
        }
    }
}

#[derive(Default)]
struct Taken {
    count: usize,
    /// A connection has waited in vain since the last place became free. The next ones do not wait, because
    /// a caller behind many silent ones would wait for all of them.
    stuck: bool,
}

#[derive(Default)]
struct Places {
    taken: Mutex<Taken>,
    freed: Condvar,
}

/// One of the connections that count.
struct Slot(Arc<Places>);

impl Slot {
    /// `None` if no place becomes free in time.
    fn take(places: &Arc<Places>) -> Option<Slot> {
        let taken = places.taken.lock().unwrap_or_else(PoisonError::into_inner);
        let full = |taken: &mut Taken| taken.count >= MAX_CONNECTIONS;
        let time = if taken.stuck {
            Duration::ZERO
        } else {
            PLACE_TIME
        };
        let waited = places.freed.wait_timeout_while(taken, time, full);
        let (mut taken, _) = waited.unwrap_or_else(PoisonError::into_inner);
        if full(&mut taken) {
            taken.stuck = true;
            return None;
        }
        taken.count += 1;
        Some(Slot(places.clone()))
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        let mut taken = self.0.taken.lock().unwrap_or_else(PoisonError::into_inner);
        taken.count -= 1;
        taken.stuck = false;
        drop(taken);
        self.0.freed.notify_one();
    }
}

fn answer(stream: &TcpStream, service: &dyn Service) {
    match read_request(stream) {
        Ok(None) => {}
        Ok(Some(body)) => respond(stream, Ok(&handle(service, &body))),
        Err(refusal) => respond(stream, Err(refusal)),
    }
}

/// Runs on the accepting thread, so it must not wait for the caller: these few bytes always fit into the empty
/// send buffer, and nothing is read.
fn refuse(stream: TcpStream) {
    if stream.set_nonblocking(true).is_ok() {
        respond(&stream, Err(Refusal(503, "too many connections")));
    }
}
