//! Serves JSON-RPC to programs on the same computer.

use crate::http::{read_head, respond, Refusal};
use crate::jsonrpc::{handle, Service};
use crate::limits::{MAX_CONNECTIONS, MAX_WAITING};
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// How long a request waits while no place becomes free. A caller that has its answer makes its next
/// call at once, and on a busy computer the server notices the end of the earlier one later. It is longer
/// than the server reads on after a response, so all places whose calls are answered are free by then.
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
        let places = Arc::new(Places::default());
        loop {
            let Ok((stream, _)) = self.0.accept() else {
                // Too many open files, for example. Do not spin until one is free.
                std::thread::sleep(Duration::from_millis(100));
                continue;
            };
            let stream = Arc::new(stream);
            let Some(open) = Open::new(&places, &stream) else {
                refuse(&stream);
                continue;
            };
            let service = service.clone();
            // If no thread can start, the closure is dropped, which ends the connection.
            let _ = std::thread::Builder::new().spawn(move || answer(open, &stream, &*service));
        }
    }
}

#[derive(Default)]
struct Connections {
    /// Those that have sent no request that may be served, from the oldest.
    silent: BTreeMap<u64, Arc<TcpStream>>,
    next: u64,
    /// Those that have sent one and have no place, also when they no longer wait for one.
    asking: usize,
    /// Those that wait for a place. The oldest gets the next one.
    queue: BTreeSet<u64>,
    /// Those that have a place.
    served: usize,
    /// When a place last became free.
    freed: Option<Instant>,
    /// A connection has waited in vain since then. The next ones do not wait.
    stuck: bool,
}

#[derive(Default)]
struct Places {
    connections: Mutex<Connections>,
    /// A place is free, or the queue has changed.
    changed: Condvar,
}

impl Places {
    fn lock(&self) -> MutexGuard<'_, Connections> {
        let connections = self.connections.lock();
        connections.unwrap_or_else(PoisonError::into_inner)
    }
}

#[derive(Clone, Copy)]
enum Stage {
    Silent(u64),
    Asking,
    Served,
}

/// One of the connections that count.
struct Open {
    places: Arc<Places>,
    stage: Stage,
}

impl Open {
    /// If there are too many without a place, the oldest silent one has to go. A program sends its request
    /// at once, but a web page may never do it. `None` if none is silent.
    fn new(places: &Arc<Places>, stream: &Arc<TcpStream>) -> Option<Open> {
        let mut connections = places.lock();
        if connections.silent.len() + connections.asking >= MAX_WAITING {
            let (_, oldest) = connections.silent.pop_first()?;
            // This also wakes its thread, which then ends.
            let _ = oldest.shutdown(Shutdown::Both);
        }
        let id = connections.next;
        connections.next += 1;
        connections.silent.insert(id, stream.clone());
        Some(Open {
            places: places.clone(),
            stage: Stage::Silent(id),
        })
    }

    /// Takes a place for the request that has come. `false` if none becomes free for [`PLACE_TIME`], or if
    /// this connection had to go in the meantime.
    fn take_place(&mut self) -> bool {
        let start = Instant::now();
        let mut connections = self.places.lock();
        let Stage::Silent(id) = self.stage else {
            return false;
        };
        if connections.silent.remove(&id).is_none() {
            return false;
        }
        connections.asking += 1;
        self.stage = Stage::Asking;
        connections.queue.insert(id);
        let taken = loop {
            if connections.served < MAX_CONNECTIONS && connections.queue.first() == Some(&id) {
                break true;
            }
            let since = connections.freed.map_or(start, |freed| freed.max(start));
            let left = (since + PLACE_TIME).saturating_duration_since(Instant::now());
            if connections.stuck || left.is_zero() {
                connections.stuck = true;
                break false;
            }
            let waited = self.places.changed.wait_timeout(connections, left);
            connections = waited.unwrap_or_else(PoisonError::into_inner).0;
        };
        connections.queue.remove(&id);
        if taken {
            connections.asking -= 1;
            connections.served += 1;
            self.stage = Stage::Served;
        }
        // Another one is the oldest now, or need not wait any longer.
        self.places.changed.notify_all();
        taken
    }
}

impl Drop for Open {
    fn drop(&mut self) {
        let mut connections = self.places.lock();
        match self.stage {
            Stage::Silent(id) => drop(connections.silent.remove(&id)),
            Stage::Asking => connections.asking -= 1,
            Stage::Served => {
                connections.served -= 1;
                connections.freed = Some(Instant::now());
                connections.stuck = false;
                self.places.changed.notify_all();
            }
        }
    }
}

const TOO_MANY: Refusal = Refusal(503, "too many connections");

fn answer(mut open: Open, stream: &TcpStream, service: &dyn Service) {
    let body = match read_head(stream) {
        Ok(None) => return,
        Ok(Some(_)) if !open.take_place() => Err(TOO_MANY),
        Ok(Some(request)) => request.read_body(),
        Err(refusal) => Err(refusal),
    };
    match body {
        Ok(body) => respond(stream, Ok(&handle(service, &body))),
        Err(refusal) => respond(stream, Err(refusal)),
    }
}

/// Runs on the accepting thread, so it must not wait for the caller: these few bytes always fit into the empty
/// send buffer, and nothing is read.
fn refuse(stream: &TcpStream) {
    if stream.set_nonblocking(true).is_ok() {
        respond(stream, Err(TOO_MANY));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Connections to one server. They share a stream, because only their number and order count here.
    struct Callers {
        places: Arc<Places>,
        stream: Arc<TcpStream>,
    }

    impl Callers {
        fn new() -> Callers {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            Callers {
                places: Arc::default(),
                stream: Arc::new(stream),
            }
        }

        fn open(&self) -> Option<Open> {
            Open::new(&self.places, &self.stream)
        }

        fn served(&self, n: usize) -> Vec<Open> {
            let mut served: Vec<_> = (0..n).map(|_| self.open().unwrap()).collect();
            assert!(served.iter_mut().all(Open::take_place));
            served
        }

        /// Those that wait now give up only after more than a minute, so that a busy computer fails no test.
        fn patient(&self) {
            self.places.lock().freed = Some(Instant::now() + Duration::from_secs(60));
        }

        fn until_waiting(&self, n: usize) {
            let start = Instant::now();
            while self.places.lock().queue.len() < n {
                assert!(start.elapsed() < Duration::from_secs(30));
                std::thread::yield_now();
            }
        }
    }

    /// Whatever the order in which their threads run, the oldest gets a place first.
    #[test]
    fn places_go_to_the_oldest_first() {
        let callers = Callers::new();
        let mut served = callers.served(MAX_CONNECTIONS);
        callers.patient();
        let asking: Vec<_> = (0..20).map(|n| (n, callers.open().unwrap())).collect();
        let order = Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for (n, mut open) in asking.into_iter().rev() {
                let order = &order;
                scope.spawn(move || {
                    assert!(open.take_place());
                    order.lock().unwrap().push(n);
                    // `open` ends here, which makes room for the next one.
                });
            }
            callers.until_waiting(20);
            drop(served.pop());
        });
        assert_eq!(*order.lock().unwrap(), Vec::from_iter(0..20));
    }

    /// If two places are free, the second request does not wait until the first one ends.
    #[test]
    fn the_next_request_is_woken() {
        let callers = Callers::new();
        let _served = callers.served(MAX_CONNECTIONS - 2);
        callers.patient();
        let (mut first, mut second) = (callers.open().unwrap(), callers.open().unwrap());
        let Stage::Silent(id) = first.stage else {
            unreachable!()
        };
        // The first is in the queue, but its thread has not run yet.
        callers.places.lock().queue.insert(id);
        let (tell, told) = std::sync::mpsc::channel();
        std::thread::spawn(move || tell.send(second.take_place()));
        callers.until_waiting(2);
        assert!(first.take_place());
        assert_eq!(told.recv_timeout(Duration::from_secs(20)), Ok(true));
    }

    /// Its own 2 seconds count, however long ago a place last became free.
    #[test]
    fn a_request_waits_after_a_quiet_time() {
        let callers = Callers::new();
        let _served = callers.served(MAX_CONNECTIONS);
        callers.places.lock().freed = Some(Instant::now() - 2 * PLACE_TIME);
        let start = Instant::now();
        assert!(!callers.open().unwrap().take_place());
        assert!(start.elapsed() >= PLACE_TIME);
        // Nobody else waits until a place is free again.
        assert!(callers.places.lock().stuck);
    }

    /// A request that waits for a place never has to go for a newcomer. If there are only those, the
    /// newcomer is refused.
    #[test]
    fn a_request_that_waits_may_stay() {
        let callers = Callers::new();
        let mut served = callers.served(MAX_CONNECTIONS);
        // Else each of them would wait for 2 seconds here.
        callers.places.lock().stuck = true;
        let mut asking: Vec<_> = (1..MAX_WAITING).map(|_| callers.open().unwrap()).collect();
        assert!(!asking.iter_mut().any(Open::take_place));
        let mut first = callers.open().unwrap();
        let second = callers.open().unwrap();
        drop(served.pop());
        assert!(!first.take_place(), "it had to go for the second");
        asking.push(second);
        assert!(asking[MAX_WAITING - 1].take_place());
        asking.push(callers.open().unwrap());
        callers.places.lock().stuck = true;
        assert!(!asking[MAX_WAITING].take_place());
        assert!(callers.open().is_none());

        // The one with a place leaves, which does not make room for another that waits.
        drop(asking.remove(MAX_WAITING - 1));
        assert!(callers.open().is_none());
        drop(asking.pop());
        assert!(callers.open().is_some());
        drop((served, asking, first));
        let left = callers.places.lock();
        assert_eq!((left.silent.len(), left.asking, left.served), (0, 0, 0));
        assert!(left.queue.is_empty());
    }
}
