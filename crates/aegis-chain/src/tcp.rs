//! A plain TCP transport for the owner's own server (on the local network or
//! through a Tor SOCKS proxy the platform provides). Header, Merkle and txid
//! checks do not depend on the transport, so a TLS stream from the platform
//! can be wrapped the same way with `LineTransport`.

extern crate std;

use alloc::string::{String, ToString};
use alloc::vec::Vec;
use std::io;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::time::{Duration, Instant};

use crate::electrum::Transport;
use crate::source::Error;

/// Newline-delimited JSON over any byte stream.
pub struct LineTransport<S: Read + Write> {
    r: BufReader<S>,
}

impl<S: Read + Write> LineTransport<S> {
    pub fn new(stream: S) -> Self {
        LineTransport {
            r: BufReader::new(stream),
        }
    }
}

impl<S: Read + Write> Transport for LineTransport<S> {
    fn send(&mut self, line: &str) -> Result<(), Error> {
        let s = self.r.get_mut();
        s.write_all(line.as_bytes())
            .and_then(|_| s.write_all(b"\n"))
            .and_then(|_| s.flush())
            .map_err(|e| Error::Transport(e.to_string()))
    }

    fn recv(&mut self, max: usize) -> Result<String, Error> {
        let mut buf = std::vec::Vec::new();
        let n = (&mut self.r)
            .take((max as u64).saturating_add(1))
            .read_until(b'\n', &mut buf)
            .map_err(|e| Error::Transport(e.to_string()))?;
        if n == 0 {
            return Err(Error::Transport("closed".to_string()));
        }
        if buf.last() != Some(&b'\n') {
            if n > max {
                return Err(Error::TooMuchData);
            }
            return Err(Error::Transport("line truncated".to_string()));
        }
        buf.pop();
        String::from_utf8(buf).map_err(|_| Error::Protocol("not UTF-8".to_string()))
    }
}

/// A TCP stream whose reads share one deadline per request. Each write
/// starts a fresh `timeout`, and every read until the next write must end
/// within it, so a server that drips a byte at a time (or a stream of
/// notifications) cannot stretch one call past `timeout`. A per-read socket
/// timeout alone restarts with every byte.
pub struct DeadlineStream {
    s: TcpStream,
    timeout: Duration,
    deadline: Instant,
}

impl Read for DeadlineStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let left = self
            .deadline
            .checked_duration_since(Instant::now())
            .filter(|d| !d.is_zero())
            .ok_or_else(|| io::Error::new(io::ErrorKind::TimedOut, "reply deadline passed"))?;
        self.s.set_read_timeout(Some(left))?;
        self.s.read(buf)
    }
}

impl Write for DeadlineStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.deadline = Instant::now() + self.timeout;
        self.s.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.s.flush()
    }
}

/// The first of `all` that answers within `timeout` in all. Each gets an even
/// share of the time left, so one that never answers, such as an IPv6 address on
/// a network without IPv6, leaves time for the next.
fn reach(all: &[SocketAddr], timeout: Duration) -> Result<TcpStream, Error> {
    let mut last = Error::Transport("no address".to_string());
    let deadline = Instant::now() + timeout;
    for (i, a) in all.iter().enumerate() {
        let left = match deadline.checked_duration_since(Instant::now()) {
            Some(d) if !d.is_zero() => d,
            _ => return Err(Error::Transport("connect deadline passed".to_string())),
        };
        let share = left / (all.len() - i) as u32;
        match TcpStream::connect_timeout(a, share.max(Duration::from_millis(1))) {
            Ok(s) => return Ok(s),
            Err(e) => last = Error::Transport(e.to_string()),
        }
    }
    Err(last)
}

/// Connect to `host:port`, trying the resolved addresses in turn within one
/// `timeout` in all.
/// The same timeout bounds each write, and each request from its sending to
/// the end of its reply (see `DeadlineStream`). Name resolution itself uses
/// the system resolver's own timeout.
pub fn connect(addr: &str, timeout: Duration) -> Result<LineTransport<DeadlineStream>, Error> {
    let all: Vec<_> = addr
        .to_socket_addrs()
        .map_err(|e| Error::Transport(e.to_string()))?
        .collect();
    let s = reach(&all, timeout)?;
    s.set_write_timeout(Some(timeout))
        .map_err(|e| Error::Transport(e.to_string()))?;
    Ok(LineTransport::new(DeadlineStream {
        s,
        timeout,
        deadline: Instant::now() + timeout,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;

    /// Issue 884, F-18.
    #[test]
    fn an_address_that_never_answers_leaves_time_for_the_next() {
        // Nobody accepts here, so once the queue is full a connection hangs.
        let silent = TcpListener::bind("127.0.0.1:0").unwrap();
        let bad = silent.local_addr().unwrap();
        let mut queue = Vec::new();
        while let Ok(s) = TcpStream::connect_timeout(&bad, Duration::from_millis(200)) {
            queue.push(s);
            assert!(queue.len() < 10_000, "the queue never fills");
        }
        let good = TcpListener::bind("127.0.0.1:0").unwrap();
        let good = good.local_addr().map(|a| (good, a)).unwrap();
        let t = Duration::from_millis(900);
        assert!(reach(&[bad], t).is_err());
        let s = reach(&[bad, bad, good.1], t).unwrap();
        assert_eq!(s.peer_addr().unwrap(), good.1);
        // All of them together still end in time.
        let began = Instant::now();
        assert!(reach(&[bad, bad, bad], t).is_err());
        assert!(began.elapsed() < 3 * t);
    }
}
