//! Calls a node on this computer.

use crate::limits::{MAX_HEAD_BYTES, MAX_RESPONSE_BYTES, TRANSFER_TIMEOUT};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use std::fmt;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::time::{Duration, Instant};

/// Checking a full block takes the node a while, but not this long.
const CALL_TIMEOUT: Duration = TRANSFER_TIMEOUT.saturating_mul(4);

/// Why a call has no result.
#[derive(Debug)]
pub enum CallError {
    /// The node was not reached, or its answer makes no sense.
    Connection(String),
    /// The node answered with this error code and message.
    Refused { code: i32, message: String },
}

impl fmt::Display for CallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CallError::Connection(reason) => {
                write!(f, "the node cannot be used: {}", shown(reason))
            }
            CallError::Refused { code, message } => write!(f, "{} (code {code})", shown(message)),
        }
    }
}

impl std::error::Error for CallError {}

/// What a person gets to see of a text that can come from another program. Control characters could be
/// commands for the terminal.
fn shown(text: &str) -> String {
    let safe = text.chars().filter(|c| !c.is_control());
    safe.take(1_000).collect()
}

#[derive(Serialize)]
struct Call<'a, P> {
    jsonrpc: &'static str,
    id: u64,
    method: &'a str,
    params: P,
}

#[derive(Deserialize)]
#[serde(bound(deserialize = "T: Deserialize<'de>"))]
struct Response<T> {
    /// Absent after an error. A method may also have the result `null`.
    #[serde(default = "none", deserialize_with = "some")]
    result: Option<T>,
    error: Option<Refused>,
}

fn none<T>() -> Option<T> {
    None
}

fn some<'de, T: Deserialize<'de>, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

#[derive(Deserialize)]
struct Refused {
    code: i32,
    message: String,
}

/// Calls `method` and reads its result as `T`.
pub fn call<T: DeserializeOwned>(
    node: SocketAddr,
    method: &str,
    params: impl Serialize,
) -> Result<T, CallError> {
    call_within(node, method, params, CALL_TIMEOUT)
}

/// Like [`call`], for a program that nobody needs to trust: `limit` is for the whole call, however slowly
/// the answer comes.
pub fn call_within<T: DeserializeOwned>(
    node: SocketAddr,
    method: &str,
    params: impl Serialize,
    limit: Duration,
) -> Result<T, CallError> {
    let body = serde_json::to_vec(&Call {
        jsonrpc: "2.0",
        id: 1,
        method,
        params,
    });
    let body = body.map_err(|e| CallError::Connection(e.to_string()))?;
    let text = exchange(node, &body, limit).map_err(|e| CallError::Connection(e.to_string()))?;
    let response: Response<T> = serde_json::from_slice(&text).map_err(|e| {
        CallError::Connection(format!("the answer is not what {method} returns: {e}"))
    })?;
    match (response.result, response.error) {
        (Some(result), None) => Ok(result),
        (None, Some(Refused { code, message })) => Err(CallError::Refused { code, message }),
        _ => Err(CallError::Connection("the answer has no result".into())),
    }
}

/// A connection that ends at a fixed time. A timeout for each read alone would let the other side send
/// one byte after the other for ever.
struct Until {
    stream: TcpStream,
    end: Instant,
}

impl Until {
    /// Never zero, which would mean no timeout.
    fn left(&self) -> std::io::Result<Option<Duration>> {
        let left = self.end.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(std::io::ErrorKind::TimedOut.into());
        }
        Ok(Some(left))
    }
}

impl Read for Until {
    fn read(&mut self, part: &mut [u8]) -> std::io::Result<usize> {
        self.stream.set_read_timeout(self.left()?)?;
        self.stream.read(part)
    }
}

impl Write for Until {
    fn write(&mut self, part: &[u8]) -> std::io::Result<usize> {
        self.stream.set_write_timeout(self.left()?)?;
        self.stream.write(part)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.stream.flush()
    }
}

/// Sends the body of one request and returns the body of the response.
fn exchange(node: SocketAddr, body: &[u8], limit: Duration) -> std::io::Result<Vec<u8>> {
    let end = Instant::now() + limit;
    let stream = TcpStream::connect_timeout(&node, limit.min(TRANSFER_TIMEOUT))?;
    let mut stream = Until { stream, end };
    let head = format!(
        "POST / HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\n\
         Content-Length: {}\r\n\r\n",
        body.len()
    );
    stream.write_all(head.as_bytes())?;
    stream.write_all(body)?;
    let mut answer = Vec::new();
    let limit = (MAX_HEAD_BYTES + MAX_RESPONSE_BYTES) as u64;
    stream.take(limit).read_to_end(&mut answer)?;

    let failed = |reason: String| std::io::Error::other(reason);
    let end = answer.windows(4).position(|w| w == b"\r\n\r\n");
    let body = answer.split_off(end.ok_or_else(|| failed("no HTTP response".into()))? + 4);
    let head = String::from_utf8_lossy(&answer);
    if head.starts_with("HTTP/1.1 200 ") {
        Ok(body)
    } else {
        let status = head.lines().next().unwrap_or_default();
        let reason = String::from_utf8_lossy(&body);
        Err(failed(format!("{status}: {reason}")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A text from another program must not reach the terminal as commands: here one that clears the
    /// screen, in both spellings, and one that sets the window's title.
    #[test]
    fn errors_show_no_commands() {
        let message = "no\u{1b}[2J such\u{9b}2J \u{1b}]0;x\u{7}bl\r\nock ü".to_string();
        let text = CallError::Refused {
            code: -5,
            message: message.clone(),
        }
        .to_string();
        assert_eq!(text, "no[2J such2J ]0;xblock ü (code -5)");
        let text = CallError::Connection(message).to_string();
        assert_eq!(text, "the node cannot be used: no[2J such2J ]0;xblock ü");
        let long = CallError::Refused {
            code: 1,
            message: "a".repeat(5_000),
        };
        assert_eq!(long.to_string().len(), 1_000 + " (code 1)".len());
    }
}
