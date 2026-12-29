//! Each limit of the interface at its value and one past it (item T9 of the testnet work list),
//! through real connections to a server whose only methods are for this test.

use node_rpc::client::{call as ask, call_within, CallError};
use node_rpc::jsonrpc::{handle, result, Params, RpcError, Service};
use node_rpc::limits::{
    MAX_BATCH_CALLS, MAX_CONNECTIONS, MAX_HEAD_BYTES, MAX_ID_CHARS, MAX_REQUEST_BYTES,
    MAX_RESPONSE_BYTES, MAX_WAITING,
};
use node_rpc::server::Server;
use serde::Deserialize;
use serde_json::value::RawValue;
use serde_json::{json, Value};
use std::collections::VecDeque;
use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// `repeat` returns a text of the given length, `echo` returns the length it was sent, and `wait` takes
/// so many milliseconds.
#[derive(Default)]
struct Texts {
    calls: AtomicUsize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Length {
    length: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Text {
    text: String,
}

impl Service for Texts {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        self.calls.fetch_add(1, Ordering::Relaxed);
        match method {
            "repeat" => result(&"a".repeat(params.read::<Length>()?.length)),
            "echo" => result(&params.read::<Text>()?.text.len()),
            "wait" => {
                let time = params.read::<Length>()?.length as u64;
                std::thread::sleep(Duration::from_millis(time));
                result(&time)
            }
            _ => Err(RpcError::new(
                RpcError::UNKNOWN_METHOD,
                "there is no such method",
            )),
        }
    }
}

fn start() -> SocketAddr {
    let server = Server::bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let address = server.address().unwrap();
    std::thread::spawn(move || server.serve(Arc::new(Texts::default())));
    address
}

/// Status and body of the response to these bytes.
fn send(address: SocketAddr, request: &[u8]) -> (u16, Vec<u8>) {
    let mut stream = TcpStream::connect(address).unwrap();
    // The server may refuse and close before it has read everything.
    let _ = stream.write_all(request);
    receive(stream)
}

fn receive(mut stream: TcpStream) -> (u16, Vec<u8>) {
    let mut answer = Vec::new();
    stream.read_to_end(&mut answer).unwrap();
    let end = answer.windows(4).position(|w| w == b"\r\n\r\n").unwrap();
    let body = answer.split_off(end + 4);
    let head = String::from_utf8(answer).unwrap();
    assert!(head.contains(&format!("\r\nContent-Length: {}\r\n", body.len())));
    (head[9..12].parse().unwrap(), body)
}

fn post(body: &[u8]) -> Vec<u8> {
    let mut request = format!(
        "POST / HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\n\
         Content-Length: {}\r\n\r\n",
        body.len()
    )
    .into_bytes();
    request.extend_from_slice(body);
    request
}

fn call(method: &str, params: Value) -> Value {
    json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params })
}

fn error_code(answer: &Value) -> Option<i64> {
    answer["error"]["code"].as_i64()
}

#[test]
fn request_size() {
    // A full block of 2,097,152 bytes as hexadecimal text, and 4 KiB more.
    assert_eq!(MAX_REQUEST_BYTES, 4_198_400);
    let address = start();
    let empty = call("echo", json!({ "text": "" })).to_string().len();
    let fill = |size: usize| {
        let body = call("echo", json!({ "text": "a".repeat(size - empty) })).to_string();
        assert_eq!(body.len(), size);
        post(body.as_bytes())
    };
    let (status, body) = send(address, &fill(MAX_REQUEST_BYTES));
    assert_eq!(status, 200);
    let answer: Value = serde_json::from_slice(&body).unwrap();
    assert_eq!(answer["result"], json!(MAX_REQUEST_BYTES - empty));
    assert_eq!(send(address, &fill(MAX_REQUEST_BYTES + 1)).0, 413);
}

#[test]
fn head_size() {
    let address = start();
    let body = call("echo", json!({ "text": "" })).to_string();
    let request = String::from_utf8(post(body.as_bytes())).unwrap();
    let head = request.len() - body.len();
    let fill = |size: usize| {
        let filler = "a".repeat(size - head - "X: \r\n".len());
        request.replacen("Host", &format!("X: {filler}\r\nHost"), 1)
    };
    assert_eq!(fill(MAX_HEAD_BYTES).len(), MAX_HEAD_BYTES + body.len());
    assert_eq!(send(address, fill(MAX_HEAD_BYTES).as_bytes()).0, 200);
    assert_eq!(send(address, fill(MAX_HEAD_BYTES + 1).as_bytes()).0, 431);
    // In two parts, the end of the head arrives together with what is too much.
    let (first, rest) = (
        &fill(MAX_HEAD_BYTES + 1)[..100],
        &fill(MAX_HEAD_BYTES + 1)[100..],
    );
    let mut stream = TcpStream::connect(address).unwrap();
    stream.write_all(first.as_bytes()).unwrap();
    std::thread::sleep(Duration::from_millis(50));
    let _ = stream.write_all(rest.as_bytes());
    assert_eq!(receive(stream).0, 431);
    // Headers that never end.
    assert_eq!(send(address, &vec![b'a'; 3 * MAX_HEAD_BYTES]).0, 431);
}

#[test]
fn batch_count() {
    let service = Texts::default();
    let batch = |n: usize| {
        let calls = vec![call("echo", json!({ "text": "ab" })); n];
        let answer = handle(&service, json!(calls).to_string().as_bytes());
        serde_json::from_slice::<Value>(&answer).unwrap()
    };
    let answers = batch(MAX_BATCH_CALLS);
    let answers = answers.as_array().unwrap();
    assert_eq!(answers.len(), MAX_BATCH_CALLS);
    assert!(answers.iter().all(|answer| answer["result"] == 2));
    assert_eq!(service.calls.load(Ordering::Relaxed), MAX_BATCH_CALLS);

    assert_eq!(error_code(&batch(MAX_BATCH_CALLS + 1)), Some(-32600));
    assert_eq!(error_code(&batch(0)), Some(-32600));
    assert_eq!(
        service.calls.load(Ordering::Relaxed),
        MAX_BATCH_CALLS,
        "none of them ran"
    );
}

#[test]
fn response_size() {
    let service = Texts::default();
    let ask = |body: Value| handle(&service, body.to_string().as_bytes());
    let empty = ask(call("repeat", json!({ "length": 0 }))).len();
    let most = MAX_RESPONSE_BYTES - empty;
    let answer = ask(call("repeat", json!({ "length": most })));
    assert_eq!(answer.len(), MAX_RESPONSE_BYTES);
    assert_eq!(
        serde_json::from_slice::<Value>(&answer).unwrap()["result"],
        "a".repeat(most)
    );

    let answer = ask(call("repeat", json!({ "length": most + 1 })));
    assert!(answer.len() < 1000);
    let answer: Value = serde_json::from_slice(&answer).unwrap();
    assert_eq!(
        (error_code(&answer), &answer["id"]),
        (Some(-32001), &json!(1))
    );

    // In a batch, the results that fit are kept, whatever comes before or after them.
    let long = call("repeat", json!({ "length": MAX_REQUEST_BYTES }));
    let short = call("repeat", json!({ "length": 1 }));
    let mut calls = vec![long; MAX_BATCH_CALLS];
    calls[MAX_BATCH_CALLS - 1] = short;
    let answer = ask(json!(calls));
    assert!(answer.len() <= MAX_RESPONSE_BYTES);
    let answers: Vec<Value> = serde_json::from_slice(&answer).unwrap();
    assert!(answers[0]["result"].is_string());
    assert!(answers[1..15].iter().all(|a| error_code(a) == Some(-32001)));
    assert_eq!(answers[15]["result"], "a");

    // The longest errors: control characters take 6 bytes each, in the id and in the message,
    // which quotes the unknown field. The one long result is as long as it can be.
    let mut error = call("echo", json!({ "\u{1}".repeat(200): 1 }));
    error["id"] = json!("\u{1}".repeat(MAX_ID_CHARS));
    for at in [0, MAX_BATCH_CALLS - 1] {
        let mut calls = vec![error.clone(); MAX_BATCH_CALLS];
        let mut try_length = |length: usize| {
            calls[at] = call("repeat", json!({ "length": length }));
            let answer = ask(json!(calls));
            assert!(answer.len() <= MAX_RESPONSE_BYTES);
            let answers: Vec<Value> = serde_json::from_slice(&answer).unwrap();
            answers[at]["result"].is_string()
        };
        let (mut fits, mut too_long) = (MAX_RESPONSE_BYTES - 25_000, MAX_RESPONSE_BYTES);
        assert!(try_length(fits));
        while too_long - fits > 1 {
            let middle = (fits + too_long) / 2;
            if try_length(middle) {
                fits = middle;
            } else {
                too_long = middle;
            }
        }
    }
}

/// Bytes after the announced ones, and fewer than announced.
#[test]
fn a_body_of_another_length_is_refused() {
    let address = start();
    let body = call("echo", json!({ "text": "ab" })).to_string();
    let mut request = post(body.as_bytes());
    request.push(b' ');
    assert_eq!(send(address, &request).0, 400);

    for missing in [1, body.len()] {
        let mut stream = TcpStream::connect(address).unwrap();
        let sent = request.len() - 1 - missing;
        stream.write_all(&request[..sent]).unwrap();
        stream.shutdown(Shutdown::Write).unwrap();
        assert_eq!(receive(stream).0, 400);
    }
}

#[test]
fn concurrent_connections() {
    let address = start();
    let body = call("echo", json!({ "text": "ab" })).to_string();
    let request = post(body.as_bytes());
    // These have sent all but the last byte, so each holds one of the places.
    let mut waiting: Vec<_> = (0..MAX_CONNECTIONS)
        .map(|_| {
            let mut stream = TcpStream::connect(address).unwrap();
            stream.write_all(&request[..request.len() - 1]).unwrap();
            stream
        })
        .collect();
    // Until each has its place, a call can come first.
    let start = Instant::now();
    while send(address, &request).0 == 200 {
        assert!(start.elapsed() < Duration::from_secs(10));
    }
    // Only the first one waits until a place is free again.
    let start = Instant::now();
    for _ in 0..10 {
        assert_eq!(send(address, &request).0, 503);
    }
    assert!(start.elapsed() < Duration::from_secs(1));

    for mut stream in waiting.drain(..) {
        stream.write_all(&request[request.len() - 1..]).unwrap();
        stream.shutdown(Shutdown::Write).unwrap();
        assert_eq!(receive(stream).0, 200);
    }
    // The places are free again, at the latest when the server has noticed the end.
    let start = Instant::now();
    while send(address, &request).0 != 200 {
        assert!(start.elapsed() < Duration::from_secs(10));
        std::thread::sleep(Duration::from_millis(10));
    }
    ends_are_waited_for(address);
}

/// What a web page can do: a browser connects before it decides that the page may not ask, and leaves
/// the connection open. Such connections must not shut the owner's programs out.
#[test]
fn a_connection_without_a_request_takes_no_place() {
    let address = start();
    let request = post(call("echo", json!({ "text": "ab" })).to_string().as_bytes());
    let head = request.windows(4).position(|w| w == b"\r\n\r\n").unwrap();
    let mut open = Vec::new();
    for sent in [&b""[..], &request[..1], &request[..head + 3]] {
        for _ in 0..100 {
            let mut stream = TcpStream::connect(address).unwrap();
            stream.write_all(sent).unwrap();
            open.push(stream);
        }
        assert_eq!(send(address, &request).0, 200, "after {} bytes", sent.len());
    }
}

/// Up to the limit they may stay. One more, and the oldest has to go, whatever the others do.
#[test]
fn the_oldest_silent_connection_goes_first() {
    let address = start();
    let is_open = |stream: &TcpStream| {
        stream.set_nonblocking(true).unwrap();
        let read = (&*stream).read(&mut [0]);
        read.is_err_and(|e| e.kind() == ErrorKind::WouldBlock)
    };
    let connect = || TcpStream::connect(address).unwrap();
    let mut open: VecDeque<_> = (0..MAX_WAITING).map(|_| connect()).collect();
    // The server has accepted all of them once it has answered a later one, which had to end the first.
    let request = post(call("echo", json!({ "text": "ab" })).to_string().as_bytes());
    for _ in 0..3 {
        assert!(open.iter().all(is_open));
        assert_eq!(send(address, &request).0, 200);
        assert!(!is_open(&open.pop_front().unwrap()));
        assert!(open.iter().all(is_open));
        open.push_back(connect());
    }
}

/// The same with requests that the browser does send. They are refused, and the page does not hang up.
#[test]
fn a_refused_request_takes_no_place() {
    let address = start();
    let request = post(call("echo", json!({ "text": "ab" })).to_string().as_bytes());
    let page = [
        b"POST / HTTP/1.1\r\nOrigin: https://example.com\r\n",
        &request[17..],
    ]
    .concat();
    // Each of them ends only after a second. With places, that would add up to 5 seconds and more.
    let start = Instant::now();
    let mut open = Vec::new();
    for _ in 0..6 * MAX_CONNECTIONS {
        let mut stream = TcpStream::connect(address).unwrap();
        stream.write_all(&page).unwrap();
        let mut answer = [0; 12];
        stream.read_exact(&mut answer).unwrap();
        assert_eq!(&answer, b"HTTP/1.1 403");
        open.push(stream);
    }
    assert_eq!(send(address, &request).0, 200);
    assert!(start.elapsed() < Duration::from_secs(4));
}

/// These have their answers, but the server does not know yet that they have read them. A program that
/// makes one call after the other can meet such ends of its own calls on a busy computer.
#[test]
fn a_call_waits_for_the_ends_of_others() {
    ends_are_waited_for(start());
}

fn ends_are_waited_for(address: SocketAddr) {
    let body = call("echo", json!({ "text": "ab" })).to_string();
    let request = post(body.as_bytes());
    let ends: Vec<_> = (0..MAX_CONNECTIONS)
        .map(|_| {
            let mut stream = TcpStream::connect(address).unwrap();
            stream.write_all(&request).unwrap();
            let mut answer = Vec::new();
            stream.read_to_end(&mut answer).unwrap();
            assert!(answer.starts_with(b"HTTP/1.1 200"));
            stream
        })
        .collect();
    let later = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(200));
        drop(ends);
    });
    let start = Instant::now();
    assert_eq!(send(address, &request).0, 200);
    let time = start.elapsed();
    assert!(
        time < Duration::from_secs(1),
        "a free place is taken at once"
    );
    later.join().unwrap();
}

/// The last of these wait for more than 2 seconds, but places become free all the time.
#[test]
fn many_slow_calls_are_all_answered() {
    let address = start();
    let request = post(
        call("wait", json!({ "length": 900 }))
            .to_string()
            .as_bytes(),
    );
    std::thread::scope(|scope| {
        let send = || scope.spawn(|| send(address, &request).0);
        let callers: Vec<_> = (0..4 * MAX_CONNECTIONS).map(|_| send()).collect();
        for caller in callers {
            assert_eq!(caller.join().unwrap(), 200);
        }
    });
}

#[test]
fn id_length() {
    let ask = |id: Value| {
        let mut call = call("echo", json!({ "text": "" }));
        call["id"] = id;
        serde_json::from_slice::<Value>(&handle(&Texts::default(), call.to_string().as_bytes()))
            .unwrap()
    };
    let longest = json!("ä".repeat(MAX_ID_CHARS));
    assert_eq!(ask(longest.clone())["id"], longest);
    let too_long = ask(json!("ä".repeat(MAX_ID_CHARS + 1)));
    assert_eq!(
        (error_code(&too_long), &too_long["id"]),
        (Some(-32600), &Value::Null)
    );
    assert_eq!(ask(json!(u64::MAX))["id"], json!(u64::MAX));
}

#[test]
fn calls_that_make_no_sense() {
    let service = Texts::default();
    for (body, code) in [
        ("", -32700),
        ("{", -32700),
        ("\u{0}", -32700),
        (
            r#"{"jsonrpc":"2.0","id":1,"method":"echo","params":{"text":""}} x"#,
            -32700,
        ),
        (
            r#"[{"jsonrpc":"2.0","id":1,"method":"echo","params":{"text":""}}] x"#,
            -32700,
        ),
        ("7", -32600),
        (r#"{"id":1,"method":"echo","params":{"text":""}}"#, -32600),
        (
            r#"{"jsonrpc":"1.0","id":1,"method":"echo","params":{"text":""}}"#,
            -32600,
        ),
        // Without an ID nobody could tell which call the answer belongs to.
        (
            r#"{"jsonrpc":"2.0","method":"echo","params":{"text":""}}"#,
            -32600,
        ),
        (
            r#"{"jsonrpc":"2.0","id":null,"method":"echo","params":{"text":""}}"#,
            -32600,
        ),
        (
            r#"{"jsonrpc":"2.0","id":1.5,"method":"echo","params":{"text":""}}"#,
            -32600,
        ),
        (
            r#"{"jsonrpc":"2.0","id":1,"id":2,"method":"echo","params":{"text":""}}"#,
            -32600,
        ),
        (
            r#"{"jsonrpc":"2.0","id":1,"method":"echo","params":{"text":""},"more":1}"#,
            -32600,
        ),
        (r#"{"jsonrpc":"2.0","id":1,"method":"none"}"#, -32601),
        (r#"{"jsonrpc":"2.0","id":1,"method":"echo"}"#, -32602),
        (
            r#"{"jsonrpc":"2.0","id":1,"method":"echo","params":[""]}"#,
            -32602,
        ),
        (r#" [["2.0",1,"echo",{"text":""}]]"#, -32600),
        (
            r#"{"jsonrpc":"2.0","id":1,"method":"echo","params":{"text":1}}"#,
            -32602,
        ),
        (
            r#"{"jsonrpc":"2.0","id":1,"method":"echo","params":{"text":"","more":1}}"#,
            -32602,
        ),
        (
            r#"{"jsonrpc":"2.0","id":1,"method":"echo","params":{"text":"","text":""}}"#,
            -32602,
        ),
    ] {
        let answer: Value = serde_json::from_slice(&handle(&service, body.as_bytes())).unwrap();
        let answer = answer.get(0).unwrap_or(&answer);
        assert_eq!(answer["jsonrpc"], "2.0");
        assert_eq!(error_code(answer).unwrap_or(0), code, "{body}: {answer}");
        let id = matches!(code, -32601 | -32602).then_some(1);
        assert_eq!(answer["id"], json!(id), "{body}: {answer}");
    }
    let answer = handle(&service, b"\"\xff\"");
    assert_eq!(
        error_code(&serde_json::from_slice(&answer).unwrap()),
        Some(-32700)
    );
    // Deep nesting does not overflow the stack.
    let deep = "[".repeat(MAX_REQUEST_BYTES);
    let answer = handle(&service, deep.as_bytes());
    assert_eq!(
        error_code(&serde_json::from_slice(&answer).unwrap()),
        Some(-32700)
    );
}

#[test]
fn other_computers_cannot_connect() {
    for address in ["0.0.0.0:0", "192.0.2.1:0", "[::]:0"] {
        assert!(Server::bind(address.parse().unwrap()).is_err(), "{address}");
    }
}

/// `curl` asks first before it sends a long body.
#[test]
fn a_caller_that_waits_for_permission_gets_it() {
    let address = start();
    let body = call("echo", json!({ "text": "ab" })).to_string();
    let request = String::from_utf8(post(body.as_bytes())).unwrap();
    let request = request.replacen("Host", "Expect: 100-continue\r\nHost", 1);
    let (head, body) = request.split_at(request.len() - body.len());
    let mut stream = TcpStream::connect(address).unwrap();
    stream.write_all(head.as_bytes()).unwrap();
    let mut go_on = [0; 25];
    stream.read_exact(&mut go_on).unwrap();
    assert_eq!(&go_on, b"HTTP/1.1 100 Continue\r\n\r\n");
    stream.write_all(body.as_bytes()).unwrap();
    assert_eq!(receive(stream).0, 200);
}

/// Each byte comes in time, but the answer never ends.
#[test]
fn a_caller_does_not_wait_for_ever_for_a_slow_answer() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let slow = listener.local_addr().unwrap();
    std::thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        // Ends after 10 seconds, so that a caller without a limit fails here and does not hang.
        for _ in 0..500 {
            let _ = stream.write_all(b" ");
            std::thread::sleep(Duration::from_millis(20));
        }
    });
    let asked = Instant::now();
    let limit = Duration::from_millis(500);
    let answer = call_within::<Value>(slow, "echo", json!({}), limit);
    assert!(matches!(answer, Err(CallError::Connection(_))));
    let took = asked.elapsed();
    assert!(took >= limit && took < 10 * limit, "{took:?}");

    let length: usize = ask(start(), "echo", json!({ "text": "ab" })).unwrap();
    assert_eq!(length, 2);
}
