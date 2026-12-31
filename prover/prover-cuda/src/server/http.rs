//! The part of HTTP/1.1 that one JSON request per connection needs.
use serde_json::Value;
use std::{
    io::{self, ErrorKind, Read, Write},
    net::{Shutdown, TcpStream},
    time::{Duration, Instant},
};

const MAX_HEAD: usize = 16 << 10;
/// For the whole head, however slowly its bytes arrive. Idle connections
/// would otherwise keep workers from others.
const HEAD_TIMEOUT: Duration = Duration::from_secs(5);
/// For a whole request body, and again for a whole response.
pub(super) const TIMEOUT: Duration = Duration::from_secs(30);
const LINGER: Duration = Duration::from_secs(1);

/// A response other than 200.
#[derive(Debug, PartialEq)]
pub(super) struct Failure {
    pub status: u16,
    pub body: Value,
    /// One additional header.
    pub header: Option<(&'static str, &'static str)>,
}
pub(super) fn failure(status: u16, message: impl Into<String>) -> Failure {
    Failure {
        status,
        body: serde_json::json!({"error": message.into()}),
        header: None,
    }
}
impl From<io::Error> for Failure {
    fn from(e: io::Error) -> Self {
        match e.kind() {
            ErrorKind::WouldBlock | ErrorKind::TimedOut => failure(408, "request timed out"),
            _ => failure(400, "connection failed"),
        }
    }
}

/// Every read and write counts against one deadline.
pub(super) struct Socket {
    stream: TcpStream,
    deadline: Instant,
}
impl Socket {
    pub fn new(stream: TcpStream) -> Self {
        Self {
            stream,
            deadline: Instant::now() + HEAD_TIMEOUT,
        }
    }
    pub fn restart(&mut self, timeout: Duration) {
        self.deadline = Instant::now() + timeout;
    }
    fn remaining(&self) -> io::Result<Option<Duration>> {
        let left = self.deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(ErrorKind::TimedOut.into());
        }
        Ok(Some(left))
    }
    pub fn respond(mut self, result: Result<Value, Failure>) -> io::Result<()> {
        self.restart(TIMEOUT);
        let (status, header, body) = match result {
            Ok(body) => (200, None, body),
            Err(e) => (e.status, e.header, e.body),
        };
        let reason = match status {
            200 => "OK",
            400 => "Bad Request",
            404 => "Not Found",
            405 => "Method Not Allowed",
            408 => "Request Timeout",
            413 => "Content Too Large",
            422 => "Unprocessable Content",
            503 => "Service Unavailable",
            _ => "Internal Server Error",
        };
        let body = body.to_string();
        let header = header.map_or_else(String::new, |(k, v)| format!("{k}: {v}\r\n"));
        let head = format!(
            "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\n\
             Content-Length: {}\r\nConnection: close\r\n{header}\r\n",
            body.len()
        );
        self.write_all(&[head.as_bytes(), body.as_bytes()].concat())?;
        // Closing with unread input would reset the connection and could
        // discard the response, for example after 413.
        self.stream.shutdown(Shutdown::Write)?;
        self.restart(LINGER);
        while self.read(&mut [0; 4096])? != 0 {}
        Ok(())
    }
}
impl Read for Socket {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.stream.set_read_timeout(self.remaining()?)?;
        self.stream.read(buf)
    }
}
impl Write for Socket {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.stream.set_write_timeout(self.remaining()?)?;
        self.stream.write(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.stream.flush()
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Head {
    pub method: String,
    /// Without the query.
    pub path: String,
    length: Option<u64>,
    expects_continue: bool,
}
impl Head {
    /// Read up to the blank line. Also returns the start of the body.
    pub fn read(input: &mut impl Read) -> Result<(Self, Vec<u8>), Failure> {
        let mut data = Vec::new();
        let mut chunk = [0; 4096];
        let mut seen = 0;
        loop {
            let n = match input.read(&mut chunk) {
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                n => n?,
            };
            if n == 0 {
                return Err(failure(400, "incomplete request"));
            }
            data.extend_from_slice(&chunk[..n]);
            let end = data[seen..].windows(4).position(|w| w == b"\r\n\r\n");
            if let Some(end) = end.map(|i| seen + i).filter(|&end| end <= MAX_HEAD) {
                let head = Self::parse(&data[..end])?;
                data.drain(..end + 4);
                return Ok((head, data));
            }
            if data.len() > MAX_HEAD {
                return Err(failure(400, "request head too large"));
            }
            seen = data.len().saturating_sub(3);
        }
    }

    fn parse(head: &[u8]) -> Result<Self, Failure> {
        let bad = |message: &str| failure(400, message);
        let head = std::str::from_utf8(head).map_err(|_| bad("request head is not UTF-8"))?;
        let mut lines = head.split("\r\n");
        // Includes a lone CR or LF.
        let control = |c: char| c.is_control() && c != '\t';
        if lines.clone().any(|line| line.contains(control)) {
            return Err(bad("control character in request head"));
        }
        let mut request = lines.next().unwrap_or_default().split(' ');
        let (Some(method), Some(target), Some("HTTP/1.1" | "HTTP/1.0"), None) = (
            request.next(),
            request.next(),
            request.next(),
            request.next(),
        ) else {
            return Err(bad("malformed request line"));
        };
        if method.is_empty() || !target.starts_with('/') {
            return Err(bad("malformed request line"));
        }
        let mut parsed = Self {
            method: method.into(),
            path: target.split('?').next().unwrap_or_default().into(),
            length: None,
            expects_continue: false,
        };
        for line in lines {
            let (name, value) = line
                .split_once(':')
                .ok_or_else(|| bad("malformed header"))?;
            if name.is_empty() || name.contains([' ', '\t']) {
                return Err(bad("malformed header"));
            }
            let value = value.trim_matches([' ', '\t']);
            if name.eq_ignore_ascii_case("content-length") {
                let digits = !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit());
                if !digits || parsed.length.is_some() {
                    return Err(bad("invalid Content-Length"));
                }
                // Digits fail to parse only above the largest length.
                parsed.length = Some(value.parse().unwrap_or(u64::MAX));
            } else if name.eq_ignore_ascii_case("transfer-encoding") {
                return Err(bad(
                    "Transfer-Encoding is not supported, send Content-Length",
                ));
            } else if name.eq_ignore_ascii_case("expect") {
                parsed.expects_continue = value.eq_ignore_ascii_case("100-continue");
            }
        }
        Ok(parsed)
    }

    /// Check the announced length against `limit`, then read exactly that much.
    pub fn body(
        &self,
        socket: &mut (impl Read + Write),
        mut start: Vec<u8>,
        limit: usize,
    ) -> Result<Vec<u8>, Failure> {
        let length = self
            .length
            .ok_or_else(|| failure(400, "missing Content-Length"))?;
        let length = usize::try_from(length)
            .ok()
            .filter(|&n| n <= limit)
            .ok_or_else(|| failure(413, format!("body exceeds {limit} bytes")))?;
        start.truncate(length);
        let rest = length - start.len();
        if self.expects_continue && rest > 0 {
            socket.write_all(b"HTTP/1.1 100 Continue\r\n\r\n")?;
        }
        // Grows with the received bytes, not with the announced length.
        if socket.take(rest as u64).read_to_end(&mut start)? != rest {
            return Err(failure(400, "incomplete body"));
        }
        Ok(start)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Returns one byte at a time and records what is written.
    struct Drip<'a>(&'a [u8], Vec<u8>);
    impl Read for Drip<'_> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let n = self.0.len().min(1);
            self.0.read(&mut buf[..n])
        }
    }
    impl Write for Drip<'_> {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.1.write(buf)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn status(head: &str) -> Result<Head, u16> {
        Head::parse(head.as_bytes()).map_err(|e| e.status)
    }

    #[test]
    fn fragments_and_extra_bytes_do_not_change_the_request() {
        let raw = b"POST /wrap?a=b HTTP/1.1\r\nHost: x\r\ncontent-length:  4 \r\n\
                    Expect: 100-Continue\r\n\r\n{12}GET / HTTP/1.1\r\n\r\n";
        for mut input in [Drip(raw, vec![]), Drip(&[], vec![])] {
            let whole = input.0.is_empty();
            let (head, start) = if whole {
                Head::read(&mut &raw[..]).unwrap()
            } else {
                Head::read(&mut input).unwrap()
            };
            assert_eq!((&*head.method, &*head.path), ("POST", "/wrap"));
            assert_eq!(head.body(&mut input, start, 4).unwrap(), b"{12}");
            // Nothing to wait for when the body came with the head.
            assert_eq!(input.1.is_empty(), whole);
        }
    }

    #[test]
    fn the_head_has_its_own_deadline() -> io::Result<()> {
        let listener = std::net::TcpListener::bind("127.0.0.1:0")?;
        let mut client = TcpStream::connect(listener.local_addr()?)?;
        let mut socket = Socket::new(listener.accept()?.0);
        let left = socket.remaining()?.unwrap();
        assert!(left <= HEAD_TIMEOUT && HEAD_TIMEOUT < TIMEOUT);
        client.write_all(b"GET / HTTP/1.1\r\n")?;
        // Bytes that arrive do not extend the deadline.
        socket.restart(Duration::from_millis(20));
        assert_eq!(Head::read(&mut socket).unwrap_err().status, 408);
        assert!(socket.remaining().is_err());
        client.write_all(b"GET / HTTP/1.1\r\n\r\n")?;
        socket.restart(TIMEOUT);
        assert!(Head::read(&mut socket).is_ok());
        Ok(())
    }

    #[test]
    fn malformed_heads_are_rejected() {
        assert!(status("GET /health HTTP/1.0").is_ok());
        for bad in [
            "",
            "GET",
            "GET /",
            "GET  / HTTP/1.1",
            "GET / HTTP/1.1 ",
            "GET / HTTP/2",
            "GET http://x/ HTTP/1.1",
            " / HTTP/1.1",
            "GET / HTTP/1.1\r\nno colon",
            "GET / HTTP/1.1\r\n: empty",
            "GET / HTTP/1.1\r\nHost : x",
            "GET / HTTP/1.1\r\nA: b\r\n folded: c",
            "GET / HTTP/1.1\nHost: x",
            "GET / HTTP/1.1\r\nA: b\0",
            "GET / HTTP/1.1\r\nContent-Length: ",
            "GET / HTTP/1.1\r\nContent-Length: +1",
            "GET / HTTP/1.1\r\nContent-Length: -1",
            "GET / HTTP/1.1\r\nContent-Length: 1, 1",
            "GET / HTTP/1.1\r\nContent-Length: 1\r\nContent-Length: 1",
            "GET / HTTP/1.1\r\nTransfer-Encoding: chunked",
        ] {
            assert_eq!(status(bad), Err(400), "{bad:?}");
        }
        assert_eq!(Head::parse(b"GET /\xff HTTP/1.1").unwrap_err().status, 400);
        for long in [vec![b'a'; MAX_HEAD + 1], vec![b'a'; 10]] {
            assert_eq!(Head::read(&mut &long[..]).unwrap_err().status, 400);
        }
    }

    #[test]
    fn length_is_checked_before_the_body_is_read() {
        let body = |length: &str, data: &[u8]| {
            let head = status(&format!("POST / HTTP/1.1{length}")).unwrap();
            let mut input = Drip(data, vec![]);
            let result = head.body(&mut input, vec![], 8).map_err(|e| e.status);
            (result, data.len() - input.0.len())
        };
        let length = |n: &str| format!("\r\nContent-Length: {n}");
        assert_eq!(body("", b"{}"), (Err(400), 0));
        assert_eq!(body(&length("9"), &[0; 9]), (Err(413), 0));
        assert_eq!(body(&length(&"9".repeat(40)), &[0; 9]), (Err(413), 0));
        assert_eq!(body(&length("8"), &[0; 9]), (Ok(vec![0; 8]), 8));
        assert_eq!(body(&length("8"), &[0; 7]), (Err(400), 7));
        assert_eq!(body(&length("0"), &[]), (Ok(vec![]), 0));
    }
}
