# Oak networking

Write the server handler and client in Oak, describe an RPC service in a
`.proto` file, and generate its Oak method bindings. One server can handle
gRPC over HTTP/2 and serve HTTP/1.1, HTTP/2, and HTTP/3 routes. Applications
can also use TCP, UDP, and bidirectional QUIC streams directly.

## Packages

| Import | Use |
| --- | --- |
| `net` | Parse and format IPs, split and join socket endpoints, and resolve hosts and services |
| `net/http` | HTTP clients, servers, requests, responses and streaming downloads |
| `net/http/httptest` | Exercise an HTTP handler and inspect its response |
| `net/grpc`, `net/grpc/grpctest` | RPC channels, streams, unary client stubs, and handler tests |
| `net/tcp`, `net/udp`, `net/quic` | TCP listeners, UDP datagrams, and QUIC connections |
| `net/stream`, `net/tls`, `net/status` | Byte-stream I/O, TLS version selection, and shared error codes |
| `protobuf` | Protobuf wire encoding and decoding |

These are standard library imports. A plain HTTP application can use
`import("net/http")` directly. The public Oak sources live in
[stdlib/net](../../stdlib/net/). Go's HTTP packages informed the paths.
Deno's native HTTP server and HTTP utilities also expose HTTP as its own
application interface. [Go HTTP](https://pkg.go.dev/net/http) ·
[Go HTTP testing](https://pkg.go.dev/net/http/httptest) · [Deno HTTP](https://docs.deno.com/runtime/fundamentals/http_server/)

## Build and run

From the repository root, build the compiler, the native networking archive
and the Oak HTTP client. This requires Go and a host C toolchain.

```sh
make -C lib/net
./build/oakcurl --help
./build/oak run examples/networking/server
```

The compiler finds `oak-libs/<os>/<arch>/liboaknet.a` beside its executable.
To add the host archive to an existing compiler from this revision, run
`make -C lib/net native OAK=/absolute/path/to/oak`. Compiled application
binaries can be run on their own.

In a second terminal, run the Oak client. It encodes the text `Oak`, calls the
generated unary method, checks the decoded reply, and exits with status zero.
The same listener serves an HTTP health route. An independent gRPC client can
use the checked-in schema.

```sh
./build/oak run examples/networking/client
./build/oakcurl http://127.0.0.1:50051/healthz
grpcurl -plaintext -import-path examples/networking -proto echo.proto \
  -d '{"text":"hello"}' 127.0.0.1:50051 oak.echo.v1.Echo/Unary
```

The example exercises all four gRPC call shapes. `Echo/Twice` streams two
responses to one request, `Echo/Last` returns the last message in a client
stream, and `Echo/Chat` echoes messages bidirectionally. [Echo handler](../../examples/networking/echo/echo.oak) ·
[Oak client](../../examples/networking/client/main.oak) · [Schema](../../examples/networking/echo.proto)

## Add a service

Import `net/grpc` and `net/http` in the service. Applications migrating from
the original `lib/rpc` prototype can remove its `require` and `replace`
lines, update package imports using the table above, and regenerate their
bindings. Network errors use `net/status.Code`.

Run the generator from `lib/net/native`. Each service gets an importable
package under the output directory. Multiple `-I` flags supply additional
schema import roots. `make -C lib/net generate` regenerates the Echo and Health examples.

```sh
go run ./cmd/oak-rpc-gen -I /path/to/app/proto -out /path/to/app/gen echo.proto
```

Unary bindings take a reusable channel, a serialized request, caller-owned
response storage, and a timeout in milliseconds. They return the response
length or a canonical gRPC status. Use `try` inside a `Result`-returning
function to propagate errors.

```oak
call: (channel: grpc.Channel, message: []u8): Result[Bool, status.Code] {
  buffer: [1024]u8
  size: u32 = try svc_echo.call_unary(channel, message, span(&buffer), u32(1500))
  .Ok(size > u32(0))
}
```

Generated field accessors cover proto3 `string`, `bytes`,
`bool`, `uint32`, `uint64`, `int32`, `int64`, `sint32`, and `sint64` fields
on request and response messages. They also cover the six fixed-width
types. Oak maps `fixed32` and `fixed64` to `u32` and `u64`, `sfixed32` and
`sfixed64` to `i32` and `i64`, and `float` and `double` to `f32` and `f64`.
The fixed-width accessors read and write little-endian payloads. They preserve
floating-point bit patterns, including negative zero and NaN payloads.
The generator selects the wire encoding from the schema. For example,
`-1` takes ten payload bytes in an `int32` field and one in a `sint32` field.
Writers return the absolute next output offset. String and bytes readers return
a window into the input. The caller retains its storage. A missing scalar gets
its proto3 default, and duplicate singular fields use the last matching
occurrence.

Singular proto3 enum fields get a distinct Oak type with an `i32` member
named `number`. Compare values directly with the generated names. Aliases
with the same number compare equal. A reader can forward an unknown value
to a newer peer by passing it straight to the generated writer.

```oak
serving: (reply: []u8): Result[Bool, protobuf.Error] {
  state: health.EnumHealthCheckResponse_ServingStatus = try health.get_healthcheckresponse_status(reply)
  .Ok(state == health.EnumHealthCheckResponse_ServingStatus_SERVING)
}
```

Here `health` is the import alias for the generated `svc_health` package.
Enum types belong to the generated service package. Use `.number` when
moving a value between independently generated packages.
[Health bindings](../../examples/networking/svc_health/service.oak) · [Protobuf enum semantics](https://protobuf.dev/programming-guides/enum/)

Declaring one of these fields `optional` adds a `has_` accessor. For example,
`svc_echo.has_message_sequence(src)` returns `.Ok(false)` for an omitted
sequence and `.Ok(true)` after `put_message_sequence(dst, offset, u32(0))`.
When building a new message, skip the writer to leave the field absent.
Each `has_` or `get_` call scans the whole input, including trailing fields.
For a single pass over many fields, advance with `protobuf.read(src, offset)`
and its returned `next` offset.
[Echo schema](../../examples/networking/echo.proto) · [Protobuf field presence](https://protobuf.dev/programming-guides/field_presence/)

For a proto3 `repeated string` or `repeated bytes` field, call its generated
`put_` function once per element, passing the offset returned by the previous
write. To read Echo labels, start with `svc_echo.next_message_labels(src, u32(0))`
and pass `field.next` on each subsequent call. Each `.Ok(.Some(field))` gives
one element in wire order, including empty elements. Read its bytes with
`subslice(src, field.start, field.size)` while the input buffer is available.
This takes one pass for the selected field and uses no list or payload copies.
String readers validate each selected element as UTF-8. Byte readers accept
arbitrary data. A read stops at the next match. Drain the iterator to
`.Ok(.None)` to check the framing of the remaining input.

Run `oak test --run '^TestRepeatedEcho$' examples/networking` for a generated
client test that writes interleaved string and byte fields, checks the request
against an in-memory peer, and iterates its reply. To replay fragmented input,
run `oak test --sim '^SimRepeatedChunks$' --seed 42 examples/protobuf`.
[Echo application test](../../examples/networking/repeated_test.oak) · [Protobuf repeated elements](https://protobuf.dev/programming-guides/encoding/#repeated-elements)

Service methods also accept externally serialized protobuf messages. Applications
using maps, other repeated field types, oneofs, closed enums, or nested messages
supply their own message codecs. The Oak field reader
handles wire types 0, 1, 2, and 5 and reports deprecated groups as unsupported.
[Generated example](../../examples/networking/svc_echo/service.oak) · [Protobuf wire format](https://protobuf.dev/programming-guides/encoding/)

For a hand-written codec, `protobuf.put_sint32(dst, offset, field, value)`
and `protobuf.get_sint32(src, field)` use the same interface as their
`int32`, `int64`, and `sint64` counterparts. A short destination yields `NoSpace`
before any bytes are written. From the repository root, replay updates across
concatenated messages with `oak test --sim SignedFieldMerge --seed 42 examples/protobuf`.
For optional fields, replay fragmented input with `oak test --sim PresenceChunks --seed 42 examples/protobuf`.
Run `oak test --run '^TestHealthEnum$' examples/networking` to exercise a
generated gRPC health client with an in-memory peer that returns both known
and future status values. [Application test](../../examples/networking/health_test.oak)

## Test your application

Put a `*_test.oak` file beside your application and import the fixture for the protocol. Pass
the same handler your server passes to `http.serve`. This example calls the
echo service's health route and checks its HTTP status and body. It runs
in-process with caller-owned buffers and uses no listening port.

```oak
package main

import(testing)
import("bytes")
import("example.com/networking/echo")
import("net/http/httptest")

TestHealth: (): () {
  dst: [3]u8
  ok: Bool = httptest.call(echo.handle, "GET", "/healthz", str_bytes(""), span(&dst)) ?
    | .Ok(r) => r.status == u32(200) && r.size == u32(3) && bytes.equal(view(&dst), str_bytes("ok\n"))
    | .Err(code) => false
  test_check(ok, u32(201))
}
```

After building the native archive, run the package's tests with `oak test .`.
The example application also shows a generated client receiving a success
and a permission error, and a streaming handler property that can be replayed
by seed. From the repository root, run the example with these commands.

```sh
make -C lib/net
./build/oak test examples/networking
./build/oak test --run '^TestUDP(Connected|Batch)Echo$' examples/networking
./build/oak test --run '^PropertyChatPreservesMessages$' --seed 42 --runs 100 examples/networking
```

| Test subject | Fixture |
| --- | --- |
| HTTP handler | `httptest.call(handler, verb, target, body, dst)` returns status and byte count. For headers, create an exchange with `httptest.request`, set `request_header`, call `run`, and inspect `response` and `response_header`. |
| Unary gRPC handler | `grpctest.unary(handler, method, message, dst)` checks that a successful handler returned exactly one reply and propagates the final RPC status. |
| Streaming gRPC handler | Create an exchange with `grpctest.stream(method)`, `enqueue` each input message, then `run` the handler. The input ends after the last queued message. Call `receive` to inspect each reply and its final status. |
| Unary gRPC client | Pass the channel from `grpctest.stub_unary(method, expected, reply, code)` to your own client function or generated binding. The stub checks the method and request bytes on every call. Release it with `grpc.close`. |
| UDP client | Bind a loopback server on port zero, dial its assigned port, and echo single datagrams or batches. The batch test checks empty payloads, partial completion, and truncation. [Runnable Oak tests](../../examples/networking/udp_test.oak) |
| Live clients and servers | Bind to `127.0.0.1:0`, get the assigned port from the listener, and connect a peer using the desired protocol. The integration suite demonstrates this for streaming gRPC, protocol negotiation, certificate validation and sockets. |

Call the fixture package’s `close` when finished with a manually created exchange. The
single-call handler helpers release their exchanges automatically.
[Runnable application tests](../../examples/networking/handler_test.oak) · [Loopback integration tests](native/interop_test.go)

## Choose a transport

| Oak entry point | Wire behavior |
| --- | --- |
| `http.listen(address)` | HTTP/1.1 and cleartext HTTP/2 on TCP, including gRPC |
| `http.listen_tls(address, cert, key)` | HTTPS on TCP with HTTP/1.1 or HTTP/2 and TLS 1.2 or 1.3 |
| `http.listen_all(address, cert, key)` | HTTPS on TCP plus HTTP/3 on the same numbered UDP port, with Alt-Svc advertising HTTP/3 |
| `http.client(protocol, version, roots)` | Select `.Negotiate` for HTTP/1.1 or HTTP/2 over TLS, or select `.Http11`, `.Http2`, or `.Http3`. Select `.Negotiate`, `.Tls12`, or `.Tls13`. Responses report the negotiated versions |
| `grpc.connect(target)` / `grpc.connect_tls(target, roots)` | Reusable gRPC channel over authenticated TLS. `connect_plaintext` selects cleartext HTTP/2 |
| `tcp.listen` / `tcp.dial` | TCP byte streams. `listen_tls` and `dial_tls` add TLS |
| `udp.bind` | Datagram socket. `receive_from` returns payload and sender-address lengths. Pass the numeric sender address to `send_to` to reply |
| `udp.dial` | Datagram socket for one peer. Use `send` and `receive` for individual packets, or `send_batch` and `receive_batch` for bursts |
| `quic.listen` / `quic.dial` | QUIC connection with a caller-selected ALPN identifier and TLS 1.3. Open or accept bidirectional streams |
| `stream.read` / `stream.write` | Shared TCP and QUIC stream I/O. Check the byte count for short reads and writes. A zero-byte read into a nonempty buffer signals EOF |

Server certificate and key arguments are PEM file paths. An empty client
`roots` string selects system roots. A PEM path supplies a private trust
store. Certificate chains and hostnames are verified. An explicit TLS
version or trust store on the HTTP client requires an HTTPS URL. HTTP/3 uses
QUIC and TLS 1.3. Standard gRPC clients use the HTTP/2 listener.
[HTTP/3 server](https://quic-go.net/docs/http3/server/) · [gRPC wire protocol](https://github.com/grpc/grpc/blob/master/doc/PROTOCOL-HTTP2.md)

## Addresses and name resolution

`import("net")` gives TCP, UDP, QUIC, and HTTP applications the same address
helpers. Use `net.join_port(host, port, dst)` for a numeric port (0–65535) or
`net.join_host_port(host, service, dst)` for text such as `"https"`. Both
bracket IPv6 hosts, including a scope such as `fe80::1%en0`. Pass an
unbracketed host as input. `net.split_host_port(text, host_dst, port_dst)`
returns the two byte counts and preserves service names, empty fields, and
IPv6 scopes. These operations follow Go's host/port syntax. [Go net](https://pkg.go.dev/net#SplitHostPort)

```oak
answers: [8]net.IP
n: u32 = try net.lookup_ip("localhost", .Any, span(&answers), u32(1000))
text: [39]u8
size: u32 = try net.format_ip(answers[0], span(&text))
```

`lookup_ip` returns one or more addresses in resolver order. Use `.IPv4` or
`.IPv6` to select a family. Numeric literals skip DNS. Lookup presents
IPv4-mapped addresses as IPv4. `parse_ip` preserves a literal's family,
including IPv4-mapped IPv6. A `net.IP` holds an unscoped address in 20
bytes and can be copied by value. Use `net.is_ipv4` and `net.is_ipv6`
to inspect it. The longest formatted value fits in 39 bytes. Family filtering
applies to the unmapped DNS answers before checking caller capacity.

`net.ip_from_bytes(src)` decodes exactly 4 or 16 octets in network byte order.
`net.ip_to_bytes(ip, dst)` writes the same representation and returns the byte
count. Both operations use caller storage and preserve IPv4-mapped IPv6 as 16
bytes. A short write returns `.ResourceExhausted` with the destination intact.
[Binary address tests](../../examples/networking/ip_bytes_test.oak)

`net.is_loopback`, `net.is_private`, `net.is_link_local_unicast`,
`net.is_link_local_multicast`, `net.is_interface_local_multicast`, and
`net.is_unspecified` classify an IP by value without allocating. For example,
`::ffff:127.0.0.7` is both IPv6 and loopback. The two unspecified addresses
are `0.0.0.0` and `::`. [Go address classification](https://pkg.go.dev/net/netip#Addr.IsLoopback)

Localhost and single-label names use the Go resolver in the SDK. A `.local`
hostname can be parsed in a URL. The SDK uses the `netgo` build tag, so names
available only through the system mDNS service may require a custom resolver. IPv6 socket endpoints retain their interface zone, while
`url.url_parse` follows the generic URI grammar and rejects a zone in a
bracketed host. [IPv6 zone identifiers](https://www.rfc-editor.org/rfc/rfc9844.html#section-3)

`net.lookup_port(.Tcp, "https", timeout_ms)` looks up a service port, and
`.Udp` selects the UDP service table. Lookups return `.NotFound` for a
missing address or service and `.DeadlineExceeded` on timeout. A malformed
endpoint returns `.InvalidArgument`. An undersized address array or text
buffer returns `.ResourceExhausted` and leaves the destination intact.

To test code that resolves names, pass `net.lookup_ip` as a function.
The example substitutes a resolver that supplies a fixed address or a
`.NotFound` result. The live socket tests use `net.join_port` with the port
assigned by the OS. [Oak application tests](../../examples/networking/address_test.oak) · [TCP, UDP and QUIC example](native/testdata/sockets.oak)

### Numeric socket endpoints

A client that talks to one UDP server can select its peer once. `udp.dial`
accepts a hostname or numeric endpoint, including bracketed IPv6 with an
interface zone. Its timeout covers name resolution and local socket setup.
The first datagram goes on the wire when the client calls `udp.send` or `udp.send_batch`.

```oak
ping: (address: string, dst: [*]u8): Result[u32, status.Code] {
  socket: udp.Socket = try udp.dial(address, u32(1000))
  reply: Result[u32, status.Code] = udp.send(socket, str_bytes("ping"), u32(1000)) ?
    | .Ok(sent) => udp.receive(socket, dst, u32(1000))
    | .Err(e) => .Err(e)
  udp.close(socket)
  reply
}
```

The OS filters incoming datagrams by peer on a dialed socket. On a bound
socket, `udp.receive` accepts a datagram from any sender. Each successful
`udp.receive` consumes one packet, including a zero-byte packet. An oversized packet
is consumed and returns `.ResourceExhausted` with the destination intact.
Calling `send` on a bound socket or `send_to` on a dialed socket returns
`.FailedPrecondition`. The compiled loopback example runs both socket modes.
[Oak example](native/testdata/sockets.oak) · [Go UDP connections](https://pkg.go.dev/net#DialUDP) · [Rust UDP peer selection](https://doc.rust-lang.org/std/net/struct.UdpSocket.html#method.connect)

For bursts on a dialed socket, allocate one byte buffer and one `u32` length
per packet. Each slot starts at `i * width`. The buffer must hold
`width * len(sizes)` bytes, and a call accepts up to `udp.MAX_BATCH` (32)
slots. On send, each length selects the prefix of its slot to transmit.
A zero length sends an empty datagram. On receive, each length reports the
full payload size, and the slot stores the first `min(size, width)` bytes.
A size greater than the slot width tells the caller the datagram was truncated.

Both calls return the number of packets completed under one deadline. An empty
batch succeeds with zero. A nonempty receive can return as soon as one packet
arrives. After a short success, advance the length slice by the returned count
and the byte slice by `count * width`. An error means this call completed zero
packets. The Oak test demonstrates the retry loop and checks slot padding.
[Runnable batch echo](../../examples/networking/udp_test.oak)

Linux sends and receives multiple queued packets per system call with
stack-allocated message vectors. The portable implementation sends packets in
order and returns one per receive, reusing up to 64 KiB of per-socket scratch
space to measure the full datagram. [Linux sendmmsg](https://man7.org/linux/man-pages/man2/sendmmsg.2.html) · [Linux recvmmsg](https://man7.org/linux/man-pages/man2/recvmmsg.2.html)

`net.AddrPort` holds a `net.IP` and a `u16` port. Parse a numeric peer once,
then pass it directly to UDP on every send. This example uses a bound socket.

```oak
peer: net.AddrPort = try net.parse_addr_port("127.0.0.1:9000")
sent: u32 = try udp.send_to_addr_port(socket, peer, str_bytes("ping"), u32(1000))
```

IPv6 requires brackets, as in `[::1]:9000`. Ports accept decimal digits
from 0 to 65535, including leading zeros. Hostnames and service names use
the resolution functions above. `net.format_addr_port(peer, dst)` writes
canonical text into caller storage. A 47-byte buffer covers every unscoped peer.
[Go numeric socket address syntax](https://pkg.go.dev/net/netip#ParseAddrPort)

For scoped IPv6 such as `[fe80::1%en0]:9000`, use `net.parse_scoped_addr_port(text)`.
The result holds the peer and a half-open byte range into the original string.
The range is empty for unscoped peers. The plain parser returns `.InvalidArgument`
when the text includes a zone. This echo works with either kind of sender.

```oak
payload: [1200]u8
zone: [64]u8
packet: udp.PeerPacket = try udp.receive_from_addr_port(socket, span(&payload), span(&zone), u32(1000))
data: []u8 = view(&payload)
name: []u8 = view(&zone)
scope_bytes: []u8 = name[u32(0):packet.zone_size]
scope: string = str_from_utf8(scope_bytes)
sent: u32 = try udp.send_to_scoped_addr_port(socket, packet.peer, scope, data[u32(0):packet.size], u32(1000))
```

Choose the payload and zone capacities for the application. An undersized
buffer consumes that datagram and returns `.ResourceExhausted` with both
buffers intact. `net.format_scoped_addr_port(peer, zone, dst)` adds a percent
sign and the UTF-8 zone bytes to the formatted IPv6 peer. Run
`build/oak test --fuzz '^FuzzAddrPort$' --seed 73 --runs 3000 examples/networking`
to replay the address and port round-trip test. [Oak tests](../../examples/networking/addr_port_test.oak) · [UDP loopback example](native/testdata/sockets.oak)

### CIDR prefixes

```oak
lan: net.Prefix = try net.parse_prefix("192.168.1.199/24")
peer: net.IP = try net.parse_ip("192.168.1.7")
on_lan: Bool = net.prefix_contains(lan, peer)
text: [43]u8
n: u32 = try net.format_prefix(net.prefix_masked(lan), span(&text))
// text[0:n] holds "192.168.1.0/24".
```

`net.prefix_from(ip, bits)` constructs a prefix from an existing IP. Both constructors
preserve host bits. Read them back with `net.prefix_addr` and `net.prefix_bits`.
`net.prefix_masked` clears the host bits, and `net.prefix_overlaps(a, b)` checks whether
two prefixes share any address. Membership and overlap use fixed-size values.
An IPv4-mapped IPv6 address belongs to the IPv6 family for both operations.
Each family's `/0` covers that entire family. A zero-initialized `Prefix` is invalid
and matches nothing. [Go prefix semantics](https://pkg.go.dev/net/netip#Prefix)

Prefix text requires an unscoped IP and a decimal width from 0 to 32 for IPv4
or 0 to 128 for IPv6. Leading zeros, signs and out-of-range widths return
`.InvalidArgument`. An undersized output returns `.ResourceExhausted` and
preserves the whole buffer. To replay a client choosing the longest matching
route as entries change, run `build/oak test --run '^PropertyCidrRouteEdits$' --seed 42 --runs 200 examples/networking`.
[CIDR tests](../../examples/networking/prefix_test.oak)

## GET, POST, and fixed-size buffers

Create an HTTP client once and share it across requests so the transport can
reuse connections. Supply your own response storage and timeout in milliseconds.

```oak
buf: [8192]u8
get_reply: http.Response = try http.get(agent, url, span(&buf), u32(5000))
post_reply: http.Response = try http.post(agent, url, "application/json", str_bytes("{\"ok\":true}"), span(&buf), u32(5000))
```

`get`, `post`, and `fetch` commit the response bytes on success. Read the
first `reply.size` bytes before reusing the buffer. For a hot loop where the
caller can discard partial output on error, `http.fetch_into(agent, method,
url, media, body, dst, timeout_ms)` reads directly into `dst`. Its response
limit is the size of that destination. For ordinary responses whose declared length exceeds the limit, the client
can return `.ResourceExhausted` before reading the body. A buffered POST can borrow its input
during the call. A replay or an early response can require an owned copy.

For larger or unknown-length POSTs, call `http.start_upload`, then
`http.write_upload` for each chunk. Each successful write consumes the whole
chunk, so the producer can immediately refill it. `http.finish_upload`
consumes the upload and returns a streamed response. An early HTTP response
can interrupt a write; finish to retrieve its status, or call
`http.cancel_upload` to abandon it. Streaming uploads return redirects to
the caller. On the server, `http.read_body_chunk` fills a reusable buffer
and returns zero at EOF. One deadline covers upload and response reads.
[Oak upload client](native/testdata/client.oak) · [Oak receiving handler](native/testdata/server.oak)

## HEAD and response fields

A handler can pass the same representation to `http.respond` for GET and
HEAD. An ordinary buffered GET announces the byte count. HEAD sends the
metadata and skips the body write, even for representations above 4 MiB.
A HEAD handler that already knows the size can set `Content-Length` with
`http.response_header` and pass an empty body. A nonempty body for 204, 205,
or 304 returns `.InvalidArgument` before the response is committed. The
handler can still send a valid reply. HEAD, 204, and 304 replies omit declared
trailers. [HTTP HEAD](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.2) · [Content-Length rules](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.6)

`http.response_header` replaces the values for a field.
`http.add_response_header` appends a value to a repeatable field such as
`Set-Cookie`. After `http.open_response` or `http.finish_upload`, look up
a field directly using `http.read_response_header(reply.body, name, index, dst)`.
Names are case-insensitive and the first value has index zero. An empty value
returns `.Ok(0)`, an absent value returns `.NotFound`, and a short
destination returns `.ResourceExhausted` with the buffer intact. Invalid field
names return `.InvalidArgument`.
`httptest.response_header_at` provides the same lookup for handler tests.
[Oak example](../../examples/networking/handler_test.oak)

## Request and stream lifetimes

- `http.serve(server, handler)` dispatches one Oak handler at a time. A long
  stream occupies that loop until its handler returns. `http.accept` exposes
  individual requests for applications managing their own dispatch.
- Match routes with `http.matches`, read the method, target, headers, or
  body, then call `http.respond` or `http.text`. A handler passed to
  `serve` that returns early completes with an error. Direct `accept`
  callers complete every request explicitly.
- For a unary server, use the generated method predicate, `grpc.read_unary`,
  and `grpc.reply`. Reading a unary request requires exactly one message.
  `grpc.finish(req, code, detail)` sends an explicit final status.
- A generated server-streaming method accepts one request and returns a stream
  ready to read. A generated client-streaming method provides an opener and a
  finisher. The finisher half-closes, reads the single reply and final status,
  and releases the stream on success or failure.
- For bidirectional clients, open the generated stream, send and receive as the
  service schema requires, call `grpc.close_send` to half-close, read the
  final status, then call `grpc.close_stream` to release the handle. Releasing
  a live client stream cancels it. Servers use `grpc.incoming(req)` and
  finish the request after their last send.
- A socket or stream supports one reader and one writer at a time.
  Each I/O timeout applies to its read or write direction.
- A stream receive yields `.Message(size)`, `.End`, or `.Failed(code)`.
  A zero-length message and an empty UDP datagram both carry data of length
  zero. A short destination for a message or datagram reports
  `.ResourceExhausted` and consumes that message. A failed bounded copy leaves
  the destination intact.
- `http.open_response` returns response metadata and a body handle. Read it
  with `http.read_response` until zero bytes, then call `http.close_response`.
  Each transfer uses one deadline across headers and body. Its body can exceed
  4 MiB. `http.read_response_head` copies a status line and the response headers
  into a caller buffer for inspection.
- The buffered HTTP helpers and individual gRPC messages have a 4 MiB limit.
  Direct response reads and streamed request and response bodies can exceed it.
  Applications can supply smaller buffers. Read the first returned-length bytes of a response buffer. Release channels, HTTP clients, listeners, connections, and
  streams with their corresponding close functions.

The current gRPC client error surface exposes the canonical status code.
Server reflection, interceptors, application metadata on RPCs, and generated
object models for arbitrary protobuf schemas remain open work.

## Verify a change

```sh
make -C lib/net test
```

Run just the HTTP fuzz campaigns or the allocation benchmarks with these targets.

```sh
make -C lib/net fuzz-http FUZZTIME=30s
make -C lib/net bench-http
make -C lib/net fuzz-net FUZZTIME=30s
make -C lib/net bench-net
make -C lib/net bench-udp
```

The HTTP campaigns vary GET and POST payloads, query strings, buffer capacities,
read boundaries, final read errors, replayed POST bodies, upload chunks, and
serialized response headers checked against Go.
The loopback benchmark measures compiled Oak applications against four other
clients. [Benchmark and results](../../benchmarks/http/README.md)

The target builds the archive and CLI, runs race-checked Go unit tests,
executes Go coverage-guided fuzzing and Oak property and fuzz campaigns,
then seeds faults in the Oak and native implementations and requires the
tests to detect each one. A virtual-time simulation drives the production request dispatcher
through cancellation, expiry, shutdown, and completion. Loopback tests build
Oak programs, issue a temporary test certificate, and exercise both directions
of gRPC interoperability, the HTTP/TLS combinations, stream half-close,
UDP packet boundaries, and QUIC. The Go peer uses its normal protobuf codec
and the standard health service.

Compiled Oak join results are checked against Go and fuzzed with varied
hosts and ports. The native fuzzer compares split, IP parsing, and IP
formatting with Go's `net` and `net/netip`. A loopback DNS peer supplies A, AAAA, and NXDOMAIN
responses. A virtual clock exercises resolver deadlines. The address
benchmarks time one million Oak endpoint joins and compare compiled Oak with
Go on CIDR membership. `bench-udp` compares Oak and Go on 20,000 four-byte
UDP exchanges per sample and includes a C reference on POSIX. It measures individual sends
and receives on one socket, 16-packet bursts, and requests to a separate Go
echo server using both addressed and connected sockets. A connected burst sends
16 datagrams before reading the replies. The same workload also exercises
the Oak and Go batch APIs and, on Linux, the C batch system calls. Each sample includes process
startup. The clients rotate order over five timed samples. On Linux the runner
also reports client CPU time and voluntary context switches per exchange. To
repeat a run on two available CPUs, use `taskset -c 2,3 make -C lib/net bench-udp`
with CPU numbers from your machine. The native benchmarks report Go heap
allocations per exchange or 16-packet batch. `fuzz-net` also varies UDP
payloads, slot widths and batch lengths, checking packet boundaries and padding.

## API influences

Go supplies the service-first model, reusable channels, stream operations,
and deadlines. The Go implementation also owns HTTP/2 framing and flow
control behind the Oak FFI. [Go gRPC tutorial](https://grpc.io/docs/languages/go/basics/)

The Swift and Rust implementations informed the separation between service
bindings, message encoding, and network transports. [gRPC Swift](https://github.com/grpc/grpc-swift-2) · [Tonic](https://docs.rs/tonic/latest/tonic/)

Elm and OCaml informed the explicit result cases that distinguish data, end
of stream, and failure. Zig's caller-controlled memory model informed
the borrowed input and output buffers. [Elm HTTP](https://guide.elm-lang.org/effects/http) · [OCaml Result](https://github.com/ocaml/ocaml/blob/trunk/stdlib/result.mli) · [Zig allocators](https://ziglang.org/documentation/master/#Choosing-an-Allocator)

For the shared address API, Go supplies the host/port grammar, IP text
format, and family-filtered lookups. Swift's `NWEndpoint.Host` distinguishes
names from concrete addresses, and Deno's `NetAddr` exposes hostname and
port as separate fields. Oak accepts a hostname and port individually when
constructing an endpoint and uses a value type for resolved IPs.
[Go net](https://pkg.go.dev/net) · [Go netip](https://pkg.go.dev/net/netip) · [Swift NWEndpoint.Host](https://developer.apple.com/documentation/network/nwendpoint/host) · [Deno NetAddr](https://docs.deno.com/api/deno/~/Deno.NetAddr)

Rust's `ToSocketAddrs`, Standard ML's `NetHostDB.addrs`, and OCaml's
`Unix.getaddrinfo` all expose multiple addresses. Oak returns the complete
answer set in caller-owned storage. Zig's address formatting accepts an
output writer. Oak's formatting functions accept a writable span. Elm's
`Result` informed the explicit error cases applications can exercise by
substituting a resolver function. [Rust ToSocketAddrs](https://doc.rust-lang.org/std/net/trait.ToSocketAddrs.html) · [Standard ML NetHostDB](https://smlfamily.github.io/Basis/net-host-db.html) · [OCaml Unix](https://github.com/ocaml/ocaml/blob/trunk/otherlibs/unix/unix.mli) · [Zig 0.14.1 net](https://github.com/ziglang/zig/blob/0.14.1/lib/std/net.zig) · [Elm Result](https://guide.elm-lang.org/error_handling/result.html)

## Checking endpoint and request guarantees

Run `make -C lib/net formal` from the repository root with Go, the pinned Lean toolchain, Java and Python available. The target compares the checked-in Lean definitions with fresh compiler output, checks the endpoint and text laws, and runs TLC on HTTP/gRPC request handoff, UDP deadlines, and the regex handle registry. [Lean contracts](../../spec/lean/Oak/Stdlib/NetTextLaws.lean) · [Dispatch model](formal/Dispatch.tla)

The model covers one request with a reader and two competing terminal operations. It checks that accepted operations retain their borrow through acknowledgement, at most one terminal operation finishes, and shutdown drains callers when accepted operations finish and enabled goroutines run. Two deliberately broken handoffs must produce counterexamples. The native `TestDispatchAcknowledgesAcceptedOperationDuringShutdown` exercises the corresponding cancellation and listener-stop orderings against the dispatcher.

Lean proves the fixed-width batch capacity calculation fits in 64 bits, that
each valid slot ends inside the caller's buffer, and that advancing past a
completed prefix leaves space for the remaining slots.

The UDP model has two readers and two writers sharing a socket. Single-packet
and batch calls use the same deadline gates. TLC checks
exclusive access in each direction and verifies that an active operation keeps
its deadline through the optional kernel wait, the fallback read, and expiry
of a queued caller. Four negative controls exercise these invariants. On Darwin the reader uses the socket's queued datagram
count to drain a burst. When the queue is empty and at least a millisecond
remains, it can wait up to one millisecond in the kernel before continuing
through Go's network poller. The Go tests cover the remaining time budget,
late arrival, an idle socket closing, and queued empty and oversized packets.
[Darwin socket options](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/sys/socket.h) · [Darwin receive tests](native/udp_wait_darwin_test.go) · [UDP deadline model](formal/UDPDeadlines.tla) · [Native UDP tests](native/udp_test.go)

On Linux, `udp.receive` on a dialed socket first tries a nonblocking read.
A queued packet completes immediately. If the read would block and at least a
millisecond remains, the calling thread requests a one-millisecond kernel
wait, then resumes the ordinary socket read
with the original deadline. The Linux tests exercise close, expiry and late
delivery at that handoff. [Go descriptor access](https://pkg.go.dev/syscall#RawConn) · [Linux receive tests](native/udp_wait_linux_test.go)

The regex model starts with one compiled pattern and permits a second compilation, repeated closes and two readers. Each lookup retains the identity it observed, and each reader eventually finishes under weak fairness. The native race test pauses readers after the registry lookup, closes the original handle, and checks the retained expressions and subsequent public ABI calls. The mutation suite checks that deleting the close operation or returning the wrong match offset fails these tests. [Handle model](formal/RegexHandles.tla) · [Native simulation](native/regex_test.go)
