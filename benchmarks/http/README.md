# HTTP client benchmarks

Run from the repository root with Go, Python, a C compiler and libcurl,
Cargo, and Zig 0.14.1. The Rust dependency versions are pinned in Cargo.lock.

```sh
make -C lib/net
python3 benchmarks/http/run.py
python3 benchmarks/http/run.py --clients oak c go --samples 5 --runs 1000
make -C lib/net bench-http
```

## Whole requests

The five compiled clients use Oak `http.fetch_into` from `net/http`, C libcurl,
Go `net/http`, Rust ureq, and Zig `std.http.Client`. Each trial reuses one
HTTP/1.1 loopback connection and caller-owned storage. GET receives the
specified number of bytes. POST sends that many bytes and receives the same
number back. The Go peer checks the request body and connection. Each client
checks status, response length and boundary bytes. Data is uncompressed.

The peer times the interval between successive request arrivals, starting
after warmup and ending at an extra request after the client consumed the last
response. Setup, compilation, and process launch are outside that interval.
The runner randomizes client order per sample. It prints each sample and the
median in microseconds per request. At the defaults each trial contains up to
2,000 measured requests with its total response traffic capped at 128 MiB.
Oak, C, Go, and Rust use a 30-second request deadline. Zig uses the socket
defaults. Every client has a 90-second trial watchdog. The workload uses one outstanding request and one loopback peer. TLS, concurrent
traffic, and multiplexed protocols need their own measurements.

## Apple M5 Max results

Median microseconds per request over seven trials on Darwin arm64, 2026-11-29.
The clients use Go 1.27.3, Apple clang 21 with libcurl 8.7.1, Rust 1.100.1
with ureq 3.1.2, and Zig 0.14.1 in ReleaseFast mode. The table records the
workload above with the default settings. [Individual trial measurements](darwin-arm64-m5-max-2026-11-29.tsv)

| Method | Bytes per body | Oak | C | Zig | Rust | Go |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| GET | 256 | 116.13 | 74.03 | 64.01 | 111.02 | 89.81 |
| POST | 256 | 144.84 | 88.37 | 139.16 | 143.64 | 122.67 |
| GET | 65,536 | 160.19 | 95.42 | 92.84 | 149.37 | 101.76 |
| POST | 65,536 | 193.78 | 114.95 | 93.56 | 165.84 | 152.53 |
| GET | 1,048,576 | 303.88 | 308.19 | 253.36 | 319.98 | 273.39 |
| POST | 1,048,576 | 662.67 | 588.34 | 465.17 | 570.52 | 661.10 |

## Body handling

`make -C lib/net bench-http` measures the production buffered request path
using an in-process Go RoundTripper with no sockets. The transport consumes
the POST body and supplies a response of the same size. It reports elapsed
time, bytes allocated, and allocation count. The figures include request
and response objects. Allocation tests require zero Go heap allocations for direct exact-fit body
reads, streamed body reads, and repeated handler reads into a fixed chunk.

Oak's buffered helpers acquire 16 KiB staging blocks on demand and return
them to a pool after success or failure. The direct and streamed read APIs
write into caller-provided storage. This applies the storage reuse described
in simdjson's performance guidance to opaque HTTP bodies. [simdjson performance notes](https://simdjson.org/api/3.0.0/md_doc_performance.html)


For the 1 MiB buffered POST, median allocation volume fell from 3,277,759
to 1,490 bytes per operation and elapsed time from 462 to 95 µs. Direct
reads took 56 µs and 1,035 bytes per request on the same fixture. Each value
is the median of five 200 ms samples on the M5 Max. The baseline used the
same RoundTripper and payload on the implementation at `928f58cd`.


## Response metadata

The HEAD benchmarks run a handler through Oak's in-process HTTP recorder with
a prebuilt representation. The header benchmarks invoke the same serializer
as `http.read_response_head` with caller-owned storage. Each value is the median
of five 200 ms samples on the Apple M5 Max with Go 1.27.3. Each trial ran
both builds in randomized order. The baseline used the same fixtures with
the networking implementation from `c7443fc3`.

| Operation | Before, µs | After, µs | Before, B/op | After, B/op |
| --- | ---: | ---: | ---: | ---: |
| Record HEAD for 256 B | 4.634 | 4.399 | 3,488 | 3,272 |
| Record HEAD for 1 MiB | 247.625 | 6.383 | 1,051,848 | 3,272 |
| Read small header block | 0.427 | 0.391 | 272 | 48 |
| Read headers with a 16 KiB value | 16.845 | 17.429 | 18,744 | 48 |
| Reject a 64 B destination for that block | 13.744 | 0.089 | 18,743 | 0 |
