# oakcurl

`oakcurl` is a single-URL HTTP and HTTPS client written in Oak. It uses
`net/http` for requests, TLS, redirects, headers and streaming body reads.
The native transport verifies server certificates against system roots or a
CA file. The CLI writes the response body to stdout by default.

```sh
make -C lib/net
./build/oakcurl https://example.com/
./build/oakcurl -IL https://example.com/
./build/oakcurl -X PATCH -H 'Content-Type: application/json' --data-raw '{"name":"Oak"}' http://localhost:8080/items/1
./build/oakcurl --http3-only --cacert test-ca.pem -o download.bin https://localhost:8443/file
./build/oakcurl --help
```

The default uses HTTP/1.1 on cleartext connections and negotiates HTTP/2 or
HTTP/1.1 over TLS. Select an exact protocol with `--http1.1`,
`--http2-prior-knowledge`, or `--http3-only`. `--tlsv1.3` sets a minimum and
`--tls-max 1.2` caps the version. `-m` sets a total transfer deadline in
seconds, with up to three decimal places. The default is 30 seconds.

`-H` accepts named headers. Repeating a name replaces its previous value.
`-d` sends one literal form body and selects POST. Use `--data-raw` when a
literal begins with `@`. `-L` follows up to ten redirects. `-I` prints the
headers of a HEAD request. `-i` includes headers before the body. `-o FILE`
streams to a file, truncating an existing file. Large downloads are read in
16 KiB chunks.

By default a 404 response prints its body and exits successfully. `-f`
suppresses the body and exits 22 for HTTP status codes of 400 or greater.
`--fail-with-body` retains the body and exits 22. Certificate verification
errors exit 60 and timeouts exit 28. Use `-sS` for quiet operation with
error messages.

This implementation supports a subset of curl's HTTP options. File uploads,
proxies, other URL schemes, and parallel transfers are outside its current
command set. `make -C lib/net test` exercises the executable against local
HTTP/1.1, HTTP/2 and HTTP/3 servers and compares selected output and exit
codes with curl when installed. [curl option reference](https://curl.se/docs/manpage.html)
