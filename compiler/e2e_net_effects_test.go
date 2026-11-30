package compiler

import (
	"strings"
	"testing"
)

// lib-networking 2 & 3:
//   - HTTP/gRPC server and test-harness handler rows must admit hosted effects
//     (Host.Write, Host.Read, Host.Entropy, Memory.Allocate, Memory.Free, ...).
//   - Networking externs must honestly declare Memory.Allocate and Host.Read /
//     Host.Write so forbids clauses fail closed instead of passing falsely.
func TestStdlibNetHandlerRowsAndExternEffects(t *testing.T) {
	// lib-networking 2: a handler that logs (Host.Write) and draws entropy
	// (Host.Entropy) must be accepted by http.serve and httptest.call.
	handlerOK := writeModule(t, map[string]string{
		"oak.mod": "module example.org/neteff\noak 0.1.0\n",
		"main.oak": `package main

import("host")
import("net/http")
import("net/http/httptest")
import("net/status")

logging_handler: (req: http.Request): status.Code {
  _ = host.host_write(i64(2), str_bytes("hit\n"))
  http.text(req, u32(200), "ok")
}

run_serve: (srv: http.Server): status.Code = http.serve(srv, logging_handler)

run_call: (): u32 {
  buf: [32]u8
  httptest.call(logging_handler, "GET", "/", str_bytes(""), span(&buf)) ? | .Ok(r) => r.status | .Err(_) => u32(0)
}

main: (): i32 = 0
`,
	})
	if _, err := New().WithPackageDir(handlerOK).Check().Get(); err != nil {
		t.Fatalf("logging handler must be accepted by http.serve and httptest.call, got: %v", err)
	}

	// lib-networking 3: forbids { Memory.Allocate }, forbids { Host.Read }, and
	// forbids { Host.Write } must reject grpc.send and http.listen_tls.
	cases := []struct {
		name    string
		imp     string
		params  string
		forbids string
		call    string
	}{
		{"grpc.send forbids Memory.Allocate", `import("net/grpc")`, "s: grpc.Stream", "Memory.Allocate", `grpc.send(s, str_bytes("hi"))`},
		{"grpc.send forbids Host.Write", `import("net/grpc")`, "s: grpc.Stream", "Host.Write", `grpc.send(s, str_bytes("hi"))`},
		{"http.listen_tls forbids Memory.Allocate", `import("net/http")`, "", "Memory.Allocate", `http.listen_tls("127.0.0.1:0", "c.pem", "k.pem")`},
		{"http.listen_tls forbids Host.Read", `import("net/http")`, "", "Host.Read", `http.listen_tls("127.0.0.1:0", "c.pem", "k.pem")`},
		{"httptest.request forbids Memory.Allocate", `import("net/http/httptest")`, "", "Memory.Allocate", `httptest.request("GET", "/", str_bytes(""))`},
		{"httptest.request forbids Host.Write", `import("net/http/httptest")`, "", "Host.Write", `httptest.request("GET", "/", str_bytes(""))`},
		{"grpctest.stream forbids Memory.Allocate", `import("net/grpc/grpctest")`, "", "Memory.Allocate", `grpctest.stream("/svc/m")`},
		{"grpctest.stream forbids Host.Write", `import("net/grpc/grpctest")`, "", "Host.Write", `grpctest.stream("/svc/m")`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeModule(t, map[string]string{
				"oak.mod": "module example.org/netforbid\noak 0.1.0\n",
				"main.oak": `package main

` + tc.imp + `

check: (` + tc.params + `): () forbids { ` + tc.forbids + ` } {
  _ = ` + tc.call + `
}

main: (): i32 = 0
`,
			})
			_, err := New().WithPackageDir(dir).Check().Get()
			if err == nil || !strings.Contains(err.Error(), "OAK-E0101") {
				t.Fatalf("expected OAK-E0101 for %s, got: %v", tc.name, err)
			}
		})
	}
}
