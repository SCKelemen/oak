//go:build integration

package main

import (
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"encoding/pem"
	"fmt"
	"io"
	"math/big"
	mathrand "math/rand/v2"
	"net"
	"net/netip"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/health"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

func testIdentity(t *testing.T, dir string) (string, string, *x509.CertPool) {
	t.Helper()
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	cert := &x509.Certificate{SerialNumber: big.NewInt(1), NotBefore: time.Now().Add(-time.Minute), NotAfter: time.Now().Add(time.Hour), IPAddresses: []net.IP{net.IPv4(127, 0, 0, 1)}, KeyUsage: x509.KeyUsageDigitalSignature, ExtKeyUsage: []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth}}
	der, err := x509.CreateCertificate(rand.Reader, cert, cert, &key.PublicKey, key)
	if err != nil {
		t.Fatal(err)
	}
	priv, err := x509.MarshalECPrivateKey(key)
	if err != nil {
		t.Fatal(err)
	}
	certPath, keyPath := filepath.Join(dir, "cert.pem"), filepath.Join(dir, "key.pem")
	data := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
	if err = os.WriteFile(certPath, data, 0600); err != nil {
		t.Fatal(err)
	}
	if err = os.WriteFile(keyPath, pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: priv}), 0600); err != nil {
		t.Fatal(err)
	}
	pool := x509.NewCertPool()
	pool.AppendCertsFromPEM(data)
	return certPath, keyPath, pool
}

func TestOakNetworking(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 4*time.Minute)
	defer cancel()
	dir := t.TempDir()
	netRoot, err := filepath.Abs("..")
	if err != nil {
		t.Fatal(err)
	}
	oak := os.Getenv("OAK")
	if oak == "" {
		oak = filepath.Join(dir, "oak")
		cmd := exec.CommandContext(ctx, "make", "cli", "native", "OAK="+oak)
		cmd.Dir = netRoot
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("build Oak: %v\n%s", err, out)
		}
	}
	build := func(t *testing.T, name string, replacements ...string) string {
		t.Helper()
		buildDir := t.TempDir()
		pkg := filepath.Join(buildDir, name)
		if err := os.Mkdir(pkg, 0700); err != nil {
			t.Fatal(err)
		}
		source, err := os.ReadFile(filepath.Join("testdata", name+".oak"))
		if err != nil {
			t.Fatal(err)
		}
		manifest := "module example.com/" + name + "\noak 0.1.0\n"
		if strings.Contains(string(source), "example.com/networking/") {
			manifest += "require example.com/networking 0.1.0\nreplace example.com/networking => " + filepath.Join(netRoot, "..", "..", "examples", "networking") + "\n"
		}
		files := map[string]string{"oak.mod": manifest, "main.oak": strings.NewReplacer(replacements...).Replace(string(source))}
		for file, data := range files {
			if err := os.WriteFile(filepath.Join(pkg, file), []byte(data), 0600); err != nil {
				t.Fatal(err)
			}
		}
		bin := filepath.Join(buildDir, name+".bin")
		if out, err := exec.CommandContext(ctx, oak, "build", "-o", bin, pkg).CombinedOutput(); err != nil {
			t.Fatalf("build %s: %v\n%s", name, err, out)
		}
		return bin
	}
	run := func(t *testing.T, bin string) {
		t.Helper()
		runCtx, stop := context.WithTimeout(ctx, 20*time.Second)
		defer stop()
		if out, err := exec.CommandContext(runCtx, bin).CombinedOutput(); err != nil {
			t.Fatalf("run %s: %v\n%s", bin, err, out)
		}
	}
	cert, key, roots := testIdentity(t, dir)
	t.Run("address_join", func(t *testing.T) {
		var cases strings.Builder
		for _, host := range []string{"", "127.0.0.1", "host.test", "::", "2001:db8::1", "fe80::1%lo0", "café.test", "[::1]", ":misc:", strings.Repeat("a", 128)} {
			for _, port := range []string{"", "0", "65535", "https", "a:b"} {
				fmt.Fprintf(&cases, "  ok = check(%q, %q, %q) && ok\n", host, port, net.JoinHostPort(host, port))
			}
		}
		emitScopes := func(a netip.Addr) {
			fmt.Fprintf(&cases, "  ok = scopes(%q, %t, %t, %t, %t, %t, %t) && ok\n", a.String(), a.IsLoopback(), a.IsPrivate(), a.IsLinkLocalUnicast(), a.IsLinkLocalMulticast(), a.IsInterfaceLocalMulticast(), a.IsUnspecified())
			fmt.Fprintf(&cases, "  ok = (wire(%q, \"%x\") ? | .Ok(v) => v | .Err(e) => false) && ok\n", a.String(), a.AsSlice())
		}
		// Both sides of each CIDR boundary, including mapped IPv4 spellings.
		for _, raw := range []string{
			"0.0.0.0", "9.255.255.255", "10.0.0.0", "10.255.255.255", "11.0.0.0",
			"126.255.255.255", "127.0.0.0", "127.255.255.255", "128.0.0.0",
			"169.253.255.255", "169.254.0.0", "169.254.255.255", "169.255.0.0",
			"172.15.255.255", "172.16.0.0", "172.31.255.255", "172.32.0.0",
			"192.167.255.255", "192.168.0.0", "192.168.255.255", "192.169.0.0",
			"224.0.0.0", "224.0.0.255", "224.0.1.0",
			"::", "::1", "::2", "fbff::", "fc00::", "fdff:ffff::", "fe00::", "fe7f:ffff::", "fe80::", "febf:ffff::", "fec0::",
			"ff01::1", "ff02::1", "ff12::1", "fff1::1", "ff05::1",
		} {
			a := netip.MustParseAddr(raw)
			emitScopes(a)
			if a.Is4() {
				emitScopes(netip.AddrFrom16(a.As16()))
			}
		}
		run(t, build(t, "address", "// GO_JOIN_CASES", cases.String()))
	})
	t.Run("addr_port", func(t *testing.T) {
		var cases strings.Builder
		hosts := []string{"127.0.0.1", "0.0.0.0", "[::]", "[0:0:0:0:0:0:0:1]", "[::ffff:192.0.2.1]",
			"[FE80::1%lo0]", "[fe80::1%a:%β]]", "[fe80::1%" + strings.Repeat("a", 256) + "]",
			"localhost", "127.00.0.1", "[127.0.0.1]", "fe80::1", "[::1%]", ""}
		for _, host := range hosts {
			for _, port := range []string{"0", "65535", strings.Repeat("0", 64) + "42", "65536", "-1", "+1", "service", ""} {
				raw := host + ":" + port
				peer, err := netip.ParseAddrPort(raw)
				if err != nil {
					fmt.Fprintf(&cases, "  assert(rejected(%q))\n", raw)
				} else {
					fmt.Fprintf(&cases, "  assert(check(%q, %q, %q, u16(%d)))\n", raw, peer.String(), peer.Addr().Zone(), peer.Port())
				}
			}
		}
		run(t, build(t, "addrport", "// GO_ADDRPORT_CASES", cases.String()))
	})
	t.Run("cidr_prefix", func(t *testing.T) {
		var cases strings.Builder
		random := mathrand.New(mathrand.NewPCG(17, 42))
		for _, width := range []int{32, 128} {
			for bits := 0; bits <= width; bits++ {
				var data [16]byte
				for i := range data {
					data[i] = byte(random.Uint32())
				}
				asAddr := func(data [16]byte) netip.Addr {
					if width == 32 {
						return netip.AddrFrom4([4]byte(data[:4]))
					}
					return netip.AddrFrom16(data)
				}
				p := netip.PrefixFrom(asAddr(data), bits)
				inside := data
				if bits < width {
					inside[bits/8] ^= 0x80 >> (bits % 8)
				}
				candidate := data
				if bits > 0 {
					last := bits - 1
					candidate[last/8] ^= 0x80 >> (last % 8)
				}
				other := netip.PrefixFrom(asAddr(candidate), random.IntN(width+1))
				fmt.Fprintf(&cases, "  ok = check(%q, u32(%d), %q, %q, %q, %t, %t) && ok\n",
					p.String(), bits, p.Masked().String(), asAddr(inside).String(), other.String(),
					p.Contains(other.Addr()), p.Overlaps(other))
			}
		}
		run(t, build(t, "prefix", "// GO_CIDR_CASES", cases.String()))
	})
	t.Run("tcp_udp_quic", func(t *testing.T) {
		var extra string
		probe, err := net.ListenUDP("udp6", &net.UDPAddr{IP: net.IPv6loopback})
		if err == nil {
			probe.Close()
			extra = `v6: Bool = try check_udp("[::1]:0", "::1")
  assert(v6)`
		} else {
			t.Logf("IPv6 loopback unavailable: %v", err)
		}
		run(t, build(t, "sockets", "CERT_FILE", cert, "KEY_FILE", key, "// OPTIONAL_IPV6_DATAGRAMS", extra))
	})
	start := func(t *testing.T, bin string) (*exec.Cmd, string) {
		t.Helper()
		server := exec.CommandContext(ctx, bin)
		out, err := server.StdoutPipe()
		if err != nil {
			t.Fatal(err)
		}
		server.Stderr = os.Stderr
		if err = server.Start(); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() {
			if server.ProcessState == nil {
				_ = server.Process.Kill()
				_ = server.Wait()
			}
		})
		var port [2]byte
		if _, err = io.ReadFull(out, port[:]); err != nil {
			t.Fatalf("server readiness: %v", err)
		}
		return server, net.JoinHostPort("127.0.0.1", strconv.Itoa(int(binary.BigEndian.Uint16(port[:]))))
	}
	for _, secure := range []bool{false, true} {
		t.Run(fmt.Sprintf("http_tcp_listener/tls_%t", secure), func(t *testing.T) {
			scheme, root, listen := "http", "", `http.listen("127.0.0.1:0")`
			if secure {
				scheme, root, listen = "https", cert, fmt.Sprintf(`http.listen_tls("127.0.0.1:0", %q, %q)`, cert, key)
			}
			_, addr := start(t, build(t, "server", `http.listen_all("127.0.0.1:0", "CERT_FILE", "KEY_FILE")`, listen))
			for _, protocol := range []uint32{1, 2} {
				c, err := newHTTPClient(protocol, 0, root)
				if err != nil {
					t.Fatal(err)
				}
				defer c.close()
				buf := make([]byte, 3)
				call, cancel := context.WithTimeout(ctx, 4*time.Second)
				resp, err := c.fetch(call, "GET", scheme+"://"+addr+"/healthz", "", nil, buf)
				cancel()
				if err != nil || resp.protocol != protocol || resp.status != 200 || string(buf) != "ok\n" {
					t.Fatalf("HTTP %d on %s: %+v %q %v", protocol, scheme, resp, buf, err)
				}
			}
		})
	}
	t.Run("raw_tcp_tls", func(t *testing.T) {
		ln, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		defer ln.Close()
		pair, err := tls.LoadX509KeyPair(cert, key)
		if err != nil {
			t.Fatal(err)
		}
		server, addr := start(t, build(t, "tcptls", "CERT_FILE", cert, "KEY_FILE", key, "GO_ADDR", ln.Addr().String()))
		// As a client, pin each version. As a server, allow both and check
		// that the Oak dialer's version selection reaches the wire.
		for _, version := range []uint16{tls.VersionTLS12, tls.VersionTLS13} {
			dialer := &net.Dialer{Timeout: 3 * time.Second}
			conn, err := tls.DialWithDialer(dialer, "tcp", addr, &tls.Config{MinVersion: version, MaxVersion: version, RootCAs: roots})
			if err != nil {
				t.Fatal(err)
			}
			checkTLSByte(t, conn, version)
		}
		for _, version := range []uint16{tls.VersionTLS12, tls.VersionTLS13} {
			_ = ln.SetDeadline(time.Now().Add(5 * time.Second))
			conn, err := ln.Accept()
			if err != nil {
				t.Fatal(err)
			}
			checkTLSByte(t, tls.Server(conn, &tls.Config{Certificates: []tls.Certificate{pair}, MinVersion: tls.VersionTLS12}), version)
		}
		if err := server.Wait(); err != nil {
			t.Fatalf("Oak TLS peer: %v", err)
		}
	})
	_, addr := start(t, build(t, "server", "CERT_FILE", cert, "KEY_FILE", key))
	t.Run("buffered_responses", func(t *testing.T) {
		for _, protocol := range []uint32{1, 2, 3} {
			c, err := newHTTPClient(protocol, 0, cert)
			if err != nil {
				t.Fatal(err)
			}
			defer c.close()
			for _, tc := range []struct {
				method, path string
				code, size   int
				length       string
			}{
				{"GET", "/asset", 200, 8192, "8192"}, {"HEAD", "/known-size", 200, 0, "1234567"},
				{"HEAD", "/unknown-size", 200, 0, ""}, {"GET", "/no-content", 204, 0, ""},
				{"GET", "/reset", 205, 0, "0"}, {"GET", "/not-modified", 304, 0, ""},
			} {
				call, cancel := context.WithTimeout(t.Context(), 4*time.Second)
				resp, err := c.open(call, tc.method, "https://"+addr+tc.path, "", nil, false)
				if err != nil {
					cancel()
					t.Fatal(err)
				}
				body, err := io.ReadAll(resp.Body)
				resp.Body.Close()
				cancel()
				if err != nil || resp.StatusCode != tc.code || len(body) != tc.size || resp.ProtoMajor != int(protocol) {
					t.Fatalf("HTTP/%d %s: status=%d size=%d err=%v", protocol, tc.path, resp.StatusCode, len(body), err)
				}
				if tc.path == "/asset" && (resp.ContentLength != 8192 || len(resp.TransferEncoding) != 0) {
					t.Errorf("HTTP/%d length=%d transfer=%v", protocol, resp.ContentLength, resp.TransferEncoding)
				}
				if got := resp.Header.Get("Content-Length"); got != tc.length {
					t.Errorf("HTTP/%d %s %s Content-Length=%q, want %q", protocol, tc.method, tc.path, got, tc.length)
				}
				if (tc.code == 204 || tc.code == 304 || tc.path == "/unknown-size") && (len(resp.Trailer) != 0 || resp.Header.Get("X-End") != "") {
					t.Errorf("HTTP/%d %s unexpectedly sent trailer: header=%q trailers=%v", protocol, tc.path, resp.Header.Get("X-End"), resp.Trailer)
				}
				if tc.code == 304 && resp.Header.Get("ETag") != "\"v1\"" {
					t.Errorf("HTTP/%d missing validator", protocol)
				}
			}
		}
	})

	// An ordinary generated-message peer uses the default protobuf codec.
	cc, err := grpc.NewClient(addr, grpc.WithTransportCredentials(credentials.NewTLS(&tls.Config{RootCAs: roots, MinVersion: tls.VersionTLS12})))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	callCtx, done := context.WithTimeout(ctx, 5*time.Second)
	defer done()
	var reply wrapperspb.StringValue
	if err = cc.Invoke(callCtx, "/oak.echo.v1.Echo/Unary", wrapperspb.String("Oak"), &reply); err != nil || reply.Value != "Oak" {
		t.Fatalf("Go-to-Oak: %v %q", err, reply.Value)
	}
	if err = cc.Invoke(callCtx, "/oak.echo.v1.Echo/Missing", wrapperspb.String(""), &reply); status.Code(err) != codes.Unimplemented {
		t.Fatalf("unknown RPC: %v", err)
	}
	if err = cc.Invoke(callCtx, "/oak.echo.v1.Echo/Unary", wrapperspb.String(strings.Repeat("a", 4096)), &reply); status.Code(err) != codes.ResourceExhausted {
		t.Fatalf("bounded Oak handler: %v", err)
	}

	goListener, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	peer := grpc.NewServer()
	healthService := health.NewServer()
	healthService.SetServingStatus("future", healthpb.HealthCheckResponse_ServingStatus(-37))
	healthpb.RegisterHealthServer(peer, healthService)
	go func() { _ = peer.Serve(goListener) }()
	defer peer.Stop()
	t.Run("http_tls_and_grpc", func(t *testing.T) {
		run(t, build(t, "client", "CERT_FILE", cert, "BASE_URL", fmt.Sprintf("https://%s", addr), "OAK_ADDR", addr, "GO_ADDR", goListener.Addr().String()))
	})
}

func checkTLSByte(t *testing.T, conn *tls.Conn, want uint16) {
	t.Helper()
	defer conn.Close()
	if err := conn.SetDeadline(time.Now().Add(3 * time.Second)); err != nil {
		t.Fatal(err)
	}
	if err := conn.Handshake(); err != nil {
		t.Fatal(err)
	}
	if got := conn.ConnectionState().Version; got != want {
		t.Fatalf("negotiated %x, want %x", got, want)
	}
	value := byte(12 + want - tls.VersionTLS12)
	if _, err := conn.Write([]byte{value}); err != nil {
		t.Fatal(err)
	}
	var reply [1]byte
	if _, err := io.ReadFull(conn, reply[:]); err != nil || reply[0] != value {
		t.Fatalf("echo for %x: %x, %v", want, reply, err)
	}
}
