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
	"net"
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
	rpcRoot, err := filepath.Abs("..")
	if err != nil {
		t.Fatal(err)
	}
	oak := os.Getenv("OAK")
	if oak == "" {
		oak = filepath.Join(dir, "oak")
		cmd := exec.CommandContext(ctx, "go", "build", "-o", oak, ".")
		cmd.Dir = filepath.Join(rpcRoot, "..", "..")
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("build Oak: %v\n%s", err, out)
		}
	}
	build := func(t *testing.T, name string, replacements ...string) string {
		t.Helper()
		pkg := filepath.Join(dir, name)
		if err := os.Mkdir(pkg, 0700); err != nil {
			t.Fatal(err)
		}
		source, err := os.ReadFile(filepath.Join("testdata", name+".oak"))
		if err != nil {
			t.Fatal(err)
		}
		files := map[string]string{"oak.mod": "module example.com/" + name + "\noak 0.1.0\nrequire github.com/sckelemen/oak/lib/rpc 0.1.0\nreplace github.com/sckelemen/oak/lib/rpc => " + rpcRoot + "\n", "main.oak": strings.NewReplacer(replacements...).Replace(string(source))}
		for file, data := range files {
			if err := os.WriteFile(filepath.Join(pkg, file), []byte(data), 0600); err != nil {
				t.Fatal(err)
			}
		}
		bin := filepath.Join(dir, name+".bin")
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
	t.Run("tcp_udp_quic", func(t *testing.T) {
		run(t, build(t, "sockets", "CERT_FILE", cert, "KEY_FILE", key))
	})
	server := exec.CommandContext(ctx, build(t, "server", "CERT_FILE", cert, "KEY_FILE", key))
	out, err := server.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	server.Stderr = os.Stderr
	if err = server.Start(); err != nil {
		t.Fatal(err)
	}
	defer func() { _ = server.Process.Kill(); _ = server.Wait() }()
	var port [2]byte
	if _, err = io.ReadFull(out, port[:]); err != nil {
		t.Fatalf("server readiness: %v", err)
	}
	addr := net.JoinHostPort("127.0.0.1", strconv.Itoa(int(binary.BigEndian.Uint16(port[:]))))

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
	healthpb.RegisterHealthServer(peer, health.NewServer())
	go func() { _ = peer.Serve(goListener) }()
	defer peer.Stop()
	t.Run("http_tls_and_grpc", func(t *testing.T) {
		run(t, build(t, "client", "CERT_FILE", cert, "BASE_URL", fmt.Sprintf("https://%s", addr), "OAK_ADDR", addr, "GO_ADDR", goListener.Addr().String()))
	})
}
