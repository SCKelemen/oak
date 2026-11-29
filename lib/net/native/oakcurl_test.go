//go:build integration

package main

import (
	"bytes"
	"context"
	"crypto/tls"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/quic-go/quic-go/http3"
)

// Exercise the built Oak executable through argv, stdout, stderr and files.
// All listeners belong to this test; their peers use ordinary Go HTTP stacks.
func TestOakCurl(t *testing.T) {
	dir := t.TempDir()
	bin := os.Getenv("OAKCURL")
	if bin == "" {
		cmd := exec.CommandContext(t.Context(), "make", "-C", "..", "oakcurl", "OAK="+filepath.Join(dir, "oak"))
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("build oakcurl: %v\n%s", err, out)
		}
		bin = filepath.Join(dir, "oakcurl")
	}
	large := bytes.Repeat([]byte{0, 1, 255, 16}, (messageLimit/4)+17)
	handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/echo":
			w.Header().Set("X-Seen", "yes")
			fmt.Fprintf(w, "%s %s %s %s\n", r.Method, r.Header.Get("X-One"), r.Header.Get("X-Two"), r.Header.Get("Content-Type"))
			_, _ = io.Copy(w, r.Body)
		case "/bin":
			_, _ = w.Write(large)
		case "/missing":
			w.WriteHeader(404)
			_, _ = io.WriteString(w, "absent")
		case "/moved":
			http.Redirect(w, r, "/echo", 302)
		case "/loop":
			http.Redirect(w, r, "/loop", 302)
		case "/slow":
			<-r.Context().Done()
		default:
			version := 0
			if r.TLS != nil {
				version = 12 + int(r.TLS.Version-tls.VersionTLS12)
			}
			fmt.Fprintf(w, "%d/%d", r.ProtoMajor, version)
		}
	})
	protocols := new(http.Protocols)
	protocols.SetHTTP1(true)
	protocols.SetUnencryptedHTTP2(true)
	clear := httptest.NewUnstartedServer(handler)
	clear.Config.Protocols = protocols
	clear.Start()
	defer clear.Close()
	cert, key, _ := testIdentity(t, dir)
	pair, err := tls.LoadX509KeyPair(cert, key)
	if err != nil {
		t.Fatal(err)
	}
	secure := httptest.NewUnstartedServer(handler)
	secure.EnableHTTP2 = true
	secure.TLS = &tls.Config{Certificates: []tls.Certificate{pair}, MinVersion: tls.VersionTLS12}
	secure.StartTLS()
	defer secure.Close()
	packet, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	h3 := &http3.Server{Handler: handler, TLSConfig: secure.TLS.Clone()}
	done := make(chan struct{})
	go func() { defer close(done); _ = h3.Serve(packet) }()
	defer func() { _ = h3.Close(); _ = packet.Close(); <-done }()
	type output struct {
		code           int
		stdout, stderr []byte
	}
	run := func(t *testing.T, exe string, args ...string) output {
		t.Helper()
		ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
		defer cancel()
		cmd := exec.CommandContext(ctx, exe, args...)
		var stdout, stderr bytes.Buffer
		cmd.Stdout, cmd.Stderr = &stdout, &stderr
		err := cmd.Run()
		if ctx.Err() != nil || cmd.ProcessState == nil {
			t.Fatalf("run %s: %v", exe, err)
		}
		return output{cmd.ProcessState.ExitCode(), stdout.Bytes(), stderr.Bytes()}
	}
	for _, tc := range []struct {
		name string
		args []string
		code int
		want string
	}{
		{"automatic_http", []string{clear.URL}, 0, "1/0"},
		{"localhost", []string{"http://" + net.JoinHostPort("localhost", strconv.Itoa(clear.Listener.Addr().(*net.TCPAddr).Port))}, 0, "1/0"},
		{"clear_h2", []string{"--http2-prior-knowledge", clear.URL}, 0, "2/0"},
		{"tls12", []string{"--http1.1", "--tls-max", "1.2", "--cacert", cert, secure.URL}, 0, "1/12"},
		{"negotiated_h2", []string{"--tlsv1.3", "--cacert", cert, secure.URL}, 0, "2/13"},
		{"h3", []string{"--http3-only", "--cacert", cert, "https://" + packet.LocalAddr().String()}, 0, "3/13"},
		{"untrusted", []string{secure.URL}, 60, ""},
		{"post", []string{"-H", "X-One: a", "-H", "X-Two: b", "-d", "body", clear.URL + "/echo"}, 0, "POST a b application/x-www-form-urlencoded\nbody"},
		{"patch_raw", []string{"-X", "PATCH", "-H", "Content-Type: text/plain", "--data-raw", "@literal", clear.URL + "/echo"}, 0, "PATCH   text/plain\n@literal"},
		{"follow", []string{"-sSL", clear.URL + "/moved"}, 0, "GET   \n"},
		{"redirect_limit", []string{"-L", clear.URL + "/loop"}, 47, ""},
		{"http_error", []string{clear.URL + "/missing"}, 0, "absent"},
		{"fail", []string{"-f", clear.URL + "/missing"}, 22, ""},
		{"fail_body", []string{"--fail-with-body", clear.URL + "/missing"}, 22, "absent"},
		{"timeout", []string{"-m", ".05", clear.URL + "/slow"}, 28, ""},
		{"missing_value", []string{"-H"}, 2, ""},
		{"invalid_header", []string{"-H", "missing colon", clear.URL}, 3, ""},
		{"output_error", []string{"-o", dir, clear.URL}, 23, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := run(t, bin, tc.args...)
			if got.code != tc.code || string(got.stdout) != tc.want || (tc.code != 0 && len(got.stderr) == 0) {
				t.Fatalf("code %d, stdout %q, stderr %q", got.code, got.stdout, got.stderr)
			}
		})
	}
	t.Run("ipv6_loopback", func(t *testing.T) {
		ln, err := net.Listen("tcp6", "[::1]:0")
		if err != nil {
			t.Skipf("IPv6 loopback unavailable: %v", err)
		}
		server := &http.Server{Handler: handler}
		done := make(chan struct{})
		go func() { defer close(done); _ = server.Serve(ln) }()
		defer func() { _ = server.Close(); <-done }()
		got := run(t, bin, "-d", "local", "http://"+ln.Addr().String()+"/echo")
		if got.code != 0 || string(got.stdout) != "POST   application/x-www-form-urlencoded\nlocal" {
			t.Fatalf("IPv6 POST: %d %q %q", got.code, got.stdout, got.stderr)
		}
	})
	t.Run("head_and_include", func(t *testing.T) {
		for _, flag := range []string{"-I", "-i"} {
			got := run(t, bin, flag, clear.URL+"/echo")
			head, body, ok := strings.Cut(string(got.stdout), "\r\n\r\n")
			if got.code != 0 || !ok || !strings.HasPrefix(head, "HTTP/1.1 200") || !strings.Contains(head, "X-Seen: yes") || (flag == "-I" && body != "") || (flag == "-i" && body != "GET   \n") {
				t.Fatalf("%s: %+v %q", flag, got, got.stdout)
			}
		}
	})
	t.Run("binary_stdout_and_file", func(t *testing.T) {
		got := run(t, bin, clear.URL+"/bin")
		if got.code != 0 || !bytes.Equal(got.stdout, large) {
			t.Fatalf("binary stdout: %d bytes, code %d", len(got.stdout), got.code)
		}
		file := filepath.Join(dir, "download")
		if err := os.WriteFile(file, make([]byte, len(large)+200), 0600); err != nil {
			t.Fatal(err)
		}
		got = run(t, bin, "-o", file, clear.URL+"/bin")
		data, err := os.ReadFile(file)
		if err != nil || got.code != 0 || len(got.stdout) != 0 || !bytes.Equal(data, large) {
			t.Fatalf("binary file: %d bytes, code %d, stderr %q", len(data), got.code, got.stderr)
		}
	})
	t.Run("curl_comparison", func(t *testing.T) {
		curl, err := exec.LookPath("curl")
		if err != nil {
			t.Skip("system curl unavailable")
		}
		for _, args := range [][]string{{"-X", "PATCH", "-H", "X-One: value", "--data-raw", "@input", clear.URL + "/echo"}, {"-f", clear.URL + "/missing"}, {"-L", clear.URL + "/moved"}} {
			ref := run(t, curl, append([]string{"-q", "--noproxy", "*", "-sS"}, args...)...)
			got := run(t, bin, args...)
			if ref.code != got.code || !bytes.Equal(ref.stdout, got.stdout) {
				t.Fatalf("%v: curl %d %q, oakcurl %d %q", args, ref.code, ref.stdout, got.code, got.stdout)
			}
		}
	})
}
