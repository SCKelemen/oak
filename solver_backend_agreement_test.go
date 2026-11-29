package main

import (
	"bytes"
	"context"
	"encoding/base64"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/internal/wasmtest"
)

// The same source goes through both proof entry points and all three
// executable backends. Each lane uses the public command entry point.
func TestWasmSolverBackendAgreement(t *testing.T) {
	source := filepath.Join("prove", "testdata", "solver-backends.oak")
	t.Setenv("OAK_SOLVER_NATIVE", "")
	t.Setenv("OAK_SAT_SOLVER", "")
	for _, mode := range []struct {
		name        string
		args        []string
		certificate string
	}{
		{"self-hosted proof", []string{"--solver", "self", "--cross", "none"}, "lowered to clauses in Oak and checked in Oak"},
		{"SAT cross-check", []string{"--solver", "sat"}, "checked in Go and in Oak"},
	} {
		t.Run(mode.name, func(t *testing.T) {
			var output bytes.Buffer
			code := oakCLI(&output, &output, append(append([]string{"prove"}, mode.args...), source)...)
			text := output.String()
			var masked string
			for line := range strings.SplitSeq(text, "\n") {
				if strings.HasPrefix(line, "decided   advance_mask_bound:") {
					masked = line
				}
			}
			if code != 0 || !strings.Contains(text, "decided   advance_step:") || !strings.Contains(masked, mode.certificate) || !strings.Contains(text, "oak prove: 2 decided") {
				t.Fatalf("exit %d\n%s", code, text)
			}
		})
	}
	t.Run("core wasm", func(t *testing.T) {
		engine := wasmtest.Require(t)
		out := filepath.Join(t.TempDir(), "program.wasm")
		if code, log := oak(t, "build", "--target", "core/wasm32", "-o", out, source); code != 0 {
			t.Fatalf("build exited %d\n%s", code, log)
		}
		module, err := os.ReadFile(out)
		if err != nil {
			t.Fatal(err)
		}
		const script = `
const arg = typeof Deno === "undefined" ? process.argv[1] : Deno.args[0];
const bytes = Uint8Array.from(atob(arg), c => c.charCodeAt(0));
const {main, advance, gcd32, checksum} = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}
function equal(a, b) { if (a !== b) throw Error(a + " != " + b); }
for (const a of [0, 1, 37, 210, 1071, 0xffffffff]) {
  equal(advance(a) >>> 0, (Math.imul(37, a) + 15) >>> 0);
  for (const b of [0, 1, 7, 462, 0x80000000, 0xffffffff]) {
    equal(gcd32(a, b) >>> 0, gcd(a, b));
  }
}
for (const n of [0, 1, 7, 1000, 50000]) {
  let total = 0;
  for (let i = 0; i < n; i++) total += gcd(i * 37 + 15, 210);
  equal(checksum(n) >>> 0, total >>> 0);
}
equal(main(), 0);`
		ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
		defer cancel()
		if b, err := engine.Command(ctx, script, base64.StdEncoding.EncodeToString(module)).CombinedOutput(); err != nil {
			t.Fatalf("%v\n%s", err, b)
		}
	})
	for _, backend := range []string{"host C", "arm64", "verified ARM64"} {
		t.Run(backend, func(t *testing.T) {
			out := filepath.Join(t.TempDir(), "program")
			args := []string{"-o", out, source}
			switch backend {
			case "arm64":
				if runtime.GOARCH != "arm64" {
					t.Skip("requires an ARM64 host")
				}
				args = append([]string{"--native"}, args...)
			case "verified ARM64":
				if runtime.GOARCH != "arm64" || (runtime.GOOS != "linux" && runtime.GOOS != "darwin") {
					t.Skip("requires an ARM64 host that can execute Oak's linked binary")
				}
				args = append([]string{"--verified", "--target", runtime.GOOS + "/arm64"}, args...)
			}
			code, log := oak(t, append([]string{"build"}, args...)...)
			if code != 0 {
				t.Fatalf("build exited %d\n%s", code, log)
			}
			if backend == "arm64" {
				// The executable inlines advance into checksum. The library
				// object also lowers the externally callable advance body.
				for _, symbol := range []string{"gcd32", "checksum", "main"} {
					if !strings.Contains(log, "asm unit "+symbol+": proven equal") {
						t.Fatalf("missing native verdict for %s\n%s", symbol, log)
					}
				}
				code, objectLog := oak(t, "build", "--native", "-o", out+".o", source)
				if code != 0 || !strings.Contains(objectLog, "asm unit advance: proven equal") {
					t.Fatalf("native object exit %d\n%s", code, objectLog)
				}
			}
			if b, err := exec.CommandContext(t.Context(), out).CombinedOutput(); err != nil {
				t.Fatalf("%v\n%s", err, b)
			}
		})
	}
}
