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
		{"self-hosted proof", []string{"-solver", "self", "-cross", "none"}, "lowered to clauses in Oak and checked in Oak"},
		{"SAT cross-check", []string{"-solver", "sat"}, "checked in Go and in Oak"},
	} {
		t.Run(mode.name, func(t *testing.T) {
			var output bytes.Buffer
			code := proveCommand(append(mode.args, source), &output, &output)
			text := output.String()
			if code != 0 || !strings.Contains(text, "advance_step:") || !strings.Contains(text, mode.certificate) || !strings.Contains(text, "oak prove: 1 decided") {
				t.Fatalf("exit %d\n%s", code, text)
			}
		})
	}
	t.Run("core wasm", func(t *testing.T) {
		engine := wasmtest.Require(t)
		out := filepath.Join(t.TempDir(), "program.wasm")
		if code, log := runCLI(t, buildPackage, []string{"-target", "core/wasm32", "-o", out, source}); code != 0 {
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
	for _, backend := range []string{"host C", "arm64", "verified Linux ARM64"} {
		t.Run(backend, func(t *testing.T) {
			out := filepath.Join(t.TempDir(), "program")
			args := []string{"-o", out, source}
			switch backend {
			case "arm64":
				if runtime.GOARCH != "arm64" {
					t.Skip("requires an ARM64 host")
				}
				args = append([]string{"-native"}, args...)
			case "verified Linux ARM64":
				if runtime.GOOS != "linux" || runtime.GOARCH != "arm64" {
					t.Skip("requires Linux ARM64 to execute Oak's linked ELF")
				}
				args = append([]string{"-verified", "-target", "linux/arm64"}, args...)
			}
			code, log := runCLI(t, buildPackage, args)
			if code != 0 {
				t.Fatalf("build exited %d\n%s", code, log)
			}
			if backend == "arm64" {
				// An executable lowers only the bodies main reaches after
				// inlining (docs/spec/94-assembler.md, "Entry reachability
				// for executables"). advance is folded into checksum, whose
				// proof covers it, so the image has no advance body; the
				// core wasm lane above still checks advance as an export.
				for _, symbol := range []string{"gcd32", "checksum", "main"} {
					if !strings.Contains(log, "asm unit "+symbol+": proven equal") {
						t.Fatalf("missing native verdict for %s\n%s", symbol, log)
					}
				}
			}
			if b, err := exec.CommandContext(t.Context(), out).CombinedOutput(); err != nil {
				t.Fatalf("%v\n%s", err, b)
			}
		})
	}
}
