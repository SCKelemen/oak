package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// clockApp reads the native clocks through timenative and exits 0 when the
// wall clock is past 2020-01-01T00:00:00Z.
const clockApp = `import("time")
import("timenative")

main: (): i32 {
  store: [1]time.TimeSource
  source: [*]time.TimeSource = span(&store)
  timenative.timenative_source(source)
  now: time.Instant = time.time_now(source)
  now.nanos > i64(1577836800) * i64(1000000000) ? i32(0) | i32(1)
}
`

// timenative reads the operating system's clocks through shims the code
// generator defines (docs/spec/90-backend.md §2a), so the same program runs
// natively and as a wasip1/wasm32 module, whose wasi-libc spells clockid_t
// as a pointer, and a freestanding build is refused with a pointer to
// timehost.
func TestNativeClockOnEveryHostedTarget(t *testing.T) {
	app := filepath.Join(t.TempDir(), "clock")
	if err := os.MkdirAll(app, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(app, "main.oak"), []byte(clockApp), 0o644); err != nil {
		t.Fatal(err)
	}
	out := t.TempDir()
	binary := filepath.Join(out, "clock")
	if code, log := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("native build exited %d\n%s", code, log)
	}
	if err := exec.Command(binary).Run(); err != nil {
		t.Fatalf("native clock: %v", err)
	}
	requireWASIZig(t)
	module := filepath.Join(out, "clock.wasm")
	if code, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, app); code != 0 {
		t.Fatalf("WASI build exited %d\n%s", code, log)
	}
	if code, log := oak(t, "build", "--target", "freestanding/arm64", "-o", filepath.Join(out, "clock.o"), app); code == 0 || !strings.Contains(log, "timehost") {
		t.Fatalf("freestanding build: exit %d, want a refusal naming timehost\n%s", code, log)
	}
	// The minimal JavaScript WASI host has no clock_time_get; Wasmtime does.
	if _, err := exec.LookPath("wasmtime"); err != nil {
		if os.Getenv("OAK_REQUIRE_WASI_TESTS") == "1" {
			t.Fatal("OAK_REQUIRE_WASI_TESTS=1 but wasmtime is not on PATH")
		}
		t.Skip("wasmtime is not on PATH; the module was built but not run")
	}
	if status := runWASIModule(t, module); status != 0 {
		t.Fatalf("WASI clock: exit status %d, want 0", status)
	}
}
