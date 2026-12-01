package main

import (
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/internal/wasmtest"
)

// The wasip1/wasm32 target compiles Oak's C against wasi-libc into a WASI
// preview 1 command module (docs/spec/90-backend.md §2a). These tests build
// through the CLI and run the modules: under Wasmtime when it is on PATH,
// otherwise under the selected JavaScript engine with tools/lanes/run.mjs's
// minimal WASI host, which reports the exit status. With
// OAK_REQUIRE_WASI_TESTS=1 (CI) a missing Zig or runtime fails the test.

func requireWASIZig(t *testing.T) {
	t.Helper()
	if _, err := exec.LookPath("zig"); err != nil {
		if os.Getenv("OAK_REQUIRE_WASI_TESTS") == "1" {
			t.Fatal("OAK_REQUIRE_WASI_TESTS=1 but zig is not on PATH")
		}
		t.Skip("zig is not on PATH; it compiles wasip1/wasm32 modules")
	}
}

// runWASIModule runs module and returns its exit status.
func runWASIModule(t *testing.T, module string) int {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	if wasmtime, err := exec.LookPath("wasmtime"); err == nil {
		cmd := exec.CommandContext(ctx, wasmtime, "run", module)
		out, err := cmd.CombinedOutput()
		var exitErr *exec.ExitError
		if errors.As(err, &exitErr) {
			return exitErr.ExitCode()
		}
		if err != nil {
			t.Fatalf("wasmtime: %v\n%s", err, out)
		}
		return 0
	} else if os.Getenv("OAK_REQUIRE_WASI_TESTS") == "1" {
		t.Fatal("OAK_REQUIRE_WASI_TESTS=1 but wasmtime is not on PATH")
	}
	engine := wasmtest.Require(t)
	var stderr bytes.Buffer
	cmd := engine.RunFile(ctx, filepath.Join("tools", "lanes", "run.mjs"), module)
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	status, convErr := strconv.Atoi(strings.TrimSpace(string(out)))
	if err != nil || convErr != nil {
		t.Fatalf("WASI host: %v (output %q)\n%s", err, out, stderr.String())
	}
	return status
}

func TestBuildWASIModules(t *testing.T) {
	requireWASIZig(t)
	dir := t.TempDir()
	// Standard-library programs that exit 42 when their checks hold.
	for _, source := range []string{
		"examples/stdlib_ring.oak",
		"examples/stdlib_strings.oak",
		"examples/stdlib_priority_queue.oak",
		"compiler/testdata/grapheme_blocks.oak",
		"examples/verification_quantum.oak",
	} {
		module := filepath.Join(dir, strings.TrimSuffix(filepath.Base(source), ".oak")+".wasm")
		if code, out := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, source); code != 0 {
			t.Fatalf("%s: build exited %d\n%s", source, code, out)
		}
		data, err := os.ReadFile(module)
		if err != nil || !bytes.HasPrefix(data, []byte("\x00asm\x01\x00\x00\x00")) {
			t.Fatalf("%s: not a Wasm module: %v", source, err)
		}
		// Debug information is stripped: wasi-libc's alone is ~900 KB.
		if len(data) > 256<<10 {
			t.Errorf("%s: module is %d bytes; debug information should be stripped", source, len(data))
		}
		if status := runWASIModule(t, module); status != 42 {
			t.Fatalf("%s: exit status %d, want 42", source, status)
		}
	}
	// Oak's linker and the verified profile have no Wasm container.
	for _, flags := range [][]string{{"--link", "oak"}, {"--verified"}} {
		args := append(append([]string{"build", "--target", "wasip1/wasm32"}, flags...), "-o", filepath.Join(dir, "refused.wasm"), "examples/stdlib_ring.oak")
		if code, out := oak(t, args...); code == 0 || !strings.Contains(out, "no native executable format for wasip1/wasm32") {
			t.Fatalf("%v: exit %d\n%s", flags, code, out)
		}
	}
}

// Without -o, the module is named after the package, with .wasm.
func TestBuildWASIDefaultName(t *testing.T) {
	requireWASIZig(t)
	work := t.TempDir()
	app := filepath.Join(work, "answer")
	if err := os.MkdirAll(app, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(app, "main.oak"), []byte("main: (): i32 = i32(7)\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	root, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir(work)
	if code, out := oak(t, "build", "--target", "wasip1/wasm32", "answer"); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	module := filepath.Join(work, "answer.wasm")
	if _, err := os.Stat(module); err != nil {
		t.Fatalf("no answer.wasm: %v", err)
	}
	t.Chdir(root) // runWASIModule finds tools/lanes/run.mjs from the repository root
	if status := runWASIModule(t, module); status != 7 {
		t.Fatalf("exit status %d, want 7", status)
	}
}

// oak run executes a WASI module through Wasmtime; without it the command
// refuses before building.
func TestRunWASIModule(t *testing.T) {
	requireWASIZig(t)
	app := t.TempDir()
	if err := os.WriteFile(filepath.Join(app, "main.oak"), []byte("main: (): i32 = i32(7)\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "run", "--target", "wasip1/wasm32", app)
	if _, err := exec.LookPath("wasmtime"); err != nil {
		if os.Getenv("OAK_REQUIRE_WASI_TESTS") == "1" {
			t.Fatal("OAK_REQUIRE_WASI_TESTS=1 but wasmtime is not on PATH")
		}
		if code != 2 || !strings.Contains(out, "install Wasmtime") {
			t.Fatalf("oak run without a WASI runtime: exit %d\n%s", code, out)
		}
		return
	}
	if code != 7 {
		t.Fatalf("oak run: exit %d, want 7\n%s", code, out)
	}
}
