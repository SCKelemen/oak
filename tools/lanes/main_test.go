package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func sha256Hex(s string) string {
	sum := sha256.Sum256([]byte(s))
	return hex.EncodeToString(sum[:])
}

func TestAgrees(t *testing.T) {
	for _, c := range []struct {
		reference, cell string
		want            bool
	}{
		{"42", "42", true},
		{"42", "41", false},
		{"42", "trap", false},
		{"42", "crash", false},
		{"42", "sanitize", false},
		{"42", "timeout", false},
		{"0", "trap", false},
		{"trap", "0", false},
		{"trap", "trap", true},
		{"trap", "crash", false},
		{"trap", "timeout", false},
		{"trap", "sanitize", false},
		{"timeout", "timeout", true},
		{"timeout", "trap", true},      // a Wasm engine's call stack runs out
		{"timeout", "crash", true},     // a native stack overflow
		{"timeout", "0", false},        // a value where the reference has none
		{"timeout", "sanitize", false}, // a sanitizer report never agrees
		{"1", "sanitize", false},
		{"sanitize", "sanitize", false},
	} {
		if got := agrees(c.reference, c.cell); got != c.want {
			t.Errorf("agrees(%q, %q) = %v, want %v", c.reference, c.cell, got, c.want)
		}
	}
}

func TestExpectedExitFromFileName(t *testing.T) {
	for name, want := range map[string]string{
		"compiler/testdata/syntax/control/break.exit42.oak":     "42",
		"compiler/testdata/syntax/literals/unicode.exit242.oak": "242",
		"golden/records_0_source.oak":                           "",
	} {
		got := ""
		if m := expectedExit.FindStringSubmatch(name); m != nil {
			got = m[1]
		}
		if got != want {
			t.Errorf("%s: expected exit %q, want %q", name, got, want)
		}
	}
}

func TestDeclaresMain(t *testing.T) {
	if !declaresMain.MatchString("x: i32 = 1\nmain: (): i32 = 0\n") {
		t.Error("a top-level main was not found")
	}
	if declaresMain.MatchString("  main: (): i32 = 0\n") {
		t.Error("an indented main is not a top-level declaration")
	}
}

func TestSelectLanes(t *testing.T) {
	all := []lane{
		{name: "c"},
		{name: "c-opt0", optIn: true},
		{name: "c-opt2", optIn: true},
		{name: "c-sanitize", optIn: true},
		{name: "native"},
		{name: "wasm"},
	}
	got, err := selectLanes(all, "wasm, c")
	if err != nil || len(got) != 2 || got[0].name != "c" || got[1].name != "wasm" {
		t.Fatalf("selectLanes(wasm, c) = %v, %v; want [c wasm] in table order", got, err)
	}
	if _, err := selectLanes(all, "c,nope"); err == nil {
		t.Fatal("an unknown lane name must be refused")
	}
	// Empty selection preserves the backward-compatible default matrix (excludes opt-in lanes).
	def, err := selectLanes(all, "")
	if err != nil || len(def) != 3 || def[0].name != "c" || def[1].name != "native" || def[2].name != "wasm" {
		t.Fatalf("default selection = %v, %v; want [c native wasm]", def, err)
	}
	// Explicit selection includes opt-in C optimization and sanitizer lanes in table order.
	opt, err := selectLanes(all, "c-sanitize, c, c-opt2, c-opt0")
	if err != nil || len(opt) != 4 || opt[0].name != "c" || opt[1].name != "c-opt0" || opt[2].name != "c-opt2" || opt[3].name != "c-sanitize" {
		t.Fatalf("explicit opt-in selection = %v, %v; want [c c-opt0 c-opt2 c-sanitize]", opt, err)
	}
}

func TestDefaultMatrixBackwardCompatible(t *testing.T) {
	ls, err := selectLanes(lanes(&env{}), "")
	if err != nil {
		t.Fatalf("selectLanes default: %v", err)
	}
	want := []string{"c", "native", "oak-link", "verified", "oak-link-linux", "verified-linux", "wasm", "wasip1"}
	if len(ls) != len(want) {
		t.Fatalf("default lanes count = %d, want %d (%v)", len(ls), len(want), ls)
	}
	for i, w := range want {
		if ls[i].name != w {
			t.Fatalf("default lane[%d] = %q, want %q", i, ls[i].name, w)
		}
	}
	// Existing CI --require sets must validate cleanly against default selection.
	for _, req := range []string{
		"c,native,oak-link,verified,oak-link-linux,verified-linux,wasm,wasip1",
		"c,native,oak-link,verified,wasm,wasip1",
	} {
		if _, err := selectLanes(ls, req); err != nil {
			t.Fatalf("--require %q rejected against default lanes: %v", req, err)
		}
	}
}

func TestUnmetRequirements(t *testing.T) {
	results := []result{
		{File: "a.oak", Cells: map[string]string{"c": "42", "wasm": "-", "wasip1": "refuse", "native": "trap"}},
		{File: "b.oak", Cells: map[string]string{"c": "7", "wasm": "-", "wasip1": "build-error", "native": "7"}},
	}
	if got := unmetRequirements([]string{"c", "native"}, results); len(got) != 0 {
		t.Fatalf("lanes that ran a program are met, got %v", got)
	}
	got := unmetRequirements([]string{"c", "wasm", "wasip1"}, results)
	if len(got) != 2 || got[0] != "wasm" || got[1] != "wasip1" {
		t.Fatalf("an unavailable lane and one that ran nothing are unmet, got %v", got)
	}
	if got := unmetRequirements(nil, results); len(got) != 0 {
		t.Fatalf("no requirement is met, got %v", got)
	}
}

func TestClassifyAgreementAndDisagreement(t *testing.T) {
	runStub := func(*env, string) outcome { return outcome{} }
	ls := []lane{
		{name: "c", run: runStub},
		{name: "c-opt2", run: runStub},
		{name: "wasm", run: runStub},
	}

	t.Run("identical exit and identical stdout agree", func(t *testing.T) {
		r := classifyResult(ls, "hello.oak", map[string]outcome{
			"c":      makeExecutedOutcome("0", []byte("hello from lanes\n"), false, true),
			"c-opt2": makeExecutedOutcome("0", []byte("hello from lanes\n"), false, true),
			"wasm":   makeExecutedOutcome("0", []byte("hello from lanes\n"), false, true),
		}, false)
		if len(r.Disagree) != 0 {
			t.Fatalf("expected AGREE, got disagreements: %+v", r.Disagreements)
		}
		wantHash := sha256Hex("hello from lanes\n")
		if r.StdoutSHA256["c"] != wantHash || r.StdoutSHA256["c-opt2"] != wantHash {
			t.Fatalf("stdout_sha256 = %v, want %s", r.StdoutSHA256, wantHash)
		}
	})

	t.Run("exit mismatch disagrees", func(t *testing.T) {
		r := classifyResult(ls[:2], "calc.oak", map[string]outcome{
			"c":      makeExecutedOutcome("42", []byte("same\n"), false, true),
			"c-opt2": makeExecutedOutcome("41", []byte("same\n"), false, true),
		}, false)
		if len(r.Disagree) != 1 || r.Disagree[0] != "c-opt2" {
			t.Fatalf("expected c-opt2 DISAGREE, got %+v", r)
		}
		if r.Disagreements[0].Kind != "exit" {
			t.Fatalf("kind = %q, want exit (%+v)", r.Disagreements[0].Kind, r.Disagreements[0])
		}
	})

	t.Run("same exit 0 different stdout disagrees", func(t *testing.T) {
		r := classifyResult(ls[:2], "hello.oak", map[string]outcome{
			"c":      makeExecutedOutcome("0", []byte("hello\n"), false, true),
			"c-opt2": makeExecutedOutcome("0", []byte("world\n"), false, true),
		}, false)
		if len(r.Disagree) != 1 || r.Disagree[0] != "c-opt2" {
			t.Fatalf("expected c-opt2 DISAGREE, got %+v", r)
		}
		d := r.Disagreements[0]
		if d.Kind != "stdout" || !strings.Contains(d.Message, "byte 0") {
			t.Fatalf("unexpected stdout disagreement: %+v", d)
		}
		if d.Expected != sha256Hex("hello\n") || d.Got != sha256Hex("world\n") {
			t.Fatalf("expected/got hashes mismatch: %+v", d)
		}
	})

	t.Run("same exit0 filename different stdout disagrees", func(t *testing.T) {
		r := classifyResult(ls[:2], "hello.exit0.oak", map[string]outcome{
			"c":      makeExecutedOutcome("0", []byte("abc\n"), false, true),
			"c-opt2": makeExecutedOutcome("0", []byte("abX\n"), false, true),
		}, false)
		if len(r.Disagree) != 1 || r.Disagree[0] != "c-opt2" || r.Disagreements[0].Kind != "stdout" {
			t.Fatalf("expected stdout DISAGREE on .exit0.oak, got %+v", r)
		}
		if !strings.Contains(r.Disagreements[0].Message, "byte 2") {
			t.Fatalf("expected byte 2 offset in message, got %q", r.Disagreements[0].Message)
		}
	})

	t.Run("stdout truncation mismatch disagrees", func(t *testing.T) {
		r := classifyResult(ls[:2], "big.oak", map[string]outcome{
			"c":      makeExecutedOutcome("0", []byte("aaaa"), true, true),
			"c-opt2": makeExecutedOutcome("0", []byte("aaaa"), false, true),
		}, false)
		if len(r.Disagree) != 1 || r.Disagree[0] != "c-opt2" || r.Disagreements[0].Kind != "stdout" {
			t.Fatalf("expected truncation DISAGREE, got %+v", r)
		}
	})

	t.Run("lane without stdout capture does not falsely disagree on stdout", func(t *testing.T) {
		r := classifyResult(ls[:2], "hello.oak", map[string]outcome{
			"c":      makeExecutedOutcome("0", []byte("hello\n"), false, true),
			"c-opt2": makeExecutedOutcome("0", nil, false, false),
		}, false)
		if len(r.Disagree) != 0 {
			t.Fatalf("expected AGREE when second lane does not capture stdout, got %+v", r.Disagreements)
		}
	})

	t.Run("trap vs exit 0 disagrees", func(t *testing.T) {
		r := classifyResult(ls[:2], "trap.oak", map[string]outcome{
			"c":      makeExecutedOutcome("0", nil, false, true),
			"c-opt2": {Status: "trap", Detail: "trace/BPT trap"},
		}, false)
		if len(r.Disagree) != 1 || r.Disagree[0] != "c-opt2" || r.Disagreements[0].Kind != "trap" {
			t.Fatalf("expected trap DISAGREE, got %+v", r)
		}
	})

	t.Run("reference trap vs lane exit 0 disagrees", func(t *testing.T) {
		r := classifyResult(ls[:2], "trap.oak", map[string]outcome{
			"c":      {Status: "trap", Detail: "trace/BPT trap"},
			"c-opt2": makeExecutedOutcome("0", nil, false, true),
		}, false)
		if len(r.Disagree) != 1 || r.Disagree[0] != "c-opt2" || r.Disagreements[0].Kind != "trap" {
			t.Fatalf("expected DISAGREE when reference traps and lane exits 0, got %+v", r)
		}
	})

	t.Run("trap vs trap agrees", func(t *testing.T) {
		r := classifyResult(ls[:2], "trap.oak", map[string]outcome{
			"c":      {Status: "trap", Detail: "trace/BPT trap"},
			"c-opt2": {Status: "trap"},
		}, false)
		if len(r.Disagree) != 0 {
			t.Fatalf("expected trap vs trap AGREE, got %+v", r.Disagreements)
		}
	})

	t.Run("refusal or unavailable alongside numeric exit agrees", func(t *testing.T) {
		r := classifyResult(ls, "prog.oak", map[string]outcome{
			"c":      makeExecutedOutcome("42", []byte("ok\n"), false, true),
			"c-opt2": {Status: "refuse"},
			"wasm":   {Status: "-"},
		}, false)
		if len(r.Disagree) != 0 {
			t.Fatalf("refuse and '-' are admission info, expected AGREE, got %+v", r.Disagreements)
		}
	})

	t.Run("sanitizer report fails agreement even if reference exits 1", func(t *testing.T) {
		sanLanes := []lane{{name: "c", run: runStub}, {name: "c-sanitize", run: runStub}}
		r := classifyResult(sanLanes, "ub.oak", map[string]outcome{
			"c":          makeExecutedOutcome("1", nil, false, true),
			"c-sanitize": {Status: "sanitize", Detail: "AddressSanitizer"},
		}, false)
		if len(r.Disagree) != 1 || r.Disagree[0] != "c-sanitize" || r.Disagreements[0].Kind != "sanitize" {
			t.Fatalf("expected sanitizer DISAGREE, got %+v", r)
		}
	})

	t.Run("peer disagreement caught even when c is not selected", func(t *testing.T) {
		pair := []lane{{name: "c-opt0", run: runStub}, {name: "c-opt2", run: runStub}}
		r := classifyResult(pair, "prog.oak", map[string]outcome{
			"c-opt0": makeExecutedOutcome("0", []byte("one\n"), false, true),
			"c-opt2": makeExecutedOutcome("0", []byte("two\n"), false, true),
		}, false)
		if len(r.Disagree) != 1 || r.Disagree[0] != "c-opt2" || r.Disagreements[0].Kind != "stdout" {
			t.Fatalf("expected peer stdout DISAGREE without c lane, got %+v", r)
		}
	})
}

func TestRequireExecution(t *testing.T) {
	e := &env{work: t.TempDir()}
	build := func(*env, string, string) (string, error) { return "program", nil }
	refuse := func(*env, string, string) (string, error) { return "", errors.New("refused") }
	run := func(*env, string) outcome { return makeExecutedOutcome("42", nil, false, true) }
	for _, tc := range []struct {
		name   string
		source string
		lane   lane
	}{
		{"refused target", "program.exit42.oak", lane{name: "test", build: refuse, run: run}},
		{"unavailable engine", "program.exit42.oak", lane{name: "test", build: build, run: func(*env, string) outcome { return outcome{Status: "-"} }}},
		{"build only", "program.exit42.oak", lane{name: "test", build: build}},
		{"absent reference", "program.oak", lane{name: "c", build: refuse, run: run}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if r := evaluate(e, []lane{tc.lane}, tc.source, true); len(r.Disagree) != 1 {
				t.Fatalf("required lane passed: %+v", r)
			}
			if r := evaluate(e, []lane{tc.lane}, tc.source, false); len(r.Disagree) != 0 {
				t.Fatalf("unexpected exploratory failure: %+v", r)
			}
		})
	}
	if r := evaluate(e, []lane{{name: "c", build: build, run: run}}, "program.oak", true); len(r.Disagree) != 0 || r.Reference != "42" {
		t.Fatalf("matching result: %+v", r)
	}
}

func TestLimitedBuffer(t *testing.T) {
	b := &limitedBuffer{limit: 5}
	n, err := b.Write([]byte("hel"))
	if err != nil || n != 3 || b.truncated {
		t.Fatalf("first write: n=%d err=%v truncated=%v", n, err, b.truncated)
	}
	n, err = b.Write([]byte("lo world"))
	if err != nil || n != 8 || !b.truncated {
		t.Fatalf("second write: n=%d err=%v truncated=%v", n, err, b.truncated)
	}
	if got := b.buf.String(); got != "hello" {
		t.Fatalf("captured = %q, want %q", got, "hello")
	}
}

func TestRunNativeCapturesStdoutAndClassifiesSignals(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("shell script test requires unix")
	}
	dir := t.TempDir()
	writeScript := func(name, body string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte("#!/bin/sh\n"+body+"\n"), 0o755); err != nil {
			t.Fatal(err)
		}
		return p
	}
	e := &env{timeout: 15 * time.Second}

	t.Run("captures stdout bytes and exit code", func(t *testing.T) {
		bin := writeScript("out.sh", `printf 'hello\nworld\n'; exit 7`)
		got := e.runNative(bin)
		if got.Status != "7" || !got.CapturesStdout || string(got.stdout) != "hello\nworld\n" {
			t.Fatalf("got %+v (stdout=%q)", got, string(got.stdout))
		}
		if got.StdoutSHA256 != sha256Hex("hello\nworld\n") || got.StdoutBytes != 12 {
			t.Fatalf("unexpected stdout metadata: %+v", got)
		}
	})

	t.Run("classifies SIGABRT as trap", func(t *testing.T) {
		bin := writeScript("abort.sh", `kill -ABRT $$`)
		got := e.runNative(bin)
		if got.Status != "trap" {
			t.Fatalf("SIGABRT classified as %q, want trap (detail=%q)", got.Status, got.Detail)
		}
	})

	t.Run("classifies SIGKILL as crash", func(t *testing.T) {
		bin := writeScript("kill.sh", `kill -KILL $$`)
		got := e.runNative(bin)
		if got.Status != "crash" {
			t.Fatalf("SIGKILL classified as %q, want crash (detail=%q)", got.Status, got.Detail)
		}
	})

	t.Run("detects sanitizer report on stderr", func(t *testing.T) {
		bin := writeScript("asan.sh", `echo '==1==ERROR: AddressSanitizer: heap-buffer-overflow' >&2; exit 1`)
		got := e.runNativeSanitized(bin)
		if got.Status != "sanitize" || got.Detail != "AddressSanitizer" {
			t.Fatalf("sanitizer report classified as %+v, want status=sanitize detail=AddressSanitizer", got)
		}
	})
}

func TestFailedEngineCannotSupplyAnExitStatus(t *testing.T) {
	e := &env{engine: []string{"sh", "-c", "echo 42; exit 1"}, timeout: 10 * time.Second}
	if got := e.runWasm(filepath.Join(t.TempDir(), "module.wasm")); got.Status != "engine error" {
		t.Fatalf("failed engine reported %q", got.Status)
	}
}

func TestRunWasmJSONProtocolAndPlainCompatibility(t *testing.T) {
	engine := findEngine()
	if engine == nil {
		t.Skip("no node or deno engine on PATH")
	}
	dir := t.TempDir()
	script := filepath.Join(dir, "run.mjs")
	if err := os.WriteFile(script, runScript, 0o644); err != nil {
		t.Fatal(err)
	}

	// Minimal valid core Wasm module exporting main(): i32 returning 42.
	// (module (func (export "main") (result i32) i32.const 42))
	coreExit42 := []byte{
		0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic + version
		0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f, // type: () -> i32
		0x03, 0x02, 0x01, 0x00, // func 0: type 0
		0x07, 0x08, 0x01, 0x04, 'm', 'a', 'i', 'n', 0x00, 0x00, // export "main"
		0x0a, 0x06, 0x01, 0x04, 0x00, 0x41, 0x2a, 0x0b, // code: i32.const 42; end
	}
	exit42Mod := filepath.Join(dir, "exit42.wasm")
	if err := os.WriteFile(exit42Mod, coreExit42, 0o644); err != nil {
		t.Fatal(err)
	}

	// Minimal valid core Wasm module exporting main(): i32 that traps (unreachable).
	coreTrap := []byte{
		0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
		0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f,
		0x03, 0x02, 0x01, 0x00,
		0x07, 0x08, 0x01, 0x04, 'm', 'a', 'i', 'n', 0x00, 0x00,
		0x0a, 0x05, 0x01, 0x03, 0x00, 0x00, 0x0b, // code: unreachable; end
	}
	trapMod := filepath.Join(dir, "trap.wasm")
	if err := os.WriteFile(trapMod, coreTrap, 0o644); err != nil {
		t.Fatal(err)
	}

	// Minimal WASI module: writes "hi!\n" to fd 1 and "err\n" to fd 2, then calls proc_exit(0).
	// Memory layout:
	//   offset 0:  iovec for stdout { ptr: 32, len: 4 }
	//   offset 8:  iovec for stderr { ptr: 40, len: 4 }
	//   offset 16: nwritten scratch (4 bytes)
	//   offset 32: "hi!\n"
	//   offset 40: "err\n"
	wasiHello := buildMinimalWASIWriteModule("hi!\n", "err\n", 0)
	wasiMod := filepath.Join(dir, "wasi.wasm")
	if err := os.WriteFile(wasiMod, wasiHello, 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. Plain mode (backward compatibility for wasip1_cli_test.go and scripts):
	//    must print plain "42" with no ANSI color escape codes even under Deno.
	plainArgs := append(append([]string{}, engine[1:]...), script, exit42Mod)
	plainOut, err := exec.Command(engine[0], plainArgs...).Output()
	if err != nil {
		t.Fatalf("plain run.mjs failed: %v", err)
	}
	if strings.TrimSpace(string(plainOut)) != "42" {
		t.Fatalf("plain run.mjs stdout = %q, want \"42\"", string(plainOut))
	}

	// 2. JSON mode via env.runWasm: captures exit status, trap, and WASI stdout separately from stderr.
	e := &env{engine: append(append([]string{}, engine...), script, "--json"), timeout: 5 * time.Second}
	got42 := e.runWasm(exit42Mod)
	if got42.Status != "42" || !got42.CapturesStdout || got42.StdoutBytes != 0 {
		t.Fatalf("core exit42 outcome = %+v", got42)
	}

	gotTrap := e.runWasm(trapMod)
	if gotTrap.Status != "trap" {
		t.Fatalf("core trap outcome = %+v, want status=trap", gotTrap)
	}

	gotWASI := e.runWasm(wasiMod)
	if gotWASI.Status != "0" || !gotWASI.CapturesStdout || string(gotWASI.stdout) != "hi!\n" || gotWASI.StdoutTruncated {
		t.Fatalf("wasi stdout outcome = %+v (stdout=%q)", gotWASI, string(gotWASI.stdout))
	}
	if gotWASI.StdoutSHA256 != sha256Hex("hi!\n") {
		t.Fatalf("wasi stdout_sha256 = %q, want %q", gotWASI.StdoutSHA256, sha256Hex("hi!\n"))
	}

	// 3. Truncation cap in --json mode.
	eSmall := &env{engine: append(append([]string{}, engine...), script, "--json", "--max-stdout", "2"), timeout: 5 * time.Second}
	gotTrunc := eSmall.runWasm(wasiMod)
	if gotTrunc.Status != "0" || !gotTrunc.StdoutTruncated || string(gotTrunc.stdout) != "hi" {
		t.Fatalf("truncated wasi outcome = %+v (stdout=%q)", gotTrunc, string(gotTrunc.stdout))
	}
}

// buildMinimalWASIWriteModule encodes a tiny valid WASI preview 1 module that
// writes stdoutMsg to fd 1, stderrMsg to fd 2, and calls proc_exit(exitCode).
func buildMinimalWASIWriteModule(stdoutMsg, stderrMsg string, exitCode int) []byte {
	var mod []byte
	mod = append(mod, 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00)

	appendSection := func(id byte, body []byte) {
		mod = append(mod, id)
		mod = append(mod, encodeULEB128(uint32(len(body)))...)
		mod = append(mod, body...)
	}

	// Type section:
	//   type 0: fd_write (i32, i32, i32, i32) -> (i32)
	//   type 1: proc_exit (i32) -> ()
	//   type 2: _start () -> ()
	appendSection(1, []byte{
		0x03,
		0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f,
		0x60, 0x01, 0x7f, 0x00,
		0x60, 0x00, 0x00,
	})

	// Import section:
	//   func 0: wasi_snapshot_preview1.fd_write (type 0)
	//   func 1: wasi_snapshot_preview1.proc_exit (type 1)
	var imp []byte
	imp = append(imp, 0x02)
	addImport := func(modName, fieldName string, typeIdx byte) {
		imp = append(imp, byte(len(modName)))
		imp = append(imp, modName...)
		imp = append(imp, byte(len(fieldName)))
		imp = append(imp, fieldName...)
		imp = append(imp, 0x00, typeIdx)
	}
	addImport("wasi_snapshot_preview1", "fd_write", 0)
	addImport("wasi_snapshot_preview1", "proc_exit", 1)
	appendSection(2, imp)

	// Function section: func 2 (_start) has type 2.
	appendSection(3, []byte{0x01, 0x02})

	// Memory section: 1 page (min=1).
	appendSection(5, []byte{0x01, 0x00, 0x01})

	// Export section: memory (0), _start (func 2).
	var exp []byte
	exp = append(exp, 0x02)
	exp = append(exp, byte(len("memory")))
	exp = append(exp, "memory"...)
	exp = append(exp, 0x02, 0x00)
	exp = append(exp, byte(len("_start")))
	exp = append(exp, "_start"...)
	exp = append(exp, 0x00, 0x02)
	appendSection(7, exp)

	// Code section: _start body:
	//   fd_write(1, 0, 1, 16); drop
	//   fd_write(2, 8, 1, 16); drop
	//   proc_exit(exitCode)
	var fn []byte
	fn = append(fn, 0x00) // 0 locals
	fn = append(fn, 0x41, 0x01, 0x41, 0x00, 0x41, 0x01, 0x41, 0x10, 0x10, 0x00, 0x1a)
	fn = append(fn, 0x41, 0x02, 0x41, 0x08, 0x41, 0x01, 0x41, 0x10, 0x10, 0x00, 0x1a)
	fn = append(fn, 0x41)
	fn = append(fn, encodeSLEB128(int32(exitCode))...)
	fn = append(fn, 0x10, 0x01)
	fn = append(fn, 0x0b)
	var codeSec []byte
	codeSec = append(codeSec, 0x01)
	codeSec = append(codeSec, encodeULEB128(uint32(len(fn)))...)
	codeSec = append(codeSec, fn...)
	appendSection(10, codeSec)

	// Data section: one active segment at offset 0 containing iovecs + messages.
	var dataBuf []byte
	putU32 := func(v uint32) {
		dataBuf = append(dataBuf, byte(v), byte(v>>8), byte(v>>16), byte(v>>24))
	}
	stdoutOff := uint32(32)
	stderrOff := stdoutOff + uint32(len(stdoutMsg))
	putU32(stdoutOff)
	putU32(uint32(len(stdoutMsg)))
	putU32(stderrOff)
	putU32(uint32(len(stderrMsg)))
	for len(dataBuf) < int(stdoutOff) {
		dataBuf = append(dataBuf, 0)
	}
	dataBuf = append(dataBuf, stdoutMsg...)
	dataBuf = append(dataBuf, stderrMsg...)

	var dataSec []byte
	dataSec = append(dataSec, 0x01, 0x00, 0x41, 0x00, 0x0b)
	dataSec = append(dataSec, encodeULEB128(uint32(len(dataBuf)))...)
	dataSec = append(dataSec, dataBuf...)
	appendSection(11, dataSec)

	return mod
}

func encodeULEB128(v uint32) []byte {
	var out []byte
	for {
		b := byte(v & 0x7f)
		v >>= 7
		if v != 0 {
			b |= 0x80
		}
		out = append(out, b)
		if v == 0 {
			return out
		}
	}
}

func encodeSLEB128(v int32) []byte {
	var out []byte
	for {
		b := byte(v & 0x7f)
		v >>= 7
		done := (v == 0 && b&0x40 == 0) || (v == -1 && b&0x40 != 0)
		if !done {
			b |= 0x80
		}
		out = append(out, b)
		if done {
			return out
		}
	}
}

func TestEndToEndOakLanesExitAndStdoutAgreement(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping end-to-end oak build test in -short mode")
	}

	tmp := t.TempDir()
	oakBin := filepath.Join(tmp, "oak")
	if runtime.GOOS == "windows" {
		oakBin += ".exe"
	}

	// Build the real oak binary from the repository root (two levels above tools/lanes).
	buildCmd := exec.Command("go", "build", "-o", oakBin, ".")
	buildCmd.Dir = filepath.Join("..", "..")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("go build oak failed: %v\n%s", err, out)
	}

	// Fixture 1: pure scalar arithmetic exit status program.
	scalarFile := filepath.Join(tmp, "scalar.oak")
	scalarSrc := `compute: (a: i32, b: i32): i32 = (a * i32(3)) + (b - i32(1))

main: (): i32 = compute(i32(10), i32(13))
`
	if err := os.WriteFile(scalarFile, []byte(scalarSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	// Fixture 2: import("host") program writing "hello from lanes\n" to stdout.
	helloFile := filepath.Join(tmp, "hello.oak")
	helloSrc := `import("host")

main: (): i32 {
  _ = host.host_write_all(host.host_stdout(), text_literal("hello from lanes\n"))
  i32(0)
}
`
	if err := os.WriteFile(helloFile, []byte(helloSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	t.Run("c, c-opt0, c-opt2, c-sanitize agree on exit status and stdout", func(t *testing.T) {
		var stdout, stderr bytes.Buffer
		code := runLanes(config{
			oak:              oakBin,
			jobs:             2,
			asJSON:           true,
			timeout:          30 * time.Second,
			only:             "c,c-opt0,c-opt2,c-sanitize",
			require:          "c,c-opt0,c-opt2,c-sanitize",
			requireExecution: true,
			files:            []string{scalarFile, helloFile},
		}, &stdout, &stderr)
		if code != 0 {
			t.Fatalf("runLanes exited %d\nstdout:\n%s\nstderr:\n%s", code, stdout.String(), stderr.String())
		}

		var got []result
		if err := json.Unmarshal(stdout.Bytes(), &got); err != nil {
			t.Fatalf("failed to parse JSON output: %v\n%s", err, stdout.String())
		}
		if len(got) != 2 {
			t.Fatalf("got %d results, want 2", len(got))
		}

		// Verify scalar fixture.
		scalarRes := got[0]
		if scalarRes.Reference != "42" || len(scalarRes.Disagree) != 0 {
			t.Fatalf("scalar result unexpected: %+v", scalarRes)
		}
		emptyHash := sha256Hex("")
		for _, laneName := range []string{"c", "c-opt0", "c-opt2", "c-sanitize"} {
			if scalarRes.Cells[laneName] != "42" {
				t.Errorf("scalar lane %s cell = %q, want 42", laneName, scalarRes.Cells[laneName])
			}
			if scalarRes.StdoutSHA256[laneName] != emptyHash {
				t.Errorf("scalar lane %s stdout_sha256 = %q, want %q", laneName, scalarRes.StdoutSHA256[laneName], emptyHash)
			}
		}

		// Verify import("host") stdout fixture.
		helloRes := got[1]
		if helloRes.Reference != "0" || len(helloRes.Disagree) != 0 {
			t.Fatalf("hello result unexpected: %+v", helloRes)
		}
		helloHash := sha256Hex("hello from lanes\n")
		for _, laneName := range []string{"c", "c-opt0", "c-opt2", "c-sanitize"} {
			if helloRes.Cells[laneName] != "0" {
				t.Errorf("hello lane %s cell = %q, want 0", laneName, helloRes.Cells[laneName])
			}
			if helloRes.StdoutSHA256[laneName] != helloHash {
				t.Errorf("hello lane %s stdout_sha256 = %q, want %q", laneName, helloRes.StdoutSHA256[laneName], helloHash)
			}
			if helloRes.Outcomes[laneName].StdoutBytes != len("hello from lanes\n") {
				t.Errorf("hello lane %s stdout_bytes = %d, want %d", laneName, helloRes.Outcomes[laneName].StdoutBytes, len("hello from lanes\n"))
			}
		}
	})

	t.Run("--require fails when a required lane ran 0 programs", func(t *testing.T) {
		// core/wasm32 refuses import("host"), so requiring wasm on hello.oak alone must exit 2.
		var stdout, stderr bytes.Buffer
		code := runLanes(config{
			oak:     oakBin,
			jobs:    1,
			timeout: 30 * time.Second,
			only:    "c,wasm",
			require: "c,wasm",
			files:   []string{helloFile},
		}, &stdout, &stderr)
		if code != 2 {
			t.Fatalf("expected exit code 2 for unmet --require, got %d\nstdout:\n%s\nstderr:\n%s", code, stdout.String(), stderr.String())
		}
		if !strings.Contains(stderr.String(), "wasm") {
			t.Fatalf("expected stderr to name unmet lane wasm, got %q", stderr.String())
		}
	})

	t.Run("core wasm agrees with C on scalar program", func(t *testing.T) {
		if findEngine() == nil {
			t.Skip("no node or deno engine on PATH")
		}
		var stdout, stderr bytes.Buffer
		code := runLanes(config{
			oak:              oakBin,
			jobs:             2,
			asJSON:           true,
			timeout:          30 * time.Second,
			only:             "c,wasm",
			require:          "c,wasm",
			requireExecution: true,
			files:            []string{scalarFile},
		}, &stdout, &stderr)
		if code != 0 {
			t.Fatalf("runLanes c,wasm exited %d\nstdout:\n%s\nstderr:\n%s", code, stdout.String(), stderr.String())
		}
		var got []result
		if err := json.Unmarshal(stdout.Bytes(), &got); err != nil {
			t.Fatalf("failed to parse JSON: %v\n%s", err, stdout.String())
		}
		if len(got) != 1 || got[0].Cells["wasm"] != "42" || got[0].StdoutSHA256["wasm"] != sha256Hex("") || len(got[0].Disagree) != 0 {
			t.Fatalf("unexpected c,wasm result: %+v", got)
		}
	})

	t.Run("wasip1 agrees with C on exit status and import(host) stdout", func(t *testing.T) {
		if _, err := exec.LookPath("zig"); err != nil {
			t.Skip("zig not on PATH")
		}
		if findEngine() == nil {
			t.Skip("no node or deno engine on PATH")
		}
		var stdout, stderr bytes.Buffer
		code := runLanes(config{
			oak:              oakBin,
			jobs:             2,
			asJSON:           true,
			timeout:          30 * time.Second,
			only:             "c,wasip1",
			require:          "c,wasip1",
			requireExecution: true,
			files:            []string{scalarFile, helloFile},
		}, &stdout, &stderr)
		if code != 0 {
			t.Fatalf("runLanes c,wasip1 exited %d\nstdout:\n%s\nstderr:\n%s", code, stdout.String(), stderr.String())
		}
		var got []result
		if err := json.Unmarshal(stdout.Bytes(), &got); err != nil {
			t.Fatalf("failed to parse JSON: %v\n%s", err, stdout.String())
		}
		helloHash := sha256Hex("hello from lanes\n")
		if got[1].Cells["wasip1"] != "0" || got[1].StdoutSHA256["wasip1"] != helloHash {
			t.Fatalf("wasip1 hello mismatch: %+v (want sha256=%s)", got[1], helloHash)
		}
	})
}

func TestPrintTableIncludesDisagreementDiagnostics(t *testing.T) {
	runStub := func(*env, string) outcome { return outcome{} }
	ls := []lane{{name: "c", run: runStub}, {name: "c-opt2", run: runStub}}
	r := classifyResult(ls, "hello.oak", map[string]outcome{
		"c":      makeExecutedOutcome("0", []byte("hello\n"), false, true),
		"c-opt2": makeExecutedOutcome("0", []byte("world\n"), false, true),
	}, false)
	var buf bytes.Buffer
	printTable(&buf, ls, []result{r})
	out := buf.String()
	if !strings.Contains(out, "DISAGREE:c-opt2") {
		t.Fatalf("table missing DISAGREE marker:\n%s", out)
	}
	if !strings.Contains(out, "[stdout]") || !strings.Contains(out, "c-opt2 stdout differs from c") {
		t.Fatalf("table missing stdout diagnostic:\n%s", out)
	}
}
