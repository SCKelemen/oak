package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A package global may be computed from which NaN an operation yielded
// without being a NaN: its bits as an integer, a Bool compared from them,
// a record or an array holding either, or anything a later initializer
// computes from such a global. The value is the interpreter's choice of
// that NaN (docs/spec/20-types.md section 11.3.3: the sign, quiet bit, and
// payload are the implementation's, and a constant the compiler folds may
// be another NaN than the running program's), so no rung of `oak prove`
// may read it as a value: the exhaustive rung counts a read of the global
// as an observation, and the bit-level and word-level rungs do not get it
// as a constant (docs/spec/125-verification.md section 3). Each claim
// below was decided or refuted before — `t1` over all 256 cases, `t2` by
// word-level normalization — on a pattern that a target whose 0/0 is the
// negative default NaN does not compute.

const nanGlobalsPrelude = `
W: type = struct { w: u64, n: u8 }

bits_of_nan: (): u64 = u64_bits_f64(f64(0.0) / f64(0.0))
read_gi: (): u64 = GI

// Derived from which NaN 0/0 is.
GI: u64 = u64_bits_f64(f64(0.0) / f64(0.0))
GB: Bool = (u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(0)
G2: u64 = GI + u64(1)
GF: u64 = bits_of_nan()
GC: u64 = read_gi()
GW: W = W { w: u64_bits_f64(f64(0.0) / f64(0.0)), n: u8(1) }
GA: [2]u64 = [2]u64{u64_bits_f64(f64(0.0) / f64(0.0)), u64(1)}
GD: Bool = GI == u64(0x7ff8000000000000)

// Not derived: a NaN nothing reads the bits of.
CN: Bool = is_nan(f64(0.0) / f64(0.0))
`

// nanGlobalsControls are not derived, and are constants the compiler
// stores: no NaN.
const nanGlobalsControls = `
CI: u64 = u64(40) + u64(2)
CF: u64 = u64_bits_f64(1.5)
C2: u64 = CI + CF
`

// nanGlobalsOpen read a derived global. Each is stated twice: over a u8
// (the exhaustive rung) and over a u64 beside `|| x == u64(5)` (the
// bit-level and word-level rungs).
var nanGlobalsOpen = []struct{ name, claim string }{
	{"t1", "(GI >> u64(63)) == u64(0)"},
	{"sign_set", "(GI >> u64(63)) == u64(1)"},
	{"bool", "GB"},
	{"bool_is_true", "GB == true"},
	{"bool_not", "!GB"},
	{"transitive", "(G2 >> u64(63)) == u64(0)"},
	{"initializer_call", "(GF >> u64(63)) == u64(0)"},
	{"initializer_call_reads_global", "(GC >> u64(63)) == u64(0)"},
	{"record_field", "(GW.w >> u64(63)) == u64(0)"},
	{"array_element", "(GA[0] >> u64(63)) == u64(0)"},
	{"compared", "GD"},
	{"through_function", "(read_gi() >> u64(63)) == u64(0)"},
}

// nanGlobalsDecided read only globals that are not derived.
var nanGlobalsDecided = []struct{ name, claim string }{
	{"control_integer", "CI == u64(42)"},
	{"control_float_bits", "CF == u64(0x3ff8000000000000)"},
	{"control_sum", "C2 == u64(0x3ff8000000000000) + u64(42)"},
	{"control_is_nan", "CN"},
}

func TestProveNaNDerivedGlobalProbes(t *testing.T) {
	if testing.Short() {
		t.Skip("proves the probes and compiles the program twice")
	}
	// src is the package `oak prove` reads; program is the controls
	// that are static constants alone, compiled (an initializer that
	// calls a function, is_nan included, is not one the compiler stores
	// statically).
	var src, program strings.Builder
	src.WriteString(nanGlobalsPrelude + nanGlobalsControls)
	program.WriteString(`putchar: (ch: c.Int): c.Int = c.extern("putchar")
mark: (ok: Bool): () {
  _ = putchar(c.Int(ok ? 49 | 48))
}
` + nanGlobalsControls)
	var open, decided, calls []string
	state := func(name, claim string) (narrow, wide string) {
		narrow, wide = name+"_narrow", name+"_wide"
		for _, to := range []*strings.Builder{&src, &program} {
			if to == &program && (!strings.HasPrefix(name, "control_") || name == "control_is_nan") {
				continue
			}
			fmt.Fprintf(to, "%s: theorem (k: u8) { %s }\n", narrow, claim)
			fmt.Fprintf(to, "%s: theorem (x: u64) { %s || x == u64(5) }\n", wide, claim)
		}
		return narrow, wide
	}
	for _, probe := range nanGlobalsOpen {
		narrow, wide := state(probe.name, probe.claim)
		open = append(open, narrow, wide)
	}
	for _, probe := range nanGlobalsDecided {
		narrow, wide := state(probe.name, probe.claim)
		decided = append(decided, narrow)
		if probe.name != "control_is_nan" {
			calls = append(calls, narrow+"(u8(0))", narrow+"(u8(255))", wide+"(u64(0))", wide+"(u64(5))")
		}
		if probe.name == "control_is_nan" {
			// A bare Bool global is not a condition the wide lowering
			// takes, before this rule or after: open, as it was.
			open = append(open, wide)
			continue
		}
		decided = append(decided, wide)
	}
	theorems := src.String()

	verdicts, out := proveVerdicts(t, "globals.oak", theorems+"\nmain: (): i32 = 0\n")
	if len(verdicts) != len(open)+len(decided) {
		t.Fatalf("oak prove reported %d of %d theorems:\n%s", len(verdicts), len(open)+len(decided), out)
	}
	for _, name := range open {
		if verdicts[name] != "open" {
			t.Errorf("%s is %q, want open: it reads a global computed from which NaN an operation yielded", name, verdicts[name])
		}
	}
	for _, name := range decided {
		if verdicts[name] != "decided" {
			t.Errorf("%s is %q, want decided: the globals it reads are not derived from a NaN", name, verdicts[name])
		}
	}
	if t.Failed() {
		t.Logf("oak prove:\n%s", out)
	}
	// Each rung by its own words: a u8 theorem over a derived global is
	// open because the exhaustive rung counted the read, and names the
	// global; a u64 one because the lowering was refused the global as a
	// constant; and the controls are decided over all 256 cases and at
	// the bit or word level. A probe open for another reason, or decided
	// by another rung, is not the probe this test means.
	_, rows := nanReachRows(out)
	reads, refused := 0, 0
	for _, name := range open {
		switch {
		case strings.HasPrefix(name, "control_"):
		case strings.HasSuffix(name, "_narrow"):
			if strings.Contains(rows[name], "the claim reads ") && strings.Contains(rows[name], ", computed at load from which NaN an operation yielded") {
				reads++
			} else {
				t.Errorf("%s left the exhaustive rung's path: it is not open for reading a derived global:\n%s", name, rows[name])
			}
		case strings.HasSuffix(name, "_wide"):
			if strings.Contains(rows[name], "(bit-level: the body contains") {
				refused++
			} else {
				t.Errorf("%s left the bit-level path: it does not carry the lowering's refusal of the derived global:\n%s", name, rows[name])
			}
		}
	}
	if reads != len(nanGlobalsOpen) || refused != len(nanGlobalsOpen) {
		t.Errorf("%d u8 probes are open for reading a derived global and %d u64 probes for the lowering's refusal, want %d of each", reads, refused, len(nanGlobalsOpen))
	}
	if !strings.Contains(rows["t1_narrow"], "the claim reads GI,") || !strings.Contains(rows["t1_wide"], "the body contains identifier GI (not a parameter)") {
		t.Errorf("the sentinels left their paths: t1_narrow must be open for reading GI and t1_wide for the lowering's refusal of GI:\n%s\n%s", rows["t1_narrow"], rows["t1_wide"])
	}
	for _, name := range decided {
		narrow := strings.HasSuffix(name, "_narrow")
		if narrow && !strings.Contains(rows[name], "all 256 cases") {
			t.Errorf("%s left the exhaustive rung's path:\n%s", name, rows[name])
		}
		if !narrow && !strings.Contains(rows[name], "word-level") && !strings.Contains(rows[name], "at the bit level") {
			t.Errorf("%s left the bit-level path: it is not decided at the bit or word level:\n%s", name, rows[name])
		}
	}

	// The controls, true compiled at both levels.
	program.WriteString("\nmain: (): i32 {\n")
	for _, call := range calls {
		fmt.Fprintf(&program, "  mark(%s)\n", call)
	}
	program.WriteString("  _ = putchar(c.Int(10))\n  0\n}\n")
	path := filepath.Join(t.TempDir(), "program.oak")
	if err := os.WriteFile(path, []byte(program.String()), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, level := range []string{"0", "1"} {
		code, printed := oak(t, "run", "--opt", level, path)
		if code != 0 {
			t.Fatalf("oak run --opt %s: exit %d\n%s", level, code, printed)
		}
		if got, want := strings.TrimSpace(printed), strings.Repeat("1", len(calls)); got != want {
			t.Errorf("the controls compiled at --opt %s print %q, want %q", level, got, want)
		}
	}
	t.Logf("%d theorems open; %d controls decided, %d calls of the statically stored ones true compiled at --opt 0 and --opt 1", len(open), len(decided), len(calls))
}
