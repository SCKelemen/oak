package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"
)

// cmpCodegenProgram exposes one exported function per shape that
// docs/spec/84-cmp.md section 7 states is branch-free through the C backend.
const cmpCodegenProgram = `package main

import("cmp")

pub probe_compare_u32: (a: u32, b: u32): Ordering = cmp.compare(a, b)
pub probe_compare_i64: (a: i64, b: i64): Ordering = cmp.compare(a, b)
pub probe_sign_i64: (a: i64, b: i64): i32 = cmp.sign(cmp.compare(a, b))
pub probe_less_u32: (a: u32, b: u32): Bool = cmp.is_less(cmp.compare(a, b))
pub probe_less_or_equal_i64: (a: i64, b: i64): Bool = cmp.is_less_or_equal(cmp.compare(a, b))
pub probe_min_u32: (a: u32, b: u32): u32 = cmp.min(a, b)
pub probe_max_i64: (a: i64, b: i64): i64 = cmp.max(a, b)
pub probe_clamp_i32: (x: i32, low: i32, high: i32): i32 = cmp.clamp(x, low, high)
pub probe_reverse_u32: (a: u32, b: u32): Ordering = cmp.reverse(cmp.compare(a, b))
pub probe_then_u32: (a: u32, b: u32, c: u32, d: u32): Ordering = cmp.then(cmp.compare(a, b), cmp.compare(c, d))
pub probe_total_f64: (a: f64, b: f64): Ordering = cmp.total_f64(a, b)
pub probe_total_less_f32: (a: f32, b: f32): Bool = cmp.is_less(cmp.total_f32(a, b))
pub probe_match_u32: (a: u32, b: u32): u32 = cmp.compare(a, b) ?
  | .Less => u32(10)
  | .Equal => u32(20)
  | .Greater => u32(30)

main: (): i32 {
  sum: u32 = probe_match_u32(u32(1), u32(2)) + probe_min_u32(u32(3), u32(4))
  assert(cmp.is_less(probe_compare_u32(u32(1), u32(2))) && cmp.is_greater(probe_compare_i64(i64(2), i64(-1))))
  assert(probe_sign_i64(i64(5), i64(2)) == 1 && probe_less_u32(u32(1), u32(2)) && probe_less_or_equal_i64(i64(2), i64(2)))
  assert(probe_max_i64(i64(-1), i64(-2)) == i64(-1) && probe_clamp_i32(5, 0, 3) == 3)
  assert(cmp.is_greater(probe_reverse_u32(u32(1), u32(2))) && cmp.is_less(probe_then_u32(u32(1), u32(1), u32(2), u32(3))))
  assert(cmp.is_equal(probe_total_f64(1.5, 1.5)) && probe_total_less_f32(1.0, 2.0))
  sum == u32(13) ? 42 | 1
}
`

// requireClang skips unless the C compiler is clang, the compiler the
// instruction-shape assertions are stated for (docs/spec/84-cmp.md section 7).
func requireClang(t *testing.T) string {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	if version, err := exec.Command(cc, "--version").CombinedOutput(); err != nil || !strings.Contains(string(version), "clang") {
		t.Skip("the instruction-shape assertion is stated for clang")
	}
	return cc
}

// On AArch64 at -O2 every cmp operation, and a match consumed immediately
// after compare, compiles to straight-line code: a conditional select or set,
// no conditional branch, and no call. The assertion is about the shape, not
// the exact instructions. It is stated for clang, the compiler the shapes in
// docs/spec/84-cmp.md section 7 were measured with.
func TestE2EStdlibCmpIsBranchFreeOnArm64(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("the instruction-shape assertion is stated for AArch64")
	}
	cc := requireClang(t)
	comp := New().WithPackageDir(cmpModule(t, cmpCodegenProgram))
	code, abnormal := buildPackageAndRun(t, comp)
	if abnormal || code != 42 {
		t.Fatalf("probe program exited (%d, abnormal=%v)", code, abnormal)
	}
	source, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	cPath, asmPath := filepath.Join(dir, "program.c"), filepath.Join(dir, "program.s")
	if err := os.WriteFile(cPath, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c99", "-O2", keepPrivateSymbols, "-S", "-o", asmPath, cPath).CombinedOutput(); err != nil {
		t.Fatalf("cc -S failed: %v\n%s", err, out)
	}
	assembly, err := os.ReadFile(asmPath)
	if err != nil {
		t.Fatal(err)
	}
	// Conditional branches are spelled b.lo by clang and blo by gcc.
	branch := regexp.MustCompile(`^\s+(b\.?(eq|ne|cs|hs|cc|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le)|cbz|cbnz|tbz|tbnz|bl|blr|br|b)\s`)
	selects := regexp.MustCompile(`^\s+(csel|csinc|csinv|csneg|cset|csetm|cinc|cinv|cneg|ccmp|fcsel)\s`)
	for _, probe := range []string{
		"probe_compare_u32", "probe_compare_i64", "probe_sign_i64", "probe_less_u32", "probe_less_or_equal_i64",
		"probe_min_u32", "probe_max_i64", "probe_clamp_i32", "probe_reverse_u32", "probe_then_u32",
		"probe_total_f64", "probe_total_less_f32", "probe_match_u32",
	} {
		body, found := cmpFunctionAssembly(string(assembly), "oak_"+probe)
		if !found {
			t.Errorf("%s: no function in the assembly", probe)
			continue
		}
		selected := false
		for _, line := range body {
			if branch.MatchString(line) {
				t.Errorf("%s: branch or call in straight-line code: %s\n%s", probe, strings.TrimSpace(line), strings.Join(body, "\n"))
				break
			}
			selected = selected || selects.MatchString(line)
		}
		if !selected {
			t.Errorf("%s: no conditional select or set:\n%s", probe, strings.Join(body, "\n"))
		}
	}
}

// cmpFunctionAssembly returns the instruction lines of one function: from its
// label (with or without the Mach-O underscore) to the end of its procedure.
func cmpFunctionAssembly(assembly, name string) ([]string, bool) {
	lines := strings.Split(assembly, "\n")
	for i, line := range lines {
		// clang annotates a label with a trailing comment: `_name:  ; @name`.
		label, _, _ := strings.Cut(line, ";")
		label, _, _ = strings.Cut(label, "//")
		label = strings.TrimSpace(label)
		if label != name+":" && label != "_"+name+":" {
			continue
		}
		var body []string
		for _, next := range lines[i+1:] {
			trimmed := strings.TrimSpace(next)
			if strings.HasPrefix(trimmed, ".cfi_endproc") || strings.HasPrefix(trimmed, ".size") {
				break
			}
			instruction, _, _ := strings.Cut(trimmed, ";")
			instruction = strings.TrimSpace(instruction)
			if instruction == "" || strings.HasPrefix(instruction, ".") || strings.HasPrefix(instruction, "//") || strings.HasSuffix(instruction, ":") {
				continue
			}
			body = append(body, next)
		}
		return body, true
	}
	return nil, false
}
