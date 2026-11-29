package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// leanLiftedLiteralsSource holds a capturing literal and a captureless one,
// each passed to a higher-order function. The closure pass lifts the
// capturing literal and clones its callee under digit-leading names
// (`0clos_lit_0`, `0clos_0_apply`: compiler/closures.go) that no source
// name can equal; Lean cannot read a digit-leading identifier, so the
// extraction escapes them (docs/spec/95-extraction.md section 4a).
const leanLiftedLiteralsSource = `
apply: (f: (u32) -> u32, x: u32): u32 = f(x) + u32(1)
bump: (v: u32): u32 = v + u32(3)
each_index: (visit: (u32) -> (), n: u32): () {
  i: u32 = 0
  while i < n {
    visit(i)
    i = i + u32(1)
  }
}
capturing: (x: u32): u32 {
  k: u32 = x * u32(2)
  apply(fn(v: u32): u32 = v * k, u32(5))
}
captureless: (x: u32): u32 = apply(bump, x)
captureless_literal: (x: u32): u32 = apply(fn(v: u32): u32 = v + u32(3), x)
filling: (dst: [*]u8, x: u8): u32 {
  each_index(fn(i: u32): () { dst[i] = x + u8_trunc_u32(i) }, u32(3))
  u32(dst[2])
}
`

// A lifted literal and its specialized callee extract under identifiers
// Lean accepts, the same ones on every run, and the result builds and
// computes what the source says.
func TestLeanLiftedLiteralNames(t *testing.T) {
	roots := []string{"capturing", "captureless", "filling"}
	extract := func() string {
		t.Helper()
		text, err := New().WithSource("lifted.oak", leanLiftedLiteralsSource).EmitLeanRoots("Lifted", roots).Get()
		if err != nil {
			t.Fatalf("extraction failed: %v", err)
		}
		return text
	}
	text := extract()
	if again := extract(); again != text {
		t.Fatal("the lifted names differ between two extractions of one source")
	}
	// Every definition's name is an identifier Lean reads: components of
	// letters, digits, and underscores, none leading with a digit.
	valid := regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$`)
	defs := regexp.MustCompile(`(?m)^def (\S+)`).FindAllStringSubmatch(text, -1)
	if len(defs) == 0 {
		t.Fatalf("no definitions in:\n%s", text)
	}
	for _, def := range defs {
		if !valid.MatchString(def[1]) {
			t.Errorf("definition %q is not a Lean identifier", def[1])
		}
	}
	for _, want := range []string{
		"def oak_name__0clos_ulit_u0 (v : UInt32) (k : UInt32)",
		"def oak_name__0clos_u0_uapply (x : UInt32) (__oak_capture_k : UInt32)",
		"oak_apply__apply__f__bump",
	} {
		if !strings.Contains(text, want) {
			t.Errorf("extraction lacks %q in:\n%s", want, text)
		}
	}
	if strings.Contains(text, " 0clos") || strings.Contains(text, "(0clos") {
		t.Errorf("a digit-leading name survives in:\n%s", text)
	}

	// A captureless literal is a function value with no name to bind: it
	// fails closed with the located reason rather than extracting.
	_, err := New().WithSource("lifted.oak", leanLiftedLiteralsSource).EmitLeanRoots("Lifted", []string{"captureless_literal"}).Get()
	if err == nil || !strings.Contains(err.Error(), "must be a named Oak function") {
		t.Errorf("captureless literal: got %v, want the named-function refusal", err)
	}

	lake := findLake()
	if lake == "" {
		t.Skip("lake not found (PATH or ~/.elan/bin); building the extraction needs the Lean toolchain")
	}
	root, err := filepath.Abs(filepath.Join("..", "spec", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	// capturing 4: k = 8, apply = 5 * 8 + 1. captureless 4: (4 + 3) + 1.
	// filling over six bytes with x = 9 writes 9, 10, 11.
	driver := text + `
example : Lifted.capturing 4 100 = some 41 := by decide
example : Lifted.captureless 4 100 = some 8 := by decide
example : Lifted.filling #[1, 2, 3, 4, 5, 6] 9 100 = some (11, #[9, 10, 11, 4, 5, 6]) := by decide
`
	path := filepath.Join(t.TempDir(), "Lifted.lean")
	if err := os.WriteFile(path, []byte(driver), 0o644); err != nil {
		t.Fatal(err)
	}
	run := exec.Command(lake, "env", "lean", path)
	run.Dir = root
	if out, err := run.CombinedOutput(); err != nil {
		t.Fatalf("Lean rejected the extraction: %v\n%s\n--- extraction ---\n%s", err, out, text)
	}
}
