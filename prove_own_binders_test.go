package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// ownBinderPrograms are programs beside which `oak prove` writes text that
// binds a name the program declares: an invariant's obligations bind s, d,
// step and buf, and a law's theorems a, b and c. NAME is the program's
// name for its global, or for the invariant or the operator itself.
var ownBinderPrograms = []struct {
	what, source string
	names        []string
}{
	{"a global beside a protocol's invariant", `Gate: protocol = {
  data { seen: Bool }
  init { seen: false }
  initial Idle
  set(to: u32): Idle -> Idle then { data.seen = to == 3 && false }
}
kept: theorem (st: GateState, dd: GateData) { !dd.seen }
NAME: u32 = 1
main: (): i32 = 0
`, []string{"s", "d", "step", "buf"}},
	{"an invariant under the name", `Gate: protocol = {
  data { seen: Bool }
  init { seen: false }
  initial Idle
  set(to: u32): Idle -> Idle then { data.seen = to == 3 && false }
}
NAME: theorem (st: GateState, dd: GateData) { !dd.seen }
main: (): i32 = 0
`, []string{"d"}},
	{"a global beside declared laws", `join: (x: u8, y: u8): u8 laws { associative, commutative, idempotent, identity(u8(0)) } = x | y
minus: (x: u8, y: u8): u8 laws { associative } = x - y
NAME: u32 = 1
main: (): i32 = 0
`, []string{"a", "c"}},
}

// `oak prove` writes its own text beside a program: the obligations of an
// invariant and the theorems of declared laws (docs/spec/125-verification.md
// sections 2a and 3). A name of the program that the text also binds was
// a second declaration in scope, and the command refused at a place of
// that text (OAK-T1003, "parameter 's' already declared in outer scope")
// a program `oak vet` accepts and `oak run` runs. The text's binders are
// the compiler's now: each program proves as its twin, which declares
// `zqown` in the name's place, row for row and byte for byte but for the
// name, in the default mode and under --solver go, and a row names an
// operand as the chapter does (`counterexample a=0, …`).
func TestProveWritesBindersNoProgramMeets(t *testing.T) {
	t.Setenv("OAK_SAT_SOLVER", "")
	dir := t.TempDir()
	internal := ast.CompilerBinder(ast.BinderOfGeneratedText, "")
	for _, p := range ownBinderPrograms {
		twinPath := filepath.Join(dir, "twin.oak")
		writeOwnBinderProgram(t, twinPath, strings.ReplaceAll(p.source, "NAME", "zqown"))
		for _, mode := range [][]string{nil, {"--solver", "go"}} {
			twinCode, twin := oak(t, append(append([]string{"prove"}, mode...), twinPath)...)
			if twinCode != 0 && twinCode != 1 {
				t.Fatalf("%s %v: the twin exits %d:\n%s", p.what, mode, twinCode, twin)
			}
			for _, name := range p.names {
				path := filepath.Join(dir, name+".oak")
				writeOwnBinderProgram(t, path, strings.ReplaceAll(p.source, "NAME", name))
				code, out := oak(t, append(append([]string{"prove"}, mode...), path)...)
				want := strings.ReplaceAll(twin, "zqown", name)
				if code != twinCode || out != want {
					t.Errorf("%s %s %v: exit %d, the twin %d:\n%s\nthe twin:\n%s", p.what, name, mode, code, twinCode, out, want)
				}
				if strings.Contains(out, internal) {
					t.Errorf("%s %s %v: a row shows an internal spelling:\n%s", p.what, name, mode, out)
				}
			}
		}
	}
}

// The structured report names the operands of a refuted law as the rows
// do, and --require certificate certifies the refutation at the values it
// found: inside the prover a detail keeps the binders' own spelling, by
// which the certificate reads its values back.
func TestProveReportsAndCertifiesWhatItsBindersFound(t *testing.T) {
	t.Setenv("OAK_SAT_SOLVER", "")
	path := filepath.Join(t.TempDir(), "laws.oak")
	writeOwnBinderProgram(t, path, strings.ReplaceAll(ownBinderPrograms[2].source, "NAME", "a"))
	_, report := oak(t, "prove", "--json", path)
	if !strings.Contains(report, `"counterexample": {`) || !strings.Contains(report, `"a": "`) || strings.Contains(report, ast.CompilerBinder(ast.BinderOfGeneratedText, "")) {
		t.Errorf("the report does not name the operands as the chapter does:\n%s", report)
	}
	code, out := oak(t, "prove", "--require", "certificate", path)
	if strings.Contains(out, "law_minus_associative") && strings.Contains(out, "no verified certificate") {
		t.Errorf("exit %d: the refutation is not certified at its counterexample:\n%s", code, out)
	}
}

// --witness compiles the decided laws into a driver that loops over each
// operand under its own name: a binder of the prover's, which no global of
// the program meets and the driver reads as the prover's text.
func TestProveWitnessCountsUnderTheBindersOfItsText(t *testing.T) {
	t.Setenv("OAK_SAT_SOLVER", "")
	dir := t.TempDir()
	source := ownBinderPrograms[2].source
	twinPath, path := filepath.Join(dir, "twin.oak"), filepath.Join(dir, "a.oak")
	writeOwnBinderProgram(t, twinPath, strings.ReplaceAll(source, "NAME", "zqown"))
	writeOwnBinderProgram(t, path, strings.ReplaceAll(source, "NAME", "a"))
	twinCode, twin := oak(t, "prove", "--witness", twinPath)
	code, out := oak(t, "prove", "--witness", path)
	if code != twinCode || out != strings.ReplaceAll(twin, twinPath, path) {
		t.Errorf("exit %d, the twin %d:\n%s\nthe twin:\n%s", code, twinCode, out, twin)
	}
}

func writeOwnBinderProgram(t *testing.T, path, source string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
}
