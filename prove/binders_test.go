package prove

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// A protocol with data and an invariant of it: the obligations bind s, d,
// step and buf. NAME is a global's name.
const binderGate = `Gate: protocol = {
  data { seen: Bool }
  init { seen: false }
  initial Idle
  set(to: u32): Idle -> Idle then { data.seen = to == 3 && false }
}
kept: theorem (st: GateState, dd: GateData) { !dd.seen }
NAME: u32 = 1
main: (): i32 = 0
`

// A protocol without data: its step obligation binds s and step.
const binderDoor = `Door: protocol = {
  initial Shut
  open: Shut -> Open
  close: Open -> Shut
}
sane: theorem (st: DoorState) { st == .Shut || st == .Open }
NAME: u32 = 1
main: (): i32 = 0
`

// Laws bind a, b and c; minus is not associative.
const binderLaws = `join: (x: u8, y: u8): u8 laws { associative, commutative, idempotent, identity(u8(0)) } = x | y
minus: (x: u8, y: u8): u8 laws { associative } = x - y
NAME: u32 = 1
main: (): i32 = 0
`

// The invariant itself is named NAME: its obligations call it beside
// their binders.
const binderNamedInvariant = `Gate: protocol = {
  data { seen: Bool }
  init { seen: false }
  initial Idle
  set(to: u32): Idle -> Idle then { data.seen = to == 3 && false }
}
NAME: theorem (st: GateState, dd: GateData) { !dd.seen }
main: (): i32 = 0
`

// The operator is named NAME: its laws call it beside their binders.
const binderNamedOperator = `NAME: (x: u8, y: u8): u8 laws { associative, commutative } = x | y
main: (): i32 = 0
`

// The binders of the text the prover writes meet no name of the program
// (binders.go; docs/spec/125-verification.md section 2a). Each program
// declares a name the generated text binds, and its twin declares
// `zqown` in its place: the rows are the twin's, row for row, with the
// same verdict and the same detail as a reader sees it. On the tip each
// was refused (OAK-T1003, "parameter 's' already declared in outer
// scope", at a place of the generated text) while `oak vet` accepted it.
func TestGeneratedBindersMeetNoNameOfTheProgram(t *testing.T) {
	for _, c := range []struct {
		source string
		names  []string
	}{
		{binderGate, []string{"s", "d", "step", "buf"}},
		{binderDoor, []string{"s", "step"}},
		{binderLaws, []string{"a", "b", "c"}},
		{binderNamedInvariant, []string{"s", "d", "step"}},
		{binderNamedOperator, []string{"a", "b", "c"}},
	} {
		twin := binderRows(t, strings.ReplaceAll(c.source, "NAME", "zqown"))
		for _, name := range c.names {
			source := strings.ReplaceAll(c.source, "NAME", name)
			rows := binderRows(t, source)
			if len(rows) != len(twin) {
				t.Errorf("%s: %d rows, the twin %d:\n%s", name, len(rows), len(twin), source)
				continue
			}
			for i, r := range rows {
				want := twin[i]
				wantName := strings.ReplaceAll(want.Name, "zqown", name)
				shown, wantShown := ShownText(r.Detail), ShownText(want.Detail)
				if r.Name != wantName || r.Status != want.Status || shown != wantShown {
					t.Errorf("%s: %s %s (%s), the twin %s %s (%s)", name, r.Status, r.Name, shown, want.Status, want.Name, wantShown)
				}
				if strings.Contains(shown, ast.CompilerBinder(ast.BinderOfGeneratedText, "")) {
					t.Errorf("%s: %s shows an internal spelling: %s", name, r.Name, shown)
				}
			}
		}
	}
}

func binderRows(t *testing.T, source string) []Result {
	t.Helper()
	results, err := Theorems(check(t, source), 0)
	if err != nil {
		t.Fatal(err)
	}
	return results
}

// A refutation of a law names its operands as the chapter does, and its
// certificate is made from the values the refutation found: the detail
// keeps the binders' own spelling inside the prover, and the certificate
// reads each value back by it. Read by the names a reader sees, every
// parameter would take a default value instead
// (EmitCounterexampleCertificate).
func TestARefutedLawIsCertifiedAtItsCounterexample(t *testing.T) {
	model := check(t, strings.ReplaceAll(binderLaws, "NAME", "a"))
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range results {
		if r.Name != "law_minus_associative" {
			continue
		}
		shown := ParseCounterexample(ShownText(r.Detail))
		if r.Status != Refuted || len(shown) != 3 || shown["a"] == "" || shown["b"] == "" || shown["c"] == "" {
			t.Fatalf("law_minus_associative: %s (%s), want a counterexample over a, b and c", r.Status, ShownText(r.Detail))
		}
		cert, err := EmitCounterexampleCertificate(model, r, CertificateOptions{})
		if err != nil {
			t.Fatalf("certificate: %v", err)
		}
		if cert.Counterexample == nil || len(cert.Counterexample.Bindings) != 3 {
			t.Fatalf("certificate bindings: %+v", cert.Counterexample)
		}
		for _, b := range cert.Counterexample.Bindings {
			if name := shownName(b.Param); b.Value != shown[name] {
				t.Errorf("the certificate binds %s = %s, the refutation found %s", name, b.Value, shown[name])
			}
		}
		return
	}
	t.Fatal("no row for law_minus_associative")
}

// Generated text is read with every placeholder a binder of the compiler's
// spelling and every other name as it is written: a name that holds the
// placeholder after its first letter is a name, and so is the placeholder
// with no name after it.
func TestGeneratedTextSpellsOnlyItsBinders(t *testing.T) {
	source := generatedText{scanner.New(binder("a") + " a_" + binder("b") + " a " + binder("") + "\n")}
	var names []string
	for tok := source.NextToken(); tok.TokenKind != token.EOF; tok = source.NextToken() {
		if tok.TokenKind == token.IDENT {
			names = append(names, tok.Literal)
		}
	}
	want := []string{ast.CompilerBinder(ast.BinderOfGeneratedText, "a"), "a_" + binder("b"), "a", binder("")}
	if strings.Join(names, " ") != strings.Join(want, " ") {
		t.Errorf("names %v, want %v", names, want)
	}
	if text, spelled := spelledByProgram("join", "u8", "f("+binder("x")+")"); !spelled || text != "f("+binder("x")+")" {
		t.Errorf("spelledByProgram missed a placeholder at the start of a word: %q %v", text, spelled)
	}
	if text, spelled := spelledByProgram("example_dcom_sm_sinner"+binder("x"), "u8"); spelled {
		t.Errorf("spelledByProgram took a placeholder inside a word: %q", text)
	}
}
