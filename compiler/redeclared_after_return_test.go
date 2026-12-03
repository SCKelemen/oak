package compiler

import (
	"errors"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// redeclaredShape is a body that declares a name a second time, written
// twice by the test: with an early return standing above the second
// declaration, and with a plain local in the return's place. GUARD is the
// first statement of the body, and INNER a statement inside it.
type redeclaredShape struct {
	name, body string
	// refused is the text the refused declaration begins with, where the
	// second declaration repeats a name in scope, which is OAK-T1003: the
	// diagnostic stands at its first character. Otherwise the program
	// gives want.
	refused string
	want    int64
	// unsettled: the specification does not say whether the second
	// declaration may hide the first. A function declared in a body hides
	// a name in scope today, and so do a parameter of a function literal
	// and a binder of a quantifier, and "which of the two holds" is not
	// settled (docs/spec/10-syntax.md section 3). Such a shape holds only
	// that the return changes nothing: the two programs are refused
	// alike, or run to want.
	unsettled bool
}

var redeclaredShapes = []redeclaredShape{
	{name: "a local of a block repeats a local of the block around it", refused: "x: u32 = 2", body: `GUARD
  x: u32 = 1
  r: u32 = 0
  {
    x: u32 = 2
    r = x
  }
  r`},
	{name: "a local repeats the binder of the arm it stands in", refused: "v: u32 = u32(2)", body: `GUARD
  o ? | .Some(v) => {
        v: u32 = u32(2)
        v
      }
      | .None => u32(0)`},
	{name: "an inferred local repeats the binder of the arm it stands in", refused: "v := u32(2)", body: `GUARD
  o ? | .Some(v) => {
        v := u32(2)
        v
      }
      | .None => u32(0)`},
	{name: "a local repeats a binder after a return in the arm", refused: "v: u32 = u32(2)", body: `  r0: u32 = 0
  o ? | .Some(v) => {
        INNER
        v: u32 = u32(2)
        v
      }
      | .None => u32(0)`},
	{name: "a local of a block repeats a local after a return in the block", refused: "x: u32 = 2", body: `  x: u32 = 1
  r: u32 = 0
  {
    INNER
    x: u32 = 2
    r = x
  }
  r`},
	{name: "a local of a loop repeats a local of the function", refused: "x: u32 = 2", body: `GUARD
  x: u32 = 1
  r: u32 = 0
  i: u32 = 0
  while i < u32(1) {
    x: u32 = 2
    r = x
    i = i + u32(1)
  }
  r`},
	{name: "a local of a literal repeats a local of the function", refused: "x: u32 = 2", body: `GUARD
  x: u32 = 1
  g := fn(n: u32): u32 {
    x: u32 = 2
    n + x
  }
  g(u32(1))`},
	{name: "a local of a declared function repeats a local of the function around it", refused: "x: u32 = 2", body: `GUARD
  x: u32 = 1
  g: (n: u32): u32 {
    x: u32 = 2
    n + x
  }
  g(x)`},
	{name: "a parameter of a declared function repeats a local of the function around it", refused: "x: u32): u32 = x + u32(1)", body: `GUARD
  x: u32 = 1
  g: (x: u32): u32 = x + u32(1)
  g(x)`},
	{name: "a local repeats a parameter", refused: "c: u32 = 2", body: `GUARD
  c: u32 = 2
  c`},
	{name: "a local repeats a binding of the package", refused: "k: u32 = 5", body: `GUARD
  a: u32 = k
  k: u32 = 5
  a + k`},
	{name: "a local repeats a function of the package", refused: "helper: u32 = 6", body: `GUARD
  a: u32 = helper()
  helper: u32 = 6
  a + helper`},
	{name: "a local of a block repeats a function declared in the body", refused: "g: u32 = 2", body: `GUARD
  g: (n: u32): u32 = n + u32(1)
  r: u32 = 0
  {
    g: u32 = 2
    r = g
  }
  r`},
	// What the language lets a body declare a second time: the scopes are
	// apart, or the second declaration is a binder that may hide.
	{name: "a local after a block that declared the name", want: 3, body: `GUARD
  r: u32 = 0
  {
    x: u32 = 2
    r = x
  }
  x: u32 = 1
  r + x`},
	{name: "a local after an arm that bound the name", want: 8, body: `GUARD
  r: u32 = o ? .Some(v) => v | .None => u32(0)
  v: u32 = 1
  r + v`},
	{name: "the binder of an arm under a local of its name", want: 7, body: `GUARD
  v: u32 = 1
  r: u32 = o ? .Some(v) => v | .None => u32(0)
  r`},
	{name: "a local after an arm that returned and one that bound the name", want: 12, body: `  o ? .None => { return u32(0) } | .Some(v) => { }
  v: u32 = 5
  GUARDED
  v + u32(7)`},
	{name: "a local under the name of an intrinsic it called above", want: 7, body: `GUARD
  a: f64 = min(4.5, 2.0)
  min: f64 = 5.0
  a + min == 7.0 ? u32(7) | u32(1)`},
	// What hides a name in scope today, where the rule is not settled.
	{name: "a function declared in the body under a local of its name", unsettled: true, want: 2, body: `GUARD
  x: u32 = 1
  x: (n: u32): u32 = n + u32(1)
  x(u32(1))`},
	{name: "a function declared in the body under a parameter of its name", unsettled: true, want: 2, body: `GUARD
  c: (n: u32): u32 = n + u32(1)
  c(u32(1))`},
	{name: "a function declared in a block under a function of the body", unsettled: true, want: 3, body: `GUARD
  g: (n: u32): u32 = n + u32(1)
  r: u32 = 0
  {
    g: (n: u32): u32 = n + u32(2)
    r = g(u32(1))
  }
  r`},
	{name: "a function declared in an arm under the binder of the arm", unsettled: true, want: 9, body: `GUARD
  o ? | .Some(v) => {
        v: (n: u32): u32 = n + u32(2)
        v(u32(7))
      }
      | .None => u32(0)`},
	{name: "a parameter of a literal under a local of its name", unsettled: true, want: 2, body: `GUARD
  x: u32 = 1
  g := fn(x: u32): u32 { x + u32(1) }
  g(x)`},
	{name: "a parameter of a literal under a parameter of its name", unsettled: true, want: 2, body: `GUARD
  g := fn(c: u32): u32 { c + u32(1) }
  g(u32(1))`},
	{name: "the binder of a quantifier under a local of its name", unsettled: true, want: 2, body: `GUARD
  x: u32 = 1
  ok: Bool = forall (x: u8) { x == x }
  ok ? x + u32(1) | u32(0)`},
}

// source writes the program of a shape: with the returns, or with a plain
// local in the place of each.
func (shape redeclaredShape) source(returns bool) string {
	guard, inner, guarded := "  g0: u32 = 0", "g1: u32 = 0", "g2: u32 = 0"
	if returns {
		guard, inner, guarded = "  c ? { return u32(9) }", "c ? { return u32(9) }", "c ? { return u32(9) }"
	}
	body := strings.NewReplacer("GUARDED", guarded, "GUARD", guard, "INNER", inner).Replace(shape.body)
	return "Opt: type = None | Some: u32\nk: u32 = 7\nhelper: (): u32 = 1\n\nf: (c: Bool, o: Opt): u32 {\n" + body + "\n}\n\nmain: (): i32 = i32_bits_u32(f(false, .Some(u32(7))))\n"
}

// Oak has no shadowing: a local, and a parameter of a function declared in
// a body, may not repeat a name in scope (OAK-T1003,
// docs/spec/83-modules.md section 3.4). The lowering of early returns
// spells apart the bindings of a name that has more than one, so that the
// text it moves into an arm keeps what it reads
// (docs/spec/10-syntax.md section 2e), and it took a declaration that
// repeats a name for one more binding: with an early return anywhere above
// it, a local could repeat a binder of its arm, a local of a block around
// it, a parameter, or a declaration of the package. `oak vet` accepted the
// program, every lane built it, and the same program without the return
// was refused.
//
// Each shape is checked with the return and without it. The two are
// refused with the same diagnostics, at the same place and in the same
// words, or accepted and run to the same value. The lowering still gives
// a binding of its own to what hides a name today (a function declared in
// a body, a parameter of a function literal, a binder of a quantifier):
// for those the return changes nothing either, and the shapes hold that
// without saying which way the rule is to be settled.
func TestADeclarationMayNotRepeatANameAfterAnEarlyReturn(t *testing.T) {
	type refusal struct {
		code, title  string
		line, column int
	}
	check := func(t *testing.T, source string) (refused []refusal) {
		t.Helper()
		_, err := New().WithSource("redeclared.oak", source).WithCodegenChecks().Check().Get()
		if err == nil {
			return nil
		}
		var rejection *DiagnosticError
		if !errors.As(err, &rejection) {
			t.Fatalf("refused without diagnostics: %v\n%s", err, source)
		}
		if strings.Contains(err.Error(), "return__") {
			t.Errorf("the refusal holds a name of the lowering's:\n%v\n%s", err, source)
		}
		for _, d := range rejection.Diagnostics {
			refused = append(refused, refusal{d.Code, d.Title, int(d.Range.Start.Line) + 1, int(d.Range.Start.Character) + 1})
		}
		return refused
	}
	for _, shape := range redeclaredShapes {
		t.Run(shape.name, func(t *testing.T) {
			plain, returns := shape.source(false), shape.source(true)
			without, with := check(t, plain), check(t, returns)
			if shape.unsettled {
				if !reflect.DeepEqual(without, with) {
					t.Fatalf("with an early return above it the declaration is judged %v, and without one %v\n%s", with, without, returns)
				}
				if len(without) != 0 {
					// Refused alike: the rule was settled against hiding.
					return
				}
			}
			if shape.refused != "" {
				// The two programs differ in one statement, on one line,
				// so the declaration stands at one place in both.
				before, _, found := strings.Cut(plain, shape.refused)
				if !found {
					t.Fatalf("the program does not hold %q\n%s", shape.refused, plain)
				}
				line, column := strings.Count(before, "\n")+1, len(before)-strings.LastIndex(before, "\n")
				if len(without) == 0 || without[0].code != typechecker.CodeRedeclared || without[0].line != line || without[0].column != column {
					t.Fatalf("without a return: want %s at %d:%d, got %v\n%s", typechecker.CodeRedeclared, line, column, without, plain)
				}
				if len(with) == 0 || with[0] != without[0] {
					t.Errorf("with an early return above it the declaration is judged %v, and without one %v\n%s", with, without[0], returns)
				}
				// What follows the refusal is no second cause for the
				// declaration that was refused: a use of it is not one
				// more error.
				for _, more := range with[min(1, len(with)):] {
					if more.code == typechecker.CodeUndefinedName && !reflect.DeepEqual(with[1:], without[1:]) {
						t.Errorf("with an early return the refusal is followed by %v, and without one by %v\n%s", with[1:], without[1:], returns)
						break
					}
				}
				return
			}
			if len(without) != 0 || len(with) != 0 {
				t.Fatalf("the program is refused: without a return %v, with one %v\n%s", without, with, returns)
			}
			for what, source := range map[string]string{"without a return": plain, "with a return": returns} {
				name := fmt.Sprintf("redeclared_%d_%t", shape.want, what == "with a return")
				comp := func() Compilation { return New().WithSource(name+".oak", source) }
				if got := interpretCheckedCompilation(t, comp()); got != shape.want {
					t.Errorf("%s: the interpreter gives %d, want %d\n%s", what, got, shape.want, source)
				}
				if _, code, abnormal := buildAndRunFrom(t, name, comp()); abnormal || int64(code) != shape.want {
					t.Errorf("%s: the built program exits (%d, abnormal=%v), want %d\n%s", what, code, abnormal, shape.want, source)
				}
			}
		})
	}
}
