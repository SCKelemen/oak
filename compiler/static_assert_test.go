package compiler

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// static_assert is decided by Oak (docs/spec/40-records.md section 6b;
// review: types-as-proofs F3, redteam-arith-types finding 9). These tests
// hold the stage to its contract: one coded diagnostic at a false claim on
// every lane, Oak's arithmetic and layout model, nothing left of a claim
// that holds, and a C compiler that agrees with the layout model or stops.

// staticAssertRejection requires err to be the stage's rejection and
// returns its diagnostics.
func staticAssertRejection(t *testing.T, err error) []*diagnostic.Diagnostic {
	t.Helper()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("want a static_assert rejection, got %T: %v", err, err)
	}
	if rejected.Phase != "static_assert" {
		t.Fatalf("rejected in phase %q, want static_assert: %v", rejected.Phase, err)
	}
	for _, d := range rejected.Diagnostics {
		if d.Code != CodeStaticAssert || d.Severity != diagnostic.SeverityError {
			t.Fatalf("diagnostic is %s[%s], want error[%s]: %s", d.Severity, d.Code, CodeStaticAssert, d.PlainText())
		}
		if err := d.Validate(); err != nil {
			t.Fatalf("malformed diagnostic (%v): %s", err, d.PlainText())
		}
	}
	return rejected.Diagnostics
}

// A false claim is one OAK-R0302 at the claim, and the claim is evaluated
// with Oak's arithmetic: each operator wraps at its checked width
// (docs/spec/20-types.md section 11.1), so the C compiler's promoted `int`
// no longer decides. Before the stage every one of these passed `oak vet`,
// and the second and third built on the C lane.
func TestStaticAssertFalseClaimIsOneDiagnosticAtTheClaim(t *testing.T) {
	const record = "R: type = struct { a: u8, b: u32 }\n"
	cases := []struct {
		name         string
		src          string
		line, column int // 1-based, of the claim's own token
		title        string
		note         string
	}{
		{
			name: "false at top level",
			src:  "static_assert(u32(1) == u32(2))\nmain: (): i32 = 0\n",
			line: 1, column: 22,
			title: "static_assert failed: u32(1) == u32(2) is false: the left side is 1 and the right side is 2",
		},
		{
			name: "a u8 sum wraps before the comparison",
			src:  "static_assert(u8(200) + u8(100) > u8(250))\nmain: (): i32 = 7\n",
			line: 1, column: 33,
			title: "static_assert failed: (u8(200) + u8(100)) > u8(250) is false: the left side is 44 and the right side is 250",
		},
		{
			name: "a u8 sum wraps before it widens",
			src:  "static_assert(u16(u8(255) + u8(1)) == u16(256))\nmain: (): i32 = 7\n",
			line: 1, column: 36,
			title: "static_assert failed: u16(u8(255) + u8(1)) == u16(256) is false: the left side is 0 and the right side is 256",
		},
		{
			name: "a layout claim reads Oak's layout model",
			src:  record + "static_assert(size_of[R]() == u32(999))\nmain: (): i32 = 0\n",
			line: 2, column: 28,
			title: "static_assert failed: size_of[R]() == u32(999) is false: the left side is 8 and the right side is 999",
			note:  "Oak's layout model (docs/spec/40-records.md section 6b): size_of[R]() is 8",
		},
		{
			name: "inside a function",
			src:  "main: (): i32 {\n  static_assert(u8(3) > u8(200))\n  7\n}\n",
			line: 2, column: 23,
			title: "static_assert failed: u8(3) > u8(200) is false: the left side is 3 and the right side is 200",
		},
		{
			name: "the conjunct that fails is named",
			src:  record + "static_assert(size_of[R]() == u32(8) && offset_of[R](b) == u32(1))\nmain: (): i32 = 0\n",
			line: 2, column: 38,
			title: "static_assert failed: (size_of[R]() == u32(8)) && (offset_of[R](b) == u32(1)) is false: offset_of[R](b) == u32(1) is false: the left side is 4 and the right side is 1",
			note:  "size_of[R]() is 8, offset_of[R](b) is 4",
		},
		{
			name: "a u64 above 2^63 reads as unsigned",
			src:  "static_assert(u64(18446744073709551615) < u64(1))\nmain: (): i32 = 0\n",
			line: 1, column: 41,
			title: "static_assert failed: u64(18446744073709551615) < u64(1) is false: the left side is 18446744073709551615 and the right side is 1",
		},
		{
			name: "a negated claim",
			src:  "static_assert(!(u32(1) == u32(1)))\nmain: (): i32 = 0\n",
			line: 1, column: 15,
			title: "static_assert failed: !(u32(1) == u32(1)) is false",
		},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("claim.oak", c.src).Check().Get()
			diagnostics := staticAssertRejection(t, err)
			if len(diagnostics) != 1 {
				t.Fatalf("want one diagnostic, got %d: %v", len(diagnostics), err)
			}
			d := diagnostics[0]
			if d.Title != c.title {
				t.Fatalf("title:\n got %s\nwant %s", d.Title, c.title)
			}
			if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != c.line || column != c.column {
				t.Fatalf("reported at %d:%d, want %d:%d (the claim)", line, column, c.line, c.column)
			}
			if c.note == "" && len(d.Advice) != 0 {
				t.Fatalf("unexpected advice: %s", d.PlainText())
			}
			if c.note != "" && (len(d.Advice) != 1 || !strings.Contains(d.Advice[0].Message, c.note)) {
				t.Fatalf("want the note %q: %s", c.note, d.PlainText())
			}
		})
	}
}

// A claim in a private helper is stated once per copy when the helper is
// inlined into its callers (compiler/inline.go); it is still one diagnostic.
func TestStaticAssertInInlinedHelperIsReportedOnce(t *testing.T) {
	src := `
check: (): () {
  static_assert(u32(1) == u32(2))
}
main: (): i32 {
  check()
  check()
  0
}
`
	_, err := New().WithSource("inlined.oak", src).EmitC().Get()
	if diagnostics := staticAssertRejection(t, err); len(diagnostics) != 1 {
		t.Fatalf("want one diagnostic, got %d: %v", len(diagnostics), err)
	}
}

// The three claims of the review's probe (redteam-arith-types/h9/sa_wrap.oak)
// hold in Oak: narrow operands wrap before the comparison. As C constant
// expressions all three are false, and the C build failed.
func TestStaticAssertHoldsInOakArithmetic(t *testing.T) {
	src := `
static_assert(u8(255) + u8(1) == u8(0))
static_assert(u8(0) - u8(1) > u8(200))
static_assert((u16(65535) * u16(65535)) == u16(1))
main: (): i32 = 7
`
	if _, err := New().WithSource("wrap.oak", src).Check().Get(); err != nil {
		t.Fatalf("claims that hold in Oak were rejected: %v", err)
	}
	if code, abnormal := buildAndRun(t, "wrap", src); abnormal || code != 7 {
		t.Fatalf("exit = (%d, abnormal=%v), want 7", code, abnormal)
	}
}

// A claim Oak cannot evaluate is an error that says why, not a claim for
// the C compiler: an operation in it traps, or it reads the layout of a
// type the layout model cannot place.
func TestStaticAssertThatCannotBeDecided(t *testing.T) {
	cases := map[string]struct{ src, want string }{
		"a division by zero": {
			"static_assert(u32(1) / u32(0) == u32(0))\nmain: (): i32 = 0\n",
			"static_assert cannot be decided at compile time: evaluating (u32(1) / u32(0)) == u32(0) stops with: division by zero",
		},
		"a record the model cannot place": {
			"S: type = struct { name: string, n: u8 }\nstatic_assert(size_of[S]() == u32(24))\nmain: (): i32 = 0\n",
			"static_assert cannot be decided at compile time: size_of[S]() has no value in Oak's layout model: record S has no layout: field name: the type string has no established placement",
		},
		"the payload of a union without one": {
			"Mode: type = On | Off\nstatic_assert(offset_of[Mode](payload) == u32(4))\nmain: (): i32 = 0\n",
			"static_assert cannot be decided at compile time: offset_of[Mode](payload) has no value in Oak's layout model: tagged union Mode has no payload",
		},
	}
	for name, c := range cases {
		t.Run(name, func(t *testing.T) {
			_, err := New().WithSource("undecided.oak", c.src).EmitC().Get()
			diagnostics := staticAssertRejection(t, err)
			if len(diagnostics) != 1 || !strings.Contains(diagnostics[0].Title, c.want) {
				t.Fatalf("want one diagnostic containing %q, got: %v", c.want, err)
			}
		})
	}
}

// What is not a compile-time constant never reaches the stage: the checker
// refuses a claim that calls a function, reads a global (mutable, constant
// or measured), or names a local, and says to use assert.
func TestStaticAssertRefusesARuntimeCondition(t *testing.T) {
	cases := map[string]string{
		"a function with effects": "counter: u32 = 0\nbump: (): u32 {\n  counter = counter + u32(1)\n  counter\n}\nstatic_assert(bump() == u32(1))\nmain: (): i32 = 0\n",
		"a mutable global":        "counter: u32 = 0\nstatic_assert(counter == u32(0))\nmain: (): i32 {\n  counter = u32(1)\n  0\n}\n",
		"a measured constant":     "GROUPS: u32 (measured: 16, 1024) = 128\nstatic_assert(GROUPS == u32(128))\nmain: (): i32 = 0\n",
		"a local":                 "main: (): i32 {\n  x: u32 = 5\n  static_assert(x == u32(5))\n  0\n}\n",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			_, err := New().WithSource("runtime.oak", src).Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || rejected.Phase != "typecheck" ||
				!strings.Contains(err.Error(), "static_assert condition must be a compile-time constant") {
				t.Fatalf("want the checker's refusal, got: %v", err)
			}
		})
	}
}

// Every lane reports the same diagnostic, because the claim is decided
// before any backend runs. Before the stage only the C lanes failed, in the
// C compiler; `oak vet`, the Oak linker and the verified profile accepted
// the program, and the WebAssembly profile refused it for another reason.
func TestStaticAssertFalseClaimOnEveryLane(t *testing.T) {
	const src = "R: type = struct { a: u8, b: u32 }\nstatic_assert(size_of[R]() == u32(999))\nmain: (): i32 = 7\n"
	const title = "static_assert failed: size_of[R]() == u32(999) is false: the left side is 8 and the right side is 999"
	linux := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	comp := New().WithSource("lanes.oak", src)
	lanes := []struct {
		name string
		run  func() error
	}{
		{"check: oak vet, oak prove, the REPL", func() error { _, err := comp.Check().Get(); return err }},
		{"C: oak build, oak run, oak test", func() error { _, err := comp.EmitC().Get(); return err }},
		{"C with native bodies: --native", func() error {
			_, err := comp.WithTarget(linux).WithNativeBodies().EmitNative(asm.ELF).Get()
			return err
		}},
		{"the Oak linker: --link oak", func() error { _, err := comp.WithTarget(linux).EmitExecutable().Get(); return err }},
		{"the verified profile: --verified", func() error {
			_, err := comp.WithTarget(linux).WithVerifiedProfile().EmitExecutable().Get()
			return err
		}},
		{"a native object", func() error { _, err := comp.WithTarget(linux).EmitNativeObject(asm.ELF).Get(); return err }},
		{"WebAssembly", func() error { _, err := comp.EmitWasm().Get(); return err }},
		{"the Lean extraction", func() error { _, err := comp.EmitLean("Oak.Lanes").Get(); return err }},
	}
	for _, lane := range lanes {
		t.Run(lane.name, func(t *testing.T) {
			diagnostics := staticAssertRejection(t, lane.run())
			if len(diagnostics) != 1 || diagnostics[0].Title != title {
				t.Fatalf("want the one diagnostic %q, got %d: %v", title, len(diagnostics), diagnostics)
			}
		})
	}
}

// mentionsStaticAssert reports whether any identifier under v is the claim
// builtin.
func mentionsStaticAssert(v reflect.Value) bool {
	found := false
	(&syntaxVisitor{ident: func(id *ast.Identifier, _ bool) {
		found = found || id.Value == "static_assert"
	}}).walk(v, false)
	return found
}

// A claim that holds is no part of the program. So the lanes that never
// knew the form take a program that states one: the WebAssembly profile
// refused any top-level claim, and the native lane left a function that
// states one to the C backend, which the Oak linker and the verified
// profile refuse.
func TestStaticAssertThatHoldsLeavesNothingBehind(t *testing.T) {
	const src = `
Ring: type = struct { head: u32, tail: u32, buffer: [8]u8 }
static_assert(size_of[Ring]() == u32(16))
check: (): () {
  static_assert(align_of[Ring]() == u32(4))
  static_assert(u8(0) - u8(1) > u8(200))
}
main: (): i32 {
  static_assert(offset_of[Ring](buffer) == u32(8))
  static_assert(u8(255) + u8(1) == u8(0))
  check()
  7
}
`
	comp := New().WithSource("holds.oak", src)
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if mentionsStaticAssert(reflect.ValueOf(model.Tree.Root)) {
		t.Fatal("a claim that holds is still in the checked program")
	}
	linux := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	if _, err := comp.EmitWasm().Get(); err != nil {
		t.Fatalf("WebAssembly: %v", err)
	}
	if _, err := comp.WithTarget(linux).EmitExecutable().Get(); err != nil {
		t.Fatalf("the Oak linker: %v", err)
	}
	if _, err := comp.WithTarget(linux).WithVerifiedProfile().EmitExecutable().Get(); err != nil {
		t.Fatalf("the verified profile: %v", err)
	}
	if code, abnormal := buildAndRun(t, "holds", src); abnormal || code != 7 {
		t.Fatalf("C lane: exit = (%d, abnormal=%v), want 7", code, abnormal)
	}
}

// remainingClaims lists the static_assert calls still in a checked program.
func remainingClaims(root *ast.Program) []*ast.InvocationExpression {
	var claims []*ast.InvocationExpression
	(&syntaxVisitor{expr: func(slot reflect.Value) {
		if call, isClaim := claimOf(slot.Interface().(ast.Expression)); isClaim {
			claims = append(claims, call)
		}
	}}).walk(reflect.ValueOf(root), false)
	return claims
}

// A claim that ends a block yields the block's value, the unit value. It is
// removed where the block plainly stays unit without it: after a loop or an
// assignment, or as a function's whole body. Anywhere else its statement
// stays (removing it could make the statement before it the block's
// result) and only its argument changes: `static_assert(true)`, a decided
// fact the C compiler has no arithmetic to redo. The claim here is false as
// a C constant expression, so a claim handed on unchanged fails the C build.
func TestStaticAssertThatEndsABlock(t *testing.T) {
	const prelude = `
counter: u32 = 0
bump: (): u32 {
  counter = counter + u32(1)
  counter
}
`
	const claim = "  static_assert(u8(255) + u8(1) == u8(0))\n"
	cases := []struct {
		name  string
		body  string
		count uint32 // what counter holds once note has run
		stays bool
	}{
		{"after a loop", "  i: u32 = 0\n  while i < u32(3) {\n    counter = counter + u32(1)\n    i = i + u32(1)\n  }\n" + claim, 3, false},
		{"after an assignment", "  counter = u32(5)\n" + claim, 5, false},
		{"as the whole body", claim, 0, false},
		{"after a call whose value it hides", "  bump()\n" + claim, 1, true},
		{"after a declaration", "  counter = u32(2)\n  x: u32 = 4\n" + claim, 2, true},
		{"alone in a branch", "  counter == u32(0) ? {\n  " + claim + "  }\n  counter = u32(6)\n", 6, true},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			src := prelude + "note: (): () {\n" + c.body + "}\nmain: (): i32 {\n  note()\n  counter == u32(" + fmt.Sprint(c.count) + ") ? 7 | 1\n}\n"
			model, err := New().WithSource("tail.oak", src).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			claims := remainingClaims(model.Tree.Root)
			switch {
			case !c.stays && len(claims) != 0:
				t.Fatalf("the claim was not removed: %s", claims[0].String())
			case c.stays && len(claims) != 1:
				t.Fatalf("%d claims remain, want the one that ends the block", len(claims))
			case c.stays:
				if decided, isLiteral := claims[0].Arguments[0].(*ast.Boolean); !isLiteral || !decided.Value {
					t.Fatalf("the claim that stays is not decided: %s", claims[0].String())
				}
			}
			if got := interpretWithLayout(t, src); got != 7 {
				t.Fatalf("interpreter: main() = %d, want 7", got)
			}
			if code, abnormal := buildAndRun(t, "tail", src); abnormal || code != 7 {
				t.Fatalf("compiled: exit = (%d, abnormal=%v), want 7", code, abnormal)
			}
		})
	}
}

// interpretWithLayout loads a checked program in the interpreter the way
// `oak prove` and the REPL do (object.Environment.SetCheckedTypes) and
// calls main.
func interpretWithLayout(t *testing.T, src string) int64 {
	t.Helper()
	model, err := New().WithSource("interpreted.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("loading the program in the interpreter: %s", failed.Message)
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	integer, isInt := result.(*object.Integer)
	if !isInt {
		t.Fatalf("main() returned %s", result.Inspect())
	}
	return integer.Value
}

// The interpreter loads a package that states a layout claim, and reads
// size_of, align_of and offset_of from the layout model, the numbers the
// compiled program computes. It refused both ("size_of is compile-time
// layout introspection; unavailable in the interpreter"), so `oak prove`
// could not load such a package at all (request R7 of
// docs/notes/library-language-requests-2026-11.md).
func TestStaticAssertInterpreterReadsTheLayoutModel(t *testing.T) {
	const src = `
Ring: type = struct { head: u32, tail: u32, buffer: [8]u8 }
static_assert(size_of[Ring]() == u32(16))
score: (): u32 {
  size_of[Ring]() + offset_of[Ring](buffer) + align_of[Ring]()
}
main: (): i32 {
  static_assert(align_of[Ring]() == u32(4))
  score() == u32(28) ? 7 | 1
}
`
	if got := interpretWithLayout(t, src); got != 7 {
		t.Fatalf("interpreter: main() = %d, want 7", got)
	}
	if code, abnormal := buildAndRun(t, "interpreted", src); abnormal || code != 7 {
		t.Fatalf("compiled: exit = (%d, abnormal=%v), want 7", code, abnormal)
	}
}

// compileC compiles emitted C to an object and returns the C compiler's
// output and whether it succeeded.
func compileC(t *testing.T, code string) (string, bool) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	path := filepath.Join(dir, "program.c")
	if err := os.WriteFile(path, []byte(code), 0o644); err != nil {
		t.Fatal(err)
	}
	output, err := exec.Command(cc, "-std=c99", "-c", path, "-o", filepath.Join(dir, "program.o")).CombinedOutput()
	return string(output), err == nil
}

// The C lane keeps a check, of the layout model rather than of the claim:
// each number the model gave is asserted against the C compiler's own. When
// the two models disagree the C build stops, and the failing typedef's name
// says so. The disagreement is made here by answering the queries with
// numbers the C compiler will not compute.
func TestStaticAssertCChecksTheLayoutModel(t *testing.T) {
	const src = `
Ring: type = struct { head: u32, tail: u32, buffer: [8]u8 }
static_assert(size_of[Ring]() == u32(16))
static_assert(offset_of[Ring](tail) == u32(4))
main: (): i32 = 7
`
	comp := New().WithSource("agreement.oak", src)
	emitted, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"typedef char oak_layout_models_disagree_size_of_Ring[ (((u32)sizeof(oak_Ring)) == 16u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_offset_of_Ring__tail[ (((u32)offsetof(oak_Ring, tail)) == 4u) ? 1 : -1 ];",
	} {
		if !strings.Contains(emitted, want) {
			t.Fatalf("emitted C lacks %q:\n%s", want, emitted)
		}
	}
	if output, ok := compileC(t, emitted); !ok {
		t.Fatalf("the C compiler rejects an agreeing program:\n%s", output)
	}

	lowered, err := comp.Lower().Get()
	if err != nil {
		t.Fatal(err)
	}
	tc := lowered.Model.TypeChecker
	tc.AnswerLayoutQueries(func(query typechecker.LayoutQuery) (uint32, bool) {
		return 24, true // not the size of Ring, and not the offset of tail
	})
	disagreeing, err := codegen.New("main", tc).Generate(lowered.Root, tc)
	if err != nil {
		t.Fatal(err)
	}
	output, ok := compileC(t, disagreeing)
	if ok {
		t.Fatalf("the C compiler accepted a layout it does not compute:\n%s", disagreeing)
	}
	for _, want := range []string{"oak_layout_models_disagree_size_of_Ring", "oak_layout_models_disagree_offset_of_Ring__tail"} {
		if !strings.Contains(output, want) {
			t.Fatalf("the C compiler's errors do not name %s:\n%s", want, output)
		}
	}
}

// A build checks with the target's data model, where `int` is 32 bits
// (docs/spec/90-backend.md section 2a). A constructor checks a negated
// literal once untyped and again at its own type; the second check left the
// first one's width on the negation, so the stage wrapped
// `i64(-5000000000)` at 32 bits and `oak build` accepted the first two
// claims and rejected the third, while `oak vet`, which checks with a
// 64-bit `int`, decided all three correctly.
func TestStaticAssertNegatedLiteralKeepsItsConstructorsWidth(t *testing.T) {
	build := func(claim string) Compilation {
		return New().WithSource("negated.oak", "static_assert("+claim+")\nmain: (): i32 = 0\n").WithTarget(target.Host())
	}
	emitters := map[string]func(Compilation) error{
		"Check": func(comp Compilation) error { _, err := comp.Check().Get(); return err },
		"EmitC": func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
	}
	for claim, left := range map[string]string{
		"i64(-5000000000) == i64(-705032704)":   "-5000000000",
		"i64(-9223372036854775807) == i64(1)":   "-9223372036854775807",
		"i64(-(-5000000000)) == i64(705032704)": "5000000000",
	} {
		for name, emit := range emitters {
			diagnostics := staticAssertRejection(t, emit(build(claim)))
			if len(diagnostics) != 1 || !strings.Contains(diagnostics[0].Title, "is false: the left side is "+left+" and") {
				t.Errorf("%s, %s: want the claim rejected with its left side %s, got %v", claim, name, left, diagnostics)
			}
		}
	}
	for _, claim := range []string{
		"i64(-9223372036854775807) < i64(0)",
		"i64(-5000000000) == i64(0) - i64(5000000000)",
		"i64(-9223372036854775807) - i64(1) == i64(0) - i64(9223372036854775807) - i64(1)",
		"i64(-2147483649) < i64(-2147483648) && i64(-4294967296) + i64(4294967296) == i64(0)",
		"-5000000000 + i64(5000000000) == i64(0)",
	} {
		for name, emit := range emitters {
			if err := emit(build(claim)); err != nil {
				t.Errorf("%s, %s: a claim that holds was rejected: %v", claim, name, err)
			}
		}
	}
}

// Untyped literals take their type from where they stand
// (docs/spec/25-type-inference.md section 3a), and an operator between them
// wraps at that type on every lane: the C backend folds it with the
// interpreter. What the backend emits as written instead, the C compiler
// computes in C's types, and three operations then have two values: a
// negation that does not fit its type, a complement at u32 beside a
// literal past C's int, and anything on literals alone at u128. Deciding a
// claim with one value would let it hold while a compiled program computes
// the other (the second claim below is false, and held), so the stage says
// the claim cannot be decided, and what to write.
func TestStaticAssertRefusesUntypedArithmeticWithTwoValues(t *testing.T) {
	build := func(claim string) Compilation {
		return New().WithSource("untyped.oak", "static_assert("+claim+")\nmain: (): i32 = 0\n").WithTarget(target.Host())
	}
	for claim, want := range map[string]string{
		// A negation past the range of the type beside it.
		"i8(5) > -(-128)":         "-(-128) negates untyped literals past the range of i8 and has two values: -128 at i8, 128 exactly",
		"i8(-(-128)) == i8(-128)": "-(-128) negates untyped literals past the range of i8 and has two values: -128 at i8, 128 exactly",
		"i8(1) > -(127 + 1)":      "-(127 + 1) negates untyped literals past the range of i8 and has two values: -128 at i8, 128 exactly",
		"u8(1) > -(1 - 127)":      "-(1 - 127) negates untyped literals past the range of u8 and has two values: 126 at u8, -130 exactly",
		"u64(1) > -(1 - 3)":       "-(1 - 3) negates untyped literals past the range of u64 and has two values: 2 at u64, -18446744073709551614 exactly",
		"u8(7) == 7 | -(1 - 2)":   "-(1 - 2) negates untyped literals past the range of u8 and has two values: 1 at u8, -255 exactly",
		// A complement at u32, where a literal past C's int makes the
		// emitted arithmetic a long: in the same expression or beside it.
		"u32(0) == ^4294967295":       "^4294967295 complements untyped literals at u32, and the literal 4294967295 makes the emitted C compute in a long",
		"(u32(5) | 4294967295) == ^0": "^0 complements untyped literals at u32, and the literal 4294967295 makes the emitted C compute in a long",
		// Literals alone at u128.
		"u128(2147483648) == 2147483647 + 1": "2147483647 + 1 computes with untyped literals alone at u128, which the interpreter does in 64 bits",
		"u128(18446744073709551365) == ^250": "^250 computes with untyped literals alone at u128, which the interpreter does in 64 bits",
	} {
		_, err := build(claim).EmitC().Get()
		diagnostics := staticAssertRejection(t, err)
		if len(diagnostics) != 1 || !strings.Contains(diagnostics[0].Title, "static_assert cannot be decided at compile time: "+want) ||
			!strings.Contains(diagnostics[0].Title, "give a literal its type (docs/spec/25-type-inference.md section 3a)") {
			t.Errorf("%s: want the refusal %q, got %v", claim, want, err)
		}
	}
	// A negated literal that nothing gives a type is an int, and one past
	// the range of int is the checker's to refuse, as a literal a context
	// types is (typechecker/int_default.go). It was this stage's, as a
	// negation with two values, while the checker held a literal without
	// context to no range.
	for claim, want := range map[string]string{
		"-4294967295 < 0":           "literal -4294967295 does not fit in type int",
		"-5000000000 == -705032704": "literal -5000000000 does not fit in type int",
		"4294967295 > 0":            "literal 4294967295 does not fit in type int",
	} {
		_, err := build(claim).EmitC().Get()
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) || rejected.Phase != "typecheck" || !strings.Contains(err.Error(), "OAK-T1501") || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want the checker's refusal %q, got %v", claim, want, err)
		}
	}
	// Everything else on untyped literals has one value, the one at its
	// context's type.
	for _, claim := range []string{
		"1 + 1 == 2",
		"u32(16) == 4 * 4",
		"u32(4 + 4 + 8) == u32(16)",
		"i64(2147483647 + 1) == i64(2147483648)",
		"u64(65536 * 65536) == u64(4294967296)",
		"u8(255 + 1) == u8(0)",
		"!(u8(5) < 255 + 1)",
		"i64(-5000000000 / 2) == i64(0) - i64(2500000000)",
		"u64(4294967295 + 1) == u64(4294967296)",
		"i64(-(5000000000 + 1)) == i64(0) - i64(5000000001)",
		"i64(-(-5000000000)) == i64(5000000000)",
		"i64(5000000000) * -1 == i64(-5000000000)",
		"i8(-128) < i8(0) && i32(5) > -2147483648",
		"u8(5) == 7 & 13",
		"u8(0) == ^255",
		"u32(4294967295) == ^0",
		"(u32(13) & ^7) == u32(8)",
		"u32(2147483646) == ^2147483648 + 4294967295",
		"u32(1) == -(^0)",
		"u64(0) == ^18446744073709551615",
		"u128(2147483648) == u128(2147483647) + 1",
		"u128(5) == 7 & 13",
		"^u128(250) > u128(18446744073709551365)",
	} {
		if _, err := build(claim).EmitC().Get(); err != nil {
			t.Errorf("%s: a claim over untyped literals with one value was rejected: %v", claim, err)
		}
	}
	// And is decided with that value: 255 + 1 beside a u8 is 0.
	_, err := build("u8(5) < 255 + 1").EmitC().Get()
	if diagnostics := staticAssertRejection(t, err); len(diagnostics) != 1 || !strings.Contains(diagnostics[0].Title, "is false: the left side is 5 and the right side is 0") {
		t.Errorf("u8(5) < 255 + 1: want it false with the right side 0, got %v", err)
	}
}

// literalAgreementCases are constant expressions built from literals at the
// edges of the integer types: negated literals in constructors, untyped
// arithmetic in constructors and beside typed operands, signs and
// complements over literals and over their operators, and comparisons.
// Each is a type and an expression of it; the checker refuses some.
func literalAgreementCases() [][2]string {
	var cases [][2]string
	add := func(typ string, exprs ...string) {
		for _, expr := range exprs {
			cases = append(cases, [2]string{typ, expr})
		}
	}
	for _, b := range []string{"1", "128", "255", "256", "32768", "65536", "2147483647", "2147483648", "2147483649", "4294967295", "4294967296", "4294967297", "5000000000", "9223372036854775807"} {
		add("i64", "i64(-"+b+")", "i64(-(-"+b+"))", "i64(-"+b+") - i64(1)", "i64(-"+b+") + 1", "-"+b+" + i64(1)", "i64(1) - "+b,
			"i64(2) * -"+b, "-"+b+" * i64(2)", "i64("+b+" + 1)", "i64("+b+" * 2)", "i64(-"+b+" - 1)", "i64(-("+b+" + 1))", "i64(-"+b+" / 3)")
		add("u64", "u64("+b+" + 1)", "u64("+b+" * 2)", "u64("+b+") + 1", "1 + u64("+b+")", "u64(1) - u64("+b+")")
		add("Bool", "i64(-"+b+") < i64(0)", "-"+b+" < i64(0)", "i64(0) > -"+b, "u64("+b+" + 1) > u64("+b+")", b+" + 1 > "+b, "-"+b+" < 0", "-"+b+" - 1 < -"+b)
	}
	add("i8", "i8(-128)", "i8(-(-128))", "i8(-128) - i8(1)", "i8(127 + 1)", "i8(-127 - 1)")
	add("i16", "i16(-32768)", "i16(-32768) - i16(1)")
	add("i32", "i32(-2147483648)", "i32(-(-2147483648))", "i32(-2147483648) - 1", "i32(-2147483647 - 1)", "i32(1 - 2147483648)", "i32(46341 * 46341)", "i32(-7) / 2", "i32(100) - 200")
	add("u8", "u8(255) + u8(1)", "u8(200) + 100", "u8(255 + 1)", "u8(100 + 100)", "u8(0) - 1", "^u8(0)", "u8(7) % 4", "u8(1) << u8(7)", "u8(240) | 15")
	add("u16", "u16(u8(255) + u8(1))", "u16(65535) * u16(65535)", "u16(256 * 256)", "u16(^u8(0))")
	add("u32", "u32(65536 * 65536)", "u32(65535 * 65537)", "u32(4294967295) + 1", "u32(2147483647 + 1)", "u32(1) << u32(31)", "u32(4 + 4 + 8)")
	add("u64", "u64(65536 * 65536)", "u64(18446744073709551615) + 1", "u64(0) - 1", "u64(^u32(0))", "u64(100 * 100)")
	add("i64", "i64(65536 * 65536)", "i64(100 * 100)", "i64(-100 * 100)", "-i64(5)", "-(i64(-9223372036854775807) - i64(1))", "i64(i32(-2147483648)) - 1")
	add("Bool", "u8(200) + u8(100) > u8(250)", "255 + 1 == 256", "65536 * 65536 == 0", "1 + 1 == 2", "u8(5) < 255 + 1", "u32(5) < 4294967295 + 1",
		"i32(5) > -2147483648", "^u8(0) == 255", "i64(-1) < 0", "u64(0) - 1 > 9223372036854775807")
	// Operands of two widths: the narrower one widens, then the operator
	// wraps at the wider width.
	add("u32", "u8(200) + u32(100)", "u32(4294967295) + u8(1)", "u16(65535) * u32(65537)")
	add("u64", "u32(1) + u64(4294967295)", "u8(255) * u64(72340172838076673)")
	add("i64", "i8(-128) - i64(1)", "i64(i8(-128)) + i32(5)", "i32(-2147483648) - i64(1)")
	add("i16", "i8(-128) - i16(1)", "i16(-32768) + i8(-1)")
	// A sign over an operator between literals, in a constructor and
	// beside a typed operand, and a sign over a sign.
	for _, b := range []string{"1", "127", "128", "255", "32767", "32768", "65535", "2147483647", "2147483648", "4294967295", "4294967296", "9223372036854775807"} {
		add("Bool", "-("+b+" + 1) < 0", "-("+b+" - 1) < 0", "i64(1) > -("+b+" + 1)", "i32(1) > -("+b+" + 1)", "i16(1) > -("+b+" + 1)", "i8(1) > -("+b+" + 1)",
			"u8(1) > -("+b+" + 1)", "u16(1) > -(1 - "+b+")", "u32(1) > -(1 - "+b+")", "u64(1) > -(1 - "+b+")", "u8(1) > -(1 - "+b+")",
			"-(-"+b+") > 0", "i64(0) < -(-"+b+")", "i8(0) < -(-"+b+")", "i16(0) < -(-"+b+")", "i32(0) < -(-"+b+")")
		add("i64", "i64(-("+b+" - 1))", "i64(-(-(-"+b+")))", "i64(-(-("+b+" + 1)))")
		add("i32", "i32(-("+b+" + 1))", "i32(-(-"+b+"))")
		add("i16", "i16(-("+b+" + 1))", "i16(-(-"+b+"))")
		add("i8", "i8(-("+b+" + 1))", "i8(-(-"+b+"))", "i8(-("+b+" - 1))")
		add("u8", "u8(-("+b+" + 1))", "u8(-(1 - "+b+"))", "u8(-"+b+")")
		add("u16", "u16(-("+b+" + 1))", "u16(-(1 - "+b+"))")
		add("u32", "u32(-("+b+" + 1))", "u32(-(1 - "+b+"))", "u32(-"+b+")")
		add("u64", "u64(-("+b+" + 1))", "u64(-(1 - "+b+"))", "u64(-"+b+")")
	}
	// A parenthesized literal under a sign, two signs, a negative factor,
	// shifts and complements of untyped literals.
	add("i64", "i64(-(5000000000))", "i64(- -5000000000)", "i64(- - -5000000000)", "i64(5000000000) * -1", "-1 * i64(5000000000)",
		"i64(-(2147483648))", "i64(- -2147483648)", "i64(2147483648) * -1", "i64(1 << 40)", "i64(1 << 31)", "i64(1 << 62)", "i64(-1 << 40)",
		"i64(-(1 << 40))", "i64(^5000000000)", "i64(^0)", "i64(1) << 40", "i64(-1) >> 1", "i64(-(1 << 31))")
	add("u64", "u64(1 << 40)", "u64(1 << 31)", "u64(1 << 32)", "u64(1 << 63)", "u64(1) << 40", "u64(^0)", "u64(^5000000000)", "u64(1 << 40) >> 8")
	add("u32", "u32(1 << 31)", "u32(^0)", "u32(^250)", "u32(1 << 16 << 15)")
	add("i32", "i32(1 << 30)", "i32(^5)", "i32(-(1 << 30))", "i32(-(1 << 30) - (1 << 30))", "i32(-(1 << 31))")
	add("u8", "u8(^0)", "u8(^250)", "u8(1 << 7)", "u8(^(254 + 1))", "u8(^(1 + 1))")
	add("u16", "u16(^0)", "u16(1 << 15)", "u16(^(65534 + 1))")
	add("i8", "i8(^127)", "i8(^0)", "i8(^(-128))", "i8(-(1 << 7))", "i8(-(1 << 6) - (1 << 6))")
	add("Bool", "1 << 30 > 0", "1 << 31 > 0", "-(1 << 31) < 0", "-(1 << 30) < 0", "^5 == -6", "^0 < 0", "u8(5) == ^250", "u8(1) < ^(1 + 1)", "u16(1) < ^(65534 + 1)",
		"u32(5) < ^250", "u64(5) < ^0", "u64(5) < ^250", "i8(5) > ^127", "i64(5) > ^5000000000", "u64(1 << 40) == u64(1099511627776)",
		"i64(5000000000) * -1 == i64(-5000000000)", "i64(- -5000000000) == i64(5000000000)", "i64(-(5000000000)) < i64(0)")
	// Bitwise operators and shifts between untyped literals, beside an
	// unsigned operand.
	add("Bool", "u8(5) == 7 & 13", "u8(255) == 240 | 15", "u32(6) == 5 ^ 3", "u8(250) == 255 ^ 5", "u8(128) == 1 << 7", "u8(254) == 255 << 1", "u8(1) < 255 << 1",
		"u8(63) == 255 >> 2", "u8(0) == 1 << 7 << 1", "u8(1) < (255 << 1) >> 1", "u16(1) < 65535 << 1", "u32(1) < 4294967295 << 1", "u64(1) < 18446744073709551615 << 1",
		"u8(5) == (255 + 1) | 5", "u8(4) == 12 & (255 + 5)", "u32(0) == 65536 * 65536 | 0", "u32(1) < 1 << 31", "u64(1) < 1 << 63", "u64(1) < 1 << 40",
		"u8(1) < 3 * (255 >> 1)", "u8(200) > 255 & (100 + 100)", "u16(1) < (65535 ^ 255) << 8", "u8(1) < 1 + (255 << 1)", "u8(1) < (255 << 1) + 1",
		"u8(7) == 7 | -(1 - 1)", "u8(7) == 7 | -(1 - 2)", "u8(1) == 7 & -(1 - 2)", "u32(7) == 7 | -(1 - 2)", "u64(7) == 7 | -(1 - 2)", "u8(250) == 255 ^ (2 + 3)")
	// At u128 the backend folds no operator between untyped literals.
	add("Bool", "u128(5) == 2 + 3", "u128(2147483648) == 2147483647 + 1", "u128(2147483648) == u128(2147483647) + 1", "u128(5) == 7 & 13", "u128(5) < 7 | (2 + 3)",
		"u128(18446744073709551615) + u128(1) > u128(18446744073709551615)", "u128(5) > -(7 & 13)", "u128(1) > -(1 - 1)", "u128(5) == 10 / 2", "u128(4) == 1 << 2",
		"u128(18446744073709551365) == ^250", "u128(5) < ^250", "u128(5) < ^0", "u128(5) < ^u128(0)", "u128(250) == ^(^250)", "^u128(250) > u128(18446744073709551365)",
		"u128(18446744073709551615) == u128(0) - 1", "u128(0) - 1 > u128(18446744073709551615)", "u128(5) < u128(0) - 1", "u128(18446744073709551615) * 4 > u128(18446744073709551615)",
		"u128(5) + 250 == u128(255)", "u128(5) - 250 > u128(5)", "u128(1) << 100 > u128(18446744073709551615)", "u128(18446744073709551615) < 18446744073709551615 + u128(1)")
	// A complement of untyped literals.
	add("Bool", "u32(0) == ^4294967295", "u32(2147483647) == ^2147483648", "u32(5) < ^4294967290", "u32(5) == 5 & ^2147483648", "u32(4294967295) == ^(4294967295 & 0)",
		"u32(0) == ^(4294967295 | 0)", "u32(4294967294) == ^(0 + 1)", "u32(0) == ^(4294967294 + 1)", "u32(2147483648) == ^2147483647", "u32(4294967288) == ^7",
		"u64(0) == ^18446744073709551615", "u64(9223372036854775807) == ^9223372036854775808", "u64(18446744069414584320) == ^4294967295", "u16(0) == ^65535", "u8(0) == ^255",
		"u8(1) == 1 & ^254", "u16(255) == ^65280", "u64(5) == 5 & ^2147483648", "u32(1) > ^4294967295", "u32(7) == 7 | ^4294967295")
	add("u32", "u32(^4294967295)", "u32(^2147483648)", "u32(^7)", "u32(5) & ^2147483648", "u32(5) | ^4294967295", "u32(1) + ^4294967295", "^u32(2147483648)")
	add("u64", "u64(^4294967295)", "u64(5) & ^2147483648", "u64(^9223372036854775808)")
	add("Bool", "(u32(5) | 4294967295) == ^0", "(u32(5) | 4294967295) == ^(4294967294 + 1)", "u32(4294967295) == ^0", "(u32(5) | 2147483647) == ^0", "u32(5) & ^7 == u32(0)",
		"^0 + 4294967295 == u32(4294967294)", "u32(4294967294) == ^0 + 4294967295", "-(^0) == u32(1)", "u32(1) == -(^0)", "u32(4294967295) == ^(1 - 1)",
		"(u64(5) | 4294967295) == ^0", "u64(5) < 18446744073709551615", "u64(5) < 9223372036854775808", "u64(18446744073709551615) == 18446744073709551615 | 0",
		"u128(5) < 18446744073709551615", "u128(18446744073709551615) == 18446744073709551615", "u128(18446744073709551615) + u128(1) > 18446744073709551615",
		"u128(18446744073709551615) == 18446744073709551615 | 0", "(u16(5) | 255) == ^65280", "(u8(5) | 250) == ^0", "u32(5) < ^(2147483647 & 7)", "u32(5) < ^2147483647",
		"u32(2147483646) == ^2147483648 + 4294967295", "(u32(5) | 4294967295) == ^0 + 1", "(u32(5) | 4294967295) == ^0 << 1", "(u32(5) | 4294967295) == -(^0)",
		"(u32(5) + 4294967295) == ^0", "u32(5) + 4294967295 == ^0 - 4294967291", "(u32(5) | 4294967295) + ^0 == u32(4294967294)", "u32(1) << ^4294967295 == u32(1)",
		"(u32(5) & ^2147483648) == u32(5)", "(u32(2147483653) & ^2147483648) == u32(5)", "(u32(5) | ^2147483648) == u32(2147483647)", "u32(5) < 1 << 31",
		"u8(1) < 1 << -(1 - 2)", "u8(252) == -(1 + 1) << 1", "u8(4) == (7 & 13) << 1 >> 1 ^ 1")
	return cases
}

// The stage and the compiled program agree on every constant expression the
// stage decides: for each case the interpreter's value under the checker's
// widths, which is what a claim is decided with, is the value the C lane
// computes at run time, under the build's data model. A case the stage
// refuses is exempt, and that is why it is refused: for some claim over it
// the compiled program computes another value. On 83b7ea80 the negated
// literals past 32 bits disagreed (the stage wrapped them), and nothing
// was refused.
func TestStaticAssertAgreesWithTheCompiledProgram(t *testing.T) {
	host := target.Host()
	bits := func(typ, name string) string {
		switch typ {
		case "i64":
			return "u64_bits_i64(" + name + ")"
		case "i32", "i16", "i8":
			return "u64_bits_i64(i64(" + name + "))"
		case "u8", "u16", "u32":
			return "u64(" + name + ")"
		}
		return name
	}
	type decided struct {
		typ, expr string
		value     uint64 // the value's 64 bits, sign-extended; 0 or 1 for a Bool
	}
	var agree []decided
	refused, notPrograms := map[string]bool{}, map[string]bool{}
	for _, c := range literalAgreementCases() {
		typ, expr := c[0], c[1]
		src := fmt.Sprintf("static_assert((%s) == (%s))\nmain: (): i32 {\n  x: %s = %s\n  0\n}\n", expr, expr, typ, expr)
		model, err := New().WithSource("literal.oak", src).WithTarget(host).Check().Get()
		var rejected *DiagnosticError
		switch {
		case err == nil:
		case errors.As(err, &rejected) && rejected.Phase == "static_assert" && strings.Contains(err.Error(), "cannot be decided at compile time"):
			refused[expr] = true
			continue
		case errors.As(err, &rejected) && rejected.Phase == "typecheck":
			notPrograms[expr] = true // the checker refuses the expression
			continue
		default:
			t.Fatalf("%s: %v", expr, err)
		}
		var initializer ast.Expression
		for _, statement := range model.Tree.Root.Statements {
			if function, isFunction := statement.(*ast.FunctionStatement); isFunction && function.Name.Value == "main" {
				initializer = function.Body.(*ast.BlockExpression).Block.Statements[0].(*ast.VariableDeclaration).Value
			}
		}
		env := object.NewEnvironment()
		env.SetCheckedTypes(model.TypeChecker)
		switch value := evaluator.Eval(initializer, env).(type) {
		case *object.Integer:
			agree = append(agree, decided{typ, expr, uint64(value.Value)})
		case *object.Boolean:
			truth := uint64(0)
			if value.Value {
				truth = 1
			}
			agree = append(agree, decided{typ, expr, truth})
		default:
			t.Fatalf("%s: the stage decided a claim over it but its value is %v", expr, value)
		}
	}

	// What must be decided, and with which value: the negated literals at
	// the 32-bit and 64-bit edges and their compositions.
	for expr, want := range map[string]uint64{
		"i64(-9223372036854775807)":          1<<63 + 1,
		"i64(-9223372036854775807) - i64(1)": 1 << 63,
		"i64(-2147483649)":                   1<<64 - 2147483649,
		"i64(-4294967296)":                   1<<64 - 4294967296,
		"i64(-4294967297)":                   1<<64 - 4294967297,
		"i64(-5000000000)":                   1<<64 - 5000000000,
		"i64(-(-5000000000))":                5000000000,
		"-5000000000 * i64(2)":               1<<64 - 10000000000,
		"i64(2) * -5000000000":               1<<64 - 10000000000,
		"i64(-5000000000 / 3)":               1<<64 - 1666666666,
		"i32(-2147483648)":                   1<<64 - 2147483648,
		"u64(0) - 1":                         1<<64 - 1,
		"u64(4294967295 + 1)":                4294967296,
		// Arithmetic between untyped literals wraps at its context's type.
		"i64(2147483647 + 1)": 2147483648,
		"u64(65536 * 65536)":  4294967296,
		"u32(65536 * 65536)":  0,
		"u8(255 + 1)":         0,
		"u8(5) < 255 + 1":     0,
		// A parenthesized literal under a sign, two signs, a negative
		// factor, a shift.
		"i64(-(5000000000))":   1<<64 - 5000000000,
		"i64(- -5000000000)":   5000000000,
		"i64(5000000000) * -1": 1<<64 - 5000000000,
		"u64(1) << 40":         1 << 40,
		// A complement of a literal, where a constructor or a helper
		// converts what C computed.
		"u32(4294967295) == ^0":                       1,
		"u32(2147483646) == ^2147483648 + 4294967295": 1,
	} {
		found := false
		for _, d := range agree {
			if d.expr == expr {
				found = true
				if d.value != want {
					t.Errorf("%s: the stage computes %d (as 64 bits), want %d", expr, d.value, want)
				}
			}
		}
		if !found {
			t.Errorf("%s: not decided (refused: %v)", expr, refused[expr])
		}
	}
	// What must be refused, since the emitted C computed another value
	// when the stage was written: a negation that does not fit its type, a
	// complement at u32 beside a literal past C's int, and literals alone
	// at u128.
	for _, expr := range []string{
		"i8(-(-128))", "i32(-(-2147483648))", "i8(1) > -(127 + 1)", "u8(1) > -(1 - 127)", "u8(7) == 7 | -(1 - 2)",
		"u32(0) == ^4294967295", "(u32(5) | 4294967295) == ^0", "u128(2147483648) == 2147483647 + 1", "u128(18446744073709551365) == ^250",
	} {
		if !refused[expr] {
			t.Errorf("%s: the stage decides it, but it has two values", expr)
		}
	}
	// A negated literal past the range of int that nothing gives a type
	// is no program: the checker refuses it (typechecker/int_default.go).
	for _, expr := range []string{"-4294967296 < 0", "-9223372036854775807 < 0"} {
		if !notPrograms[expr] {
			t.Errorf("%s: the checker admits a literal past int that no context types (refused by the stage: %v)", expr, refused[expr])
		}
	}
	// And what is no program at all: a shift of untyped literals in a
	// constructor, which the checker types as int before it is a u64.
	if !notPrograms["u64(1 << 40)"] {
		t.Errorf("u64(1 << 40): the checker admits it; the sweep must cover it (decided: %v, refused: %v)", !refused["u64(1 << 40)"], refused["u64(1 << 40)"])
	}
	if len(agree) < 600 || len(refused) < 100 {
		t.Fatalf("the sweep is too small to mean anything: %d decided, %d refused", len(agree), len(refused))
	}

	// The compiled program, in batches: its exit status is the 1-based
	// index of the first expression it computes differently, or 0.
	const batch = 120
	for start := 0; start < len(agree); start += batch {
		remaining := agree[start:min(start+batch, len(agree))]
		for len(remaining) > 0 {
			var program strings.Builder
			program.WriteString("main: (): i32 {\n  first: i32 = 0\n")
			for i, d := range remaining {
				same := fmt.Sprintf("%s == u64(%d)", bits(d.typ, fmt.Sprintf("x%d", i)), d.value)
				if d.typ == "Bool" {
					same = fmt.Sprintf("x%d == %v", i, d.value == 1)
				}
				fmt.Fprintf(&program, "  x%d: %s = %s\n  (first == 0 && !(%s)) ? { first = %d }\n", i, d.typ, d.expr, same, i+1)
			}
			program.WriteString("  first\n}\n")
			_, code, abnormal := buildAndRunFrom(t, "literal", New().WithSource("literal.oak", program.String()).WithTarget(host))
			if abnormal {
				t.Fatalf("the compiled program trapped:\n%s", program.String())
			}
			if code == 0 {
				break
			}
			disagreeing := remaining[code-1]
			t.Errorf("%s: the stage decides claims with %d (as 64 bits) and the compiled program computes another value", disagreeing.expr, disagreeing.value)
			remaining = remaining[code:]
		}
	}
	t.Logf("%d expressions decided and compiled alike, %d refused", len(agree), len(refused))
}

// The width the checker records for a negated literal is read by more than
// the stage: the native and WebAssembly lanes fold a constant global with
// the same interpreter, and the native lane lowers a local's negation at
// the recorded width. Every lane computes these constants at their
// constructor's type.
func TestNegatedLiteralConstantsKeepTheirType(t *testing.T) {
	const src = `
g: i64 = i64(-5000000000)
lowest: i64 = i64(-9223372036854775807) - i64(1)
below: i64 = i64(-4294967297)
main: (): i32 {
  a: i64 = i64(-5000000000)
  b: i64 = i64(-2147483649)
  7 + (g == i64(0) - i64(5000000000) ? 0 | 1) + (lowest < i64(0) && lowest - i64(1) > i64(0) ? 0 | 2) +
    (below == i64(0) - i64(4294967297) ? 0 | 4) + (a == g ? 0 | 8) + (b == i64(0) - i64(2147483649) ? 0 | 16)
}
`
	comp := New().WithSource("constants.oak", src).WithTarget(target.Host())
	if _, code, abnormal := buildAndRunFrom(t, "constants_c", comp); abnormal || code != 7 {
		t.Errorf("C lane: exit = (%d, abnormal=%v), want 7", code, abnormal)
	}
	if target.Host().Arch == target.ArchArm64 {
		if _, code, abnormal := buildAndRunFrom(t, "constants_native", comp.WithNativeBodies().WithNativeAsm()); abnormal || code != 7 {
			t.Errorf("native lane: exit = (%d, abnormal=%v), want 7", code, abnormal)
		}
	}
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("interpreter: %s", failed.Message)
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	if result, isInt := evaluator.Eval(call, env).(*object.Integer); !isInt || result.Value != 7 {
		t.Errorf("interpreter: main() = %v, want 7", evaluator.Eval(call, env).Inspect())
	}
}

// templateLanes runs a program whose template asks a layout question at
// more than one instantiation through the lanes that answer it, and
// requires exit status 7 from each: the C lane, the native lane (where the
// host has one), and the interpreter.
func templateLanes(t *testing.T, name, src string) {
	t.Helper()
	comp := New().WithSource(name+".oak", src).WithTarget(target.Host())
	if _, code, abnormal := buildAndRunFrom(t, name+"_c", comp); abnormal || code != 7 {
		t.Errorf("C lane: exit = (%d, abnormal=%v), want 7", code, abnormal)
	}
	if target.Host().Arch == target.ArchArm64 {
		if _, code, abnormal := buildAndRunFrom(t, name+"_native", comp.WithNativeBodies().WithNativeAsm()); abnormal || code != 7 {
			t.Errorf("native lane: exit = (%d, abnormal=%v), want 7", code, abnormal)
		}
	}
	if got := interpretWithLayout(t, src); got != 7 {
		t.Errorf("interpreter: main() = %d, want 7", got)
	}
}

// Every specialization of a template shares the template's source
// positions, and a layout query is recorded by position. The checker stamps
// a specialization's tokens with its own context, so each one has its own
// query and its own answer: on the C lane, in the agreement assertions, on
// the native lane and in the interpreter. A claim in the template is
// decided once per instantiation, and a false one names its instantiation.
func TestStaticAssertInATemplateIsDecidedPerInstantiation(t *testing.T) {
	program := func(bound string) string {
		return `
Table[T, N: u32]: type = struct { head: u32, slots: [N]T }
bytes[N: u32]: (x: u32): u32 {
  static_assert(size_of[Table[u8, N]]() <= u32(` + bound + `))
  size_of[Table[u8, N]]() + x
}
main: (): i32 {
  a: u32 = bytes[4](u32(0))
  b: u32 = bytes[8](u32(0))
  a == u32(8) && b == u32(12) ? i32(7) | i32(1)
}
`
	}
	// True at N = 4 (8 bytes), false at N = 8 (12 bytes): one diagnostic,
	// with the instantiation's own number.
	_, err := New().WithSource("template.oak", program("8")).EmitC().Get()
	diagnostics := staticAssertRejection(t, err)
	if want := "static_assert in bytes[8] failed: size_of[Table[u8, 8]]() <= u32(8) is false: the left side is 12 and the right side is 8"; len(diagnostics) != 1 || diagnostics[0].Title != want {
		t.Fatalf("want the one diagnostic %q, got %v", want, err)
	}
	// False at both: one diagnostic each, neither with the other's number.
	_, err = New().WithSource("template.oak", program("4")).EmitC().Get()
	diagnostics = staticAssertRejection(t, err)
	titles := map[string]bool{}
	for _, d := range diagnostics {
		titles[d.Title] = true
	}
	for _, want := range []string{
		"static_assert in bytes[4] failed: size_of[Table[u8, 4]]() <= u32(4) is false: the left side is 8 and the right side is 4",
		"static_assert in bytes[8] failed: size_of[Table[u8, 8]]() <= u32(4) is false: the left side is 12 and the right side is 4",
	} {
		if len(diagnostics) != 2 || !titles[want] {
			t.Fatalf("want two diagnostics, one of them %q, got %v", want, err)
		}
	}
	// True at both: every lane computes each specialization's own size.
	emitted, err := New().WithSource("template.oak", program("12")).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"typedef char oak_layout_models_disagree_size_of_Table_u8_4[ (((u32)sizeof(oak_Table_u8_4)) == 8u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_size_of_Table_u8_8[ (((u32)sizeof(oak_Table_u8_8)) == 12u) ? 1 : -1 ];",
	} {
		if !strings.Contains(emitted, want) {
			t.Fatalf("emitted C lacks %q:\n%s", want, emitted)
		}
	}
	templateLanes(t, "template", program("12"))
}

// The same for a template over a type: `size_of[T]()` at u8 and at u64, and
// at two instances of a generic record. A layout builtin and a claim
// capture nothing, so such a template is instantiated at each type
// (docs/spec/40-records.md section 6b).
func TestStaticAssertInATypeTemplateIsDecidedPerInstantiation(t *testing.T) {
	const scalars = `
f1[T]: (x: T): u32 = size_of[T]()
main: (): i32 {
  a: u32 = f1(u8(1))
  b: u32 = f1(u64(1))
  a == u32(1) && b == u32(8) ? i32(7) | i32(1)
}
`
	const records = `
Box[A]: type = struct { a: A }
f1[T]: (x: T): u32 = size_of[T]() + align_of[T]()
main: (): i32 {
  p: Box[u8]
  p.a = u8(1)
  q: Box[u64]
  q.a = u64(1)
  a: u32 = f1(p)
  b: u32 = f1(q)
  a == u32(2) && b == u32(16) ? i32(7) | i32(1)
}
`
	for name, c := range map[string]struct {
		src   string
		lines []string
	}{
		"scalars": {scalars, []string{
			"typedef char oak_layout_models_disagree_size_of_u8[ (((u32)sizeof(u8)) == 1u) ? 1 : -1 ];",
			"typedef char oak_layout_models_disagree_size_of_u64[ (((u32)sizeof(u64)) == 8u) ? 1 : -1 ];",
		}},
		"records": {records, []string{
			"typedef char oak_layout_models_disagree_size_of_Box_u8[ (((u32)sizeof(oak_Box_u8)) == 1u) ? 1 : -1 ];",
			"typedef char oak_layout_models_disagree_size_of_Box_u64[ (((u32)sizeof(oak_Box_u64)) == 8u) ? 1 : -1 ];",
			"typedef char oak_layout_models_disagree_align_of_Box_u64[ (((u32)_Alignof(oak_Box_u64)) == 8u) ? 1 : -1 ];",
		}},
	} {
		t.Run(name, func(t *testing.T) {
			emitted, err := New().WithSource("template.oak", c.src).EmitC().Get()
			if err != nil {
				t.Fatal(err)
			}
			for _, want := range c.lines {
				if !strings.Contains(emitted, want) {
					t.Fatalf("emitted C lacks %q:\n%s", want, emitted)
				}
			}
			templateLanes(t, "template_"+name, c.src)
		})
	}
	// A claim in the template, true at one instantiation and false at the
	// other: one diagnostic, which names the instantiation it is false at.
	for name, c := range map[string]struct{ src, want string }{
		"scalars": {
			"f1[T]: (x: T): u32 {\n  static_assert(size_of[T]() == u32(1))\n  size_of[T]()\n}\nmain: (): i32 {\n  a: u32 = f1(u8(1))\n  b: u32 = f1(u64(1))\n  a == u32(1) && b == u32(8) ? i32(7) | i32(1)\n}\n",
			"static_assert in f1[u64] failed: size_of[u64]() == u32(1) is false: the left side is 8 and the right side is 1",
		},
		"records": {
			"Box[A]: type = struct { a: A }\nf1[T]: (x: T): u32 {\n  static_assert(size_of[T]() == u32(1))\n  size_of[T]()\n}\nmain: (): i32 {\n  p: Box[u8]\n  p.a = u8(1)\n  q: Box[u64]\n  q.a = u64(1)\n  f1(p) + f1(q) == u32(9) ? i32(7) | i32(1)\n}\n",
			"static_assert in f1[Box[u64]] failed: size_of[Box[u64]]() == u32(1) is false: the left side is 8 and the right side is 1",
		},
	} {
		t.Run(name+" claim", func(t *testing.T) {
			for emitter, emit := range map[string]func(Compilation) error{
				"Check": func(comp Compilation) error { _, err := comp.Check().Get(); return err },
				"EmitC": func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
			} {
				err := emit(New().WithSource("claim.oak", c.src))
				diagnostics := staticAssertRejection(t, err)
				if len(diagnostics) != 1 || diagnostics[0].Title != c.want {
					t.Fatalf("%s: want the one diagnostic %q, got %v", emitter, c.want, err)
				}
			}
		})
	}
}
