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
