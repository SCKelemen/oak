package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/opt"
)

// A declaration of a body is in scope from its statement to the end of its
// block, and not before (docs/spec/10-syntax.md section 3). A helper may
// therefore read a name and declare it further down: the use above the
// declaration means what the name means without it, a floating-point
// intrinsic, a conversion, a compiler-known library. The source inliner
// renames the locals of a helper by their spelling when it copies the body
// into a caller, and took such a use with them: the expanded program read
// `__inl1_l_min(4.5, 2.0)`, a name nothing declares. `oak vet` accepted
// the program, and `oak build`, `oak build --native` and `oak run` refused
// it with `undefined variable: __inl1_l_min` at `inline:f:1:3:12`.
//
// Each program gives 42 where it is right. Each is read by the
// interpreter, built through C and built natively, and the report of the
// build shows that the helper was expanded: a helper that is left as a
// call shows nothing.
//
// Two of the programs read the name in a function the helper declares.
// Such a helper keeps its call (inlinableBodyWithScalarLocals), so they
// show the rule and not the renaming: the report holds no expansion of
// the helper, and the program gives 42 all the same.
func TestAnInlinedHelperKeepsTheNamesItDoesNotBind(t *testing.T) {
	for _, program := range []struct {
		name, helper, source string
		// declares says the helper declares a function, and keeps its call.
		declares bool
	}{
		{name: "an intrinsic called above a local of its name", helper: "f", source: `
f: (): u32 {
  a: f64 = min(4.5, 2.0)
  min: f64 = 5.0
  a + min == 7.0 ? u32(42) | u32(2)
}

main: (): i32 = i32_bits_u32(f())
`},
		{name: "an intrinsic called by a function declared above the local", helper: "f", declares: true, source: `
f: (): u32 {
  use: (a: f64, b: f64): f64 = min(a, b)
  min: f64 = 5.0
  use(4.5, 2.0) + min == 7.0 ? u32(42) | u32(2)
}

main: (): i32 = i32_bits_u32(f())
`},
		{name: "an intrinsic called above a function whose parameter has its name", helper: "f", declares: true, source: `
stand_in: (a: f64, b: f64): f64 = 1000.0

f: (): u32 {
  use: (a: f64, b: f64): f64 = min(a, b)
  inner: (min: (f64, f64) -> f64): u32 = use(4.5, 2.0) == 1000.0 ? u32(2) | u32(42)
  inner(stand_in)
}

main: (): i32 = i32_bits_u32(f())
`},
		{name: "another intrinsic", helper: "f", source: `
f: (): u32 {
  a: f64 = sqrt(4.0)
  sqrt: f64 = 5.0
  a + sqrt == 7.0 ? u32(42) | u32(2)
}

main: (): i32 = i32_bits_u32(f())
`},
		{name: "a conversion called above a local of its name", helper: "f", source: `
f: (x: u32): u32 {
  a: u8 = u8_trunc_u32(x)
  u8_trunc_u32: u32 = 35
  u32(a) + u8_trunc_u32
}

main: (): i32 = i32_bits_u32(f(u32(263)))
`},
		{name: "a library called above a local of its name", helper: "f", source: `
f: (x: u32): u32 {
  a: u32 = arm64.rev32(arm64.rev32(x))
  arm64: u32 = 1
  a + arm64
}

main: (): i32 = i32_bits_u32(f(u32(41)))
`},
	} {
		t.Run(program.name, func(t *testing.T) {
			name := "unbound_" + strings.NewReplacer(" ", "_").Replace(program.name)
			comp := func() Compilation { return New().WithSource(name+".oak", strings.TrimSpace(program.source)+"\n") }
			report, err := comp().Optimizations().Get()
			if err != nil {
				t.Fatalf("the build's check: %v", err)
			}
			_, expanded := decision(report, OptimizationInlineLeaf, opt.Passed, "main", "inlined "+program.helper+" ")
			if program.declares && expanded {
				t.Fatalf("%s declares a function and is expanded into main: %v", program.helper, report.Remarks)
			}
			if !program.declares && !expanded {
				t.Fatalf("%s is not expanded into main, so the program shows nothing: %v", program.helper, report.Remarks)
			}
			checkOnEveryLane(t, name, comp, 42, false)
		})
	}
}

// A caller that declares a name the helper reads unbound cannot host a
// copy of the helper: the copy's use would find the caller's declaration.
// The call stays a call, and the program gives 42.
func TestAHelperIsNotExpandedUnderABindingOfANameItReadsUnbound(t *testing.T) {
	const source = `f: (): u32 {
  a: f64 = min(4.5, 2.0)
  min: f64 = 5.0
  a + min == 7.0 ? u32(40) | u32(2)
}

main: (): i32 {
  min: u32 = 2
  i32_bits_u32(f() + min)
}
`
	comp := func() Compilation { return New().WithSource("hosted.oak", source) }
	report, err := comp().Optimizations().Get()
	if err != nil {
		t.Fatalf("the build's check: %v", err)
	}
	if _, expanded := decision(report, OptimizationInlineLeaf, opt.Passed, "main", "inlined f "); expanded {
		t.Errorf("f is expanded into main, which declares the name f reads above its own declaration of it: %v", report.Remarks)
	}
	checkOnEveryLane(t, "hosted", comp, 42, false)
}

// The tokens of a copy of a helper name the place the helper was written
// at (inlineContext). In a file given alone the number of the expansion
// stood where a file's name stands, so everything that reads a token's
// file named a file no program has: a diagnostic about the copy
// (`inline:check:2:3:12`), the assertion that fails in it (`assertion
// failed at inline:check:2:2`) and its line in the debug information
// (`#line 2 "inline:check:2"`).
func TestACopyOfAHelperIsPlacedWhereTheHelperIsWritten(t *testing.T) {
	const source = `check: (x: u32): u32 {
  assert(x < u32(10))
  x + u32(1)
}

main: (): i32 {
  a: u32 = check(u32(3))
  b: u32 = check(u32(4))
  i32_bits_u32(a + b)
}
`
	comp := New().WithSource("placed.oak", source)
	report, err := comp.Optimizations().Get()
	if err != nil {
		t.Fatalf("the build's check: %v", err)
	}
	if _, expanded := decision(report, OptimizationInlineLeaf, opt.Passed, "main", "inlined check "); !expanded {
		t.Fatalf("check is not expanded into main, so the program shows nothing: %v", report.Remarks)
	}
	emitted, err := comp.WithLineDirectives().EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC: %v", err)
	}
	if strings.Contains(emitted, "inline:") {
		for _, line := range strings.Split(emitted, "\n") {
			if strings.Contains(line, "inline:") {
				t.Errorf("the emitted C names a place no source has: %s", strings.TrimSpace(line))
			}
		}
	}
	for _, want := range []string{`"placed.oak", 2 )`, `#line 2 "placed.oak"`} {
		if !strings.Contains(emitted, want) {
			t.Errorf("the emitted C lacks %s: the assertion of the copy and its line are the helper's, in the program's file", want)
		}
	}

	// The same text as a file given alone, which is loaded as a package
	// (WithFile): its tokens name their file, a copy's the helper's, and
	// the emitted C names the file as the command did.
	file := filepath.Join(t.TempDir(), "placed.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	emitted, err = New().WithFile(file, source).WithLineDirectives().EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC of the file: %v", err)
	}
	if strings.Contains(emitted, "inline:") {
		t.Errorf("the emitted C of the file names a place no source has:\n%s", linesContaining(emitted, "inline:"))
	}
	for _, want := range []string{sourceNameLiteralForTest(file) + ", 2 )", "#line 2 " + sourceNameLiteralForTest(file)} {
		if !strings.Contains(emitted, want) {
			t.Errorf("the emitted C of the file lacks %s", want)
		}
	}
}

// What an expansion names in a diagnostic is spelled as the program wrote
// it (docs/spec/15-diagnostics.md section 4): a local of the helper by the
// helper's name for it, and the temporaries of an argument and of a
// result, which the program did not name, by what they hold.
func TestTheNamesOfAnExpansionAreSpelledAsTheProgramWroteThem(t *testing.T) {
	for _, tt := range []struct{ text, want string }{
		{"undefined variable: __inl1_l_min", "undefined variable: min"},
		{"variable __inl12_l_a1 already declared", "variable a1 already declared"},
		{"__inl3_arg0: expected u32, got u8", "argument 1 of an inlined call: expected u32, got u8"},
		{"__inl3_arg11 and __inl4_r", "argument 12 of an inlined call and the value of an inlined call"},
		{"binder __inl2_q_i, and __inl2_q_q_j inside it", "binder i, and j inside it"},
		{"[2]__inl7_l_Box_u8 here", "[2]Box_u8 here"},
		// What only resembles one is left as it is.
		{"__inl_l_x, __inl1, __inl1_, __inl1_x, x__inl1_l_y, inl1_l_x", "__inl_l_x, __inl1, __inl1_, __inl1_x, x__inl1_l_y, inl1_l_x"},
		{"no name of an expansion here", "no name of an expansion here"},
	} {
		if got := spellInlinedNames(tt.text); got != tt.want {
			t.Errorf("spellInlinedNames(%q) = %q, want %q", tt.text, got, tt.want)
		}
	}
	// Every diagnostic of a check is finished with them.
	d := diagnostic.NewDiagnosticWithCode(lsp.Range{Start: lsp.Position{Line: 2, Character: 11}, End: lsp.Position{Line: 2, Character: 14}}, "typechecker", "OAK-T1001", "[type error] undefined variable: __inl1_l_min")
	d.AddNote("__inl1_l_min is read here")
	(&diagnosticNames{}).finish([]*diagnostic.Diagnostic{d})
	if want := "error[OAK-T1001]: 3:12: [type error] undefined variable: min\n  = note: min is read here"; d.PlainText() != want {
		t.Errorf("the finished diagnostic is\n%s\nwant\n%s", d.PlainText(), want)
	}
}

// The program as written was accepted before the first call was expanded,
// by the checker that reads the expansion. An error that only the expanded
// program has is therefore the compiler's, and it is reported as one: an
// internal error of the inlining phase, never `typecheck failed` with a
// type error at a line of a helper that is right
// (docs/spec/15-diagnostics.md section 13).
func TestAnErrorOnlyTheExpansionHasIsTheCompilers(t *testing.T) {
	at := lsp.Range{Start: lsp.Position{Line: 2, Character: 11}, End: lsp.Position{Line: 2, Character: 14}}
	refused := diagnostic.NewDiagnosticWithCode(at, "typechecker", "OAK-T1001", "[type error] undefined variable: min")
	second := diagnostic.NewDiagnosticWithCode(at, "typechecker", "OAK-T1101", "[type error] another")
	recorded := diagnostic.NewDiagnosticWithCode(at, "typechecker", "OAK-T0701", "a report")
	recorded.Severity = diagnostic.SeverityInformation
	before := ice.Current()
	defer ice.Resume(before)
	for _, tc := range []struct {
		name        string
		check       inlineSourceCheck
		diagnostics []*diagnostic.Diagnostic
		want        string
	}{
		{"an error after an expansion", inlineSourceCheck{expanded: true}, []*diagnostic.Diagnostic{recorded, refused},
			"the source inliner expanded a call into code that the type checker refuses, and the program as written is accepted: error[OAK-T1001]: 3:12: [type error] undefined variable: min"},
		{"two errors", inlineSourceCheck{expanded: true}, []*diagnostic.Diagnostic{refused, second},
			"undefined variable: min (and 1 more)"},
		{"no error", inlineSourceCheck{expanded: true}, []*diagnostic.Diagnostic{recorded}, ""},
		// Nothing was expanded: the tree is the program's, and so is the error.
		{"an error without an expansion", inlineSourceCheck{}, []*diagnostic.Diagnostic{refused}, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ice.Resume(before)
			message := panicOf(func() { tc.check.refuseExpansion("the type checker", tc.diagnostics) })
			switch {
			case tc.want == "" && message != "":
				t.Errorf("an internal error where there is none: %s", message)
			case tc.want != "" && !strings.Contains(message, tc.want):
				t.Errorf("the internal error is %q, want it to say %q", message, tc.want)
			case tc.want != "" && ice.Current() != ice.Inline:
				t.Errorf("the internal error is reported under %v, want %v", ice.Current(), ice.Inline)
			}
		})
	}
}
