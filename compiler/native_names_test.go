package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/opt"
)

// printedNames names a function by its spelling, and with its internal name
// beside the spelling where another function of the set has the spelling.
func TestPrintedNames(t *testing.T) {
	names := []string{"0in0_pick_u32", "0in1_pick_u32", "0spec_same_u64", "same_u64", "0spec_alone_u8", "0fn_len", "main", "0in0_pick_u32"}
	printed := printedNames(names)
	for name, want := range map[string]string{
		"0in0_pick_u32":  "pick_u32 (0in0_pick_u32)",
		"0in1_pick_u32":  "pick_u32 (0in1_pick_u32)",
		"0spec_same_u64": "same_u64 (0spec_same_u64)",
		"same_u64":       "same_u64",
		"0spec_alone_u8": "alone_u8",
		"0fn_len":        "len",
		"main":           "main",
		// A name that is not of the set is spelled.
		"0spec_other_u8": "other_u8",
	} {
		if got := printed(name); got != want {
			t.Errorf("printed(%s) = %q, want %q", name, got, want)
		}
	}
}

// tellUnitApart puts the internal name beside the spelling at the places a
// line of the native log names its unit, for a unit that shares its
// spelling with another function of the build, and nowhere else. The lines
// are made as the lowering makes them, under the unit's own name, which the
// diagnostic spells.
func TestTellUnitApart(t *testing.T) {
	const unit, other, alone = "0in0_pick_u32", "0in1_pick_u32", "0spec_alone_u8"
	printed := printedNames([]string{unit, other, alone, "main"})
	cases := []struct{ name, of, made, want string }{
		{"a verdict", unit,
			"native backend: asm unit " + unit + ": proven equal to its Oak body (the same term on both sides)",
			"native backend: asm unit pick_u32 (0in0_pick_u32): proven equal to its Oak body (the same term on both sides)"},
		{"a verdict of the other unit", other,
			"native backend: asm unit " + other + ": proven equal to its Oak body (the same term on both sides)",
			"native backend: asm unit pick_u32 (0in1_pick_u32): proven equal to its Oak body (the same term on both sides)"},
		{"a disagreement", unit,
			"native backend: asm unit " + unit + " disagrees with its Oak body at n=1: asm yields 2, Oak yields 3",
			"native backend: asm unit pick_u32 (0in0_pick_u32) disagrees with its Oak body at n=1: asm yields 2, Oak yields 3"},
		{"a verdict the assembler gave a parenthesis of its own", unit,
			"native backend: asm unit " + unit + " (the package global total): proven equal to its Oak body in the package global total",
			"native backend: asm unit pick_u32 (0in0_pick_u32) (the package global total): proven equal to its Oak body in the package global total"},
		{"a function left to the C backend", unit,
			"native backend: " + unit + " left to the C backend (a float parameter)",
			"native backend: pick_u32 (0in0_pick_u32) left to the C backend (a float parameter)"},
		{"a line of the backend's own", unit,
			"native backend: " + unit + ": 2 rotation(s) lowered to ror",
			"native backend: pick_u32 (0in0_pick_u32): 2 rotation(s) lowered to ror"},
		{"the checker's refusal", unit,
			"native backend: the checker refuses the lowering of " + unit + ": the frame is not restored",
			"native backend: the checker refuses the lowering of pick_u32 (0in0_pick_u32): the frame is not restored"},
		// A longer name that begins with the spelling is another function.
		{"a longer name after the anchor", unit,
			"native backend: asm unit pick_u32_wide: proven equal to its Oak body (the same term on both sides)",
			"native backend: asm unit pick_u32_wide: proven equal to its Oak body (the same term on both sides)"},
		{"a longer name at the head", unit,
			"native backend: pick_u32_wide left to the C backend (a float parameter)",
			"native backend: pick_u32_wide left to the C backend (a float parameter)"},
		// A function the line names for another reason stays as the line
		// spelled it: only the unit the line is for is told apart.
		{"a callee of the unit", unit,
			"native backend: asm unit " + unit + ": proven equal at every scalar return or tail transfer to " + other + " (relative to " + other + ")",
			"native backend: asm unit pick_u32 (0in0_pick_u32): proven equal at every scalar return or tail transfer to pick_u32 (relative to pick_u32)"},
		// A unit whose spelling no other function has keeps its lines.
		{"a unit of a spelling of its own", alone,
			"native backend: asm unit " + alone + ": proven equal to its Oak body (the same term on both sides)",
			"native backend: asm unit alone_u8: proven equal to its Oak body (the same term on both sides)"},
		{"a unit with one name", "main",
			"native backend: asm unit main: proven equal to its Oak body (the same term on both sides)",
			"native backend: asm unit main: proven equal to its Oak body (the same term on both sides)"},
	}
	for _, c := range cases {
		line := diagnostic.NewInformation(lsp.Range{}, "native", c.made)
		tellUnitApart([]*diagnostic.Diagnostic{line}, c.of, printed)
		if line.Message != c.want || line.Title != c.want {
			t.Errorf("%s:\n got  %s\n want %s", c.name, line.Message, c.want)
		}
		// Told apart once: a second pass leaves the line as it is.
		tellUnitApart([]*diagnostic.Diagnostic{line}, c.of, printed)
		if line.Message != c.want {
			t.Errorf("%s, a second time:\n got  %s\n want %s", c.name, line.Message, c.want)
		}
	}
	// The line for a function OAK_NATIVE_ONLY left out says the internal
	// name itself (nameBesideSpelling), and is not headed with it again.
	left := diagnostic.NewInformation(lsp.Range{}, "native", "native backend: "+unit+" left to the C backend (OAK_NATIVE_ONLY names other functions; this one is "+unit+")")
	nameBesideSpelling(left, unit)
	tellUnitApart([]*diagnostic.Diagnostic{left}, unit, printed)
	if want := "native backend: pick_u32 left to the C backend (OAK_NATIVE_ONLY names other functions; this one is pick_u32, internal name 0in0_pick_u32)"; left.Message != want {
		t.Errorf("the line of a function the switch left out:\n got  %s\n want %s", left.Message, want)
	}
	// A function with one name keeps the line it had.
	plain := diagnostic.NewInformation(lsp.Range{}, "native", "native backend: main left to the C backend (OAK_NATIVE_ONLY names other functions; this one is main)")
	nameBesideSpelling(plain, "main")
	if want := "native backend: main left to the C backend (OAK_NATIVE_ONLY names other functions; this one is main)"; plain.Message != want {
		t.Errorf("the line of a function with one name:\n got  %s\n want %s", plain.Message, want)
	}
}

// listLine names each function a line of the native log lists as
// printedNames gives it, and the rest of the line as a diagnostic spells
// it: the lines of the call graph, made as the lowering makes them.
func TestListLine(t *testing.T) {
	const unit, other, alone = "0in0_pick_u32", "0in1_pick_u32", "0spec_alone_u8"
	printed := printedNames([]string{unit, other, alone, "first", "main"})
	for _, c := range []struct{ name, made, want string }{
		{"the functions no entry point reaches",
			"native backend: call graph: 4 function(s) no entry point reaches after helper expansion: " + unit + ", " + other + ", " + alone + ", first",
			"native backend: call graph: 4 function(s) no entry point reaches after helper expansion: pick_u32 (0in0_pick_u32), pick_u32 (0in1_pick_u32), alone_u8, first"},
		{"a root of trusted verdicts and its callers",
			"native backend: call graph: " + unit + " keeps 2 caller(s) trusted through its verdict (asm unit " + unit + ": not verified (every path traps) — trusted per docs/spec/94-assembler.md §5): " + other + ", main",
			"native backend: call graph: pick_u32 (0in0_pick_u32) keeps 2 caller(s) trusted through its verdict (asm unit pick_u32 (0in0_pick_u32): not verified (every path traps) — trusted per docs/spec/94-assembler.md §5): pick_u32 (0in1_pick_u32), main"},
		{"functions of spellings of their own",
			"native backend: call graph: 2 function(s) no entry point reaches after helper expansion: " + alone + ", first",
			"native backend: call graph: 2 function(s) no entry point reaches after helper expansion: alone_u8, first"},
		// A longer name is another function, and a text that is no name
		// stays.
		{"a longer name",
			"native backend: call graph: 1 function(s) no entry point reaches after helper expansion: " + unit + "_wide",
			"native backend: call graph: 1 function(s) no entry point reaches after helper expansion: pick_u32_wide"},
	} {
		line := listLine(c.made, printed)
		if line.Message != c.want || line.Title != c.want {
			t.Errorf("%s:\n got  %s\n want %s", c.name, line.Message, c.want)
		}
		if line.Source != "native" || line.Severity != diagnostic.SeverityInformation {
			t.Errorf("%s: the line is of source %s and severity %v", c.name, line.Source, line.Severity)
		}
	}
}

// The refusal of the verified profile names a body with its internal name
// where another function of the build has its spelling, whether or not the
// refusal names that one too: the other may be a body the lane did not
// lower because main does not reach it, or a function of the lowered
// program that the lane has in no table. A body whose spelling no other
// function has is named by the spelling alone.
func TestVerifiedProfileNamesABodyAmongTheBuild(t *testing.T) {
	inFirst, inSecond := ast.LocalTemplateName(0, "held")+"_u32", ast.LocalTemplateName(1, "held")+"_u32"
	trapping := map[string]asm.Verdict{
		inSecond: {Kind: asm.VerdictTrusted, Message: "asm unit " + inSecond + ": not verified (every path traps) — trusted per docs/spec/94-assembler.md §5"},
		"main":   {Kind: asm.VerdictProven},
	}
	const reason = "\n  trusted: every path traps (1): "
	accounted := map[string]bool{inSecond: true, "main": true}
	cases := []struct {
		name    string
		lowered *LoweredProgram
		want    string
	}{
		{name: "the other is a body main does not reach",
			lowered: &LoweredProgram{Model: &SemanticModel{NativeVerdicts: trapping, NativeUnreachable: map[string]bool{inFirst: true}, NativeBoundsElisionsAccounted: accounted}},
			want:    reason + "held_u32 (" + inSecond + ")"},
		{name: "the other is a function the lane has in no table",
			lowered: &LoweredProgram{Model: &SemanticModel{NativeVerdicts: trapping, NativeBoundsElisionsAccounted: accounted},
				Root: &ast.Program{Statements: []ast.Statement{&ast.FunctionStatement{Name: &ast.Identifier{Value: inFirst}}}}},
			want: reason + "held_u32 (" + inSecond + ")"},
		{name: "the other was left to the C backend",
			lowered: &LoweredProgram{Model: &SemanticModel{NativeVerdicts: trapping, NativeFallbacks: map[string]string{inFirst: "a float parameter"}, NativeBoundsElisionsAccounted: accounted}},
			want:    "\n  left to the C backend: a float parameter (1): held_u32 (" + inFirst + ")" + reason + "held_u32 (" + inSecond + ")"},
		{name: "no other function has the spelling",
			lowered: &LoweredProgram{Model: &SemanticModel{NativeVerdicts: trapping, NativeBoundsElisionsAccounted: accounted}},
			want:    reason + "held_u32"},
	}
	for _, c := range cases {
		refusal := New().WithVerifiedProfile().verifiedProfile(c.lowered)
		if refusal == nil {
			t.Errorf("%s: the profile accepts a body that is not proven", c.name)
			continue
		}
		if !strings.HasSuffix(refusal.Error(), c.want) {
			t.Errorf("%s: the refusal does not end with %q:\n%s", c.name, c.want, refusal)
		}
	}
}

// The optimization report the lane prints heads the remarks of a function
// with its internal name beside the spelling where another function of the
// build has the spelling, whether or not the report has remarks for that
// one, and spells its remarks as the report of the model does.
func TestPrintedReportNamesAFunctionAmongTheBuild(t *testing.T) {
	inFirst, inSecond := ast.LocalTemplateName(0, "pick")+"_u32", ast.LocalTemplateName(1, "pick")+"_u32"
	report := &opt.Report{}
	report.Passed(inSecond, "strength", "1 constant operation(s) of "+inSecond+" reduced", "the divisor of "+inSecond+" is 8")
	report.Analysis("main", "verify", "proven")
	// The same remarks under the name the function is to be printed with,
	// each text as the program spells it.
	headed := func(name string) string {
		want := &opt.Report{}
		want.Passed(name, "strength", "1 constant operation(s) of pick_u32 reduced", "the divisor of pick_u32 is 8")
		want.Analysis("main", "verify", "proven")
		return want.String()
	}
	if got, want := printedReport(report, printedNames([]string{inFirst, inSecond, "main"})), headed("pick_u32 ("+inSecond+")"); got != want || !strings.Contains(got, "\npick_u32 ("+inSecond+"):\n") {
		t.Errorf("beside another function of the spelling:\n%s\nwant:\n%s", got, want)
	}
	if got, want := printedReport(report, printedNames([]string{inSecond, "main"})), headed("pick_u32"); got != want || !strings.Contains(got, "\npick_u32:\n") {
		t.Errorf("with a spelling of its own:\n%s\nwant:\n%s", got, want)
	}
	if got := printedReport(nil, printedNames(nil)); got != "" {
		t.Errorf("no report prints %q", got)
	}
}
