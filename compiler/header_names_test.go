package compiler

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// The C stage's finding about a name of the program is a diagnostic of
// the program (docs/spec/90-backend.md, "C identifier mangling"; library
// request D73): OAK-C0601, at the first declaration of the name, saying
// what the name is there and what the header defines it as. The tests
// here give the finding by hand, as the C stage reads it from the C
// compiler and the preprocessor (cbuild.go), so they run without either.

// headerNamesProgram declares a name in every position a value name is
// written into C as the program spelled it.
const headerNamesProgram = `Slot: type = Full: u32 | Empty

Pair: type = struct {
  zq_field: u32
  zq_other: u32
}

zq_global: u32 = 3

fn (zq_receiver: Slot) get() -> u32 = zq_receiver ?
  | .Full(zq_binder) => zq_binder
  | .Empty => 0

inc: (zq_parameter: u32): u32 = zq_parameter + 1

apply: (f: (u32) -> u32, x: u32): u32 = f(x)

small: (): Bool = forall (zq_bound: u8) { zq_bound < 255 || zq_bound == 255 }

main: (): i32 {
  zq_local: u32 = 1
  p: Pair = Pair { zq_field: 1, zq_other: 2 }
  s: Slot = .Full(2)
  doubled: u32 = apply(fn(zq_literal: u32): u32 = zq_literal + zq_literal, 2)
  assert(small())
  i32_bits_u32(zq_local + p.zq_field + s.get() + inc(zq_global) + doubled)
}
`

func TestHeaderNamesArePlacedInTheProgram(t *testing.T) {
	out, err := New().WithSource("names.oak", headerNamesProgram).EmitCBuild().Get()
	if err != nil {
		t.Fatalf("the program does not compile: %v", err)
	}
	wants := []struct {
		name, place, what string
	}{
		{"zq_local", "21:3", "the local zq_local of main"},
		{"zq_parameter", "14:7", "the parameter zq_parameter of inc"},
		{"zq_receiver", "10:5", "the receiver zq_receiver of get"},
		{"zq_binder", "11:11", "the binder zq_binder of a match arm of get"},
		{"zq_bound", "18:27", "the binder zq_bound of a quantifier of small"},
		{"zq_literal", "24:27", "the parameter zq_literal of a function literal of main"},
		{"zq_global", "8:1", "the top-level binding zq_global"},
		{"zq_field", "4:3", "the field zq_field of Pair"},
		{"Full", "1:14", "the variant Full of Slot, whose name the C backend gives its payload,"},
	}
	finding := &HeaderNames{Target: "linux/arm64"}
	for i, want := range wants {
		// The generated C holds a stop line for the name, which is how
		// the C stage comes to ask about it.
		if !strings.Contains(out.C, "\nOAK_NAME_IS_FREE("+want.name+");\n") {
			t.Errorf("the unit has no stop line for %s", want.name)
		}
		finding.Macros = append(finding.Macros, HeaderMacro{Name: want.name, Defined: true, Definition: fmt.Sprintf("(%d)", i), File: "/usr/include/sys/example.h", Line: 40 + i})
	}
	var refusal *DiagnosticError
	if err := out.RefuseHeaderNames(finding); !errors.As(err, &refusal) || refusal.Phase != "names" {
		t.Fatalf("the finding is not a refusal of the program: %v", err)
	}
	if len(refusal.Diagnostics) != len(wants) {
		t.Fatalf("%d diagnostics for %d names:\n%v", len(refusal.Diagnostics), len(wants), refusal)
	}
	for i, want := range wants {
		d := refusal.Diagnostics[i]
		if err := d.Validate(); err != nil || d.Severity != diagnostic.SeverityError || d.Code != CodeHeaderName || !d.HasPosition() {
			t.Errorf("%s: want %s as an error with a position, got (%v) %s", want.name, CodeHeaderName, err, d.PlainText())
			continue
		}
		rendered := d.Rendered(nil)
		title := fmt.Sprintf("error[OAK-C0601]: %s: %s is a macro of a header of this unit: #define %s (%d)", want.place, want.what, want.name, i)
		if first, _, _ := strings.Cut(rendered, "\n"); first != title {
			t.Errorf("%s: the diagnostic begins\n  %s\nwant\n  %s", want.name, first, title)
		}
		if note := fmt.Sprintf("the macro is defined at /usr/include/sys/example.h:%d, which the generated C includes for linux/arm64", 40+i); !strings.Contains(rendered, note) {
			t.Errorf("%s: the diagnostic does not say where the macro is defined:\n%s", want.name, rendered)
		}
	}
	// Any other error of the C stage is left as it is.
	other := errors.New("C compilation for linux/arm64 failed (cc): exit status 1")
	if got := out.RefuseHeaderNames(other); got != other {
		t.Errorf("an error that holds no names became %v", got)
	}
	if got := out.RefuseHeaderNames(nil); got != nil {
		t.Errorf("no error became %v", got)
	}
}

// A name the root package declares is shown before one of the library's:
// the program's author can change the first. A name only a package of the
// library declares is shown there, in the library's file.
func TestHeaderNamesPreferTheRootPackagesDeclaration(t *testing.T) {
	out, err := New().WithSource("names.oak", `main: (): i32 {
  low: u32 = 1
  bytes: [4]u8 = [1, 2, 3, 4]
  i32_bits_u32(low + len(view(&bytes)) - 5)
}
`).EmitCBuild().Get()
	if err != nil {
		t.Fatalf("the program does not compile: %v", err)
	}
	var refusal *DiagnosticError
	if err := out.RefuseHeaderNames(&HeaderNames{Macros: []HeaderMacro{{Name: "low", Defined: true, Definition: "0"}}}); !errors.As(err, &refusal) || len(refusal.Diagnostics) != 1 {
		t.Fatalf("the finding is not one diagnostic: %v", err)
	}
	if rendered := refusal.Diagnostics[0].Rendered(nil); !strings.HasPrefix(rendered, "error[OAK-C0601]: 2:3: the local low of main is a macro of a header of this unit: #define low 0") {
		t.Errorf("the diagnostic is not at the root package's declaration:\n%s", rendered)
	}
}

// A finding that names what no declaration of the program spells is still
// a refusal with the code: the name, without a place. So is a finding
// whose caller has no program to place it in.
func TestHeaderNamesWithoutADeclaration(t *testing.T) {
	out, err := New().WithSource("names.oak", "main: (): i32 = 0\n").EmitCBuild().Get()
	if err != nil {
		t.Fatalf("the program does not compile: %v", err)
	}
	finding := &HeaderNames{Target: "darwin/arm64", Macros: []HeaderMacro{{Name: "zq_absent"}}}
	for name, refusal := range map[string]error{"placed": out.RefuseHeaderNames(finding), "by itself": finding} {
		text := refusal.Error()
		if !strings.Contains(text, "error[OAK-C0601]: the name zq_absent is a macro of a header of this unit") || !strings.Contains(text, "the preprocessor did not list its definition") {
			t.Errorf("%s: the refusal reads\n%s", name, text)
		}
	}
}

func TestReadHeaderMacros(t *testing.T) {
	const preprocessed = `# 1 "program.c"
# 1 "<built-in>" 1
#define __STDC__ 1
#define zq_predefined 1
# 1 "<command line>" 1
#define zq_argument zq_other
# 1 "program.c" 2
# 1 "/usr/include/stdlib.h" 1 3 4
# 61 "/usr/include/stdlib.h" 3 4
#define zq_first 1


#define zq_function(x) ((x) + 1)
#define zq_empty
# 300 "/usr/include/sys/signal.h" 3 4
#define sv_onstack sv_flags
#define zq_twice 1
#undef zq_gone
#define zq_gone 2
# 340 "/usr/include/sys/signal.h" 3 4
#undef zq_gone
#define zq_twice (2)
#line 7 "program.c"
#define zq_unit "text"
#define OAK_NAME_(...) #__VA_ARGS__
#define OAK_NAME_IS_FREE(name) typedef char oak_name_is_free_##name[ __builtin_strcmp(OAK_NAME_(name), #name) == 0 ? 1 : -1 ]
#define zq_late 9
`
	names := []string{"sv_onstack", "zq_predefined", "zq_argument", "zq_first", "zq_function", "zq_empty", "zq_twice", "zq_gone", "zq_unit", "zq_late", "zq_never"}
	got := ReadHeaderMacros(strings.NewReader(preprocessed), names)
	want := map[string]HeaderMacro{
		"sv_onstack":    {Name: "sv_onstack", Defined: true, Definition: "sv_flags", File: "/usr/include/sys/signal.h", Line: 300},
		"zq_predefined": {Name: "zq_predefined", Defined: true, Definition: "1", File: "<built-in>", Line: 2},
		"zq_argument":   {Name: "zq_argument", Defined: true, Definition: "zq_other", File: "<command line>", Line: 1},
		"zq_first":      {Name: "zq_first", Defined: true, Definition: "1", File: "/usr/include/stdlib.h", Line: 61},
		"zq_function":   {Name: "zq_function", Defined: true, Definition: "(x) ((x) + 1)", File: "/usr/include/stdlib.h", Line: 64},
		"zq_empty":      {Name: "zq_empty", Defined: true, Definition: "", File: "/usr/include/stdlib.h", Line: 65},
		"zq_twice":      {Name: "zq_twice", Defined: true, Definition: "(2)", File: "/usr/include/sys/signal.h", Line: 341},
		"zq_unit":       {Name: "zq_unit", Defined: true, Definition: `"text"`, File: "program.c", Line: 7},
	}
	for _, name := range names {
		if got[name] != want[name] {
			t.Errorf("%s: read %+v, want %+v", name, got[name], want[name])
		}
	}
	if len(got) != len(want) {
		t.Errorf("read %d macros, want %d: %+v", len(got), len(want), got)
	}
	sorted := SortedHeaderMacros(got, []string{"zq_never", "zq_first", "sv_onstack"})
	if len(sorted) != 3 || sorted[0].Name != "sv_onstack" || sorted[1].Name != "zq_first" || sorted[2] != (HeaderMacro{Name: "zq_never"}) {
		t.Errorf("the macros of a finding are not in the order of their names: %+v", sorted)
	}
}
