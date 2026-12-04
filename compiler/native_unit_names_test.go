package compiler

import (
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/target"
)

// The name of a unit of the native lane (asm.Function.Name) is the name
// its function has in the lowered program (nativegen.NativeSymbol): the
// one name the tables of the lane are keyed by, the spelling of a call to
// it, and what the encoder asks the C generator a symbol for. For a
// function the compiler has under a name no program can write, an
// instance of a generic function or a function of the root declared under
// the name of a builtin or of a layout query, that is the internal name
// (ast.InstanceName, ast.BuiltinShadowName).
//
// What leaves the compiler is the program's spelling, and one function
// makes it from the internal name (ast.SourceSpelling): every diagnostic
// is spelled by it where the diagnostic is made, a line of the native log
// among them, and the refusals of the native link, which are no
// diagnostics, spell their bodies by it themselves. The symbol of the
// object is the C generator's (codegen.CFunctionName), made from the same
// spelling.

// nativeLanes are the targets the native backend lowers for.
var nativeLanes = []target.Target{
	{OS: target.OSLinux, Arch: target.ArchArm64},
	{OS: target.OSLinux, Arch: target.ArchRiscv64},
}

// unitsAndLog checks a program with native bodies and returns the names of
// its units, sorted, and the lines the assembler stitcher and the native
// backend report.
func unitsAndLog(t *testing.T, comp Compilation) (units []string, log []string, model *SemanticModel) {
	t.Helper()
	model, err := comp.WithNativeBodies().WithNativeAsm().WithVerifyFresh().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d != nil && (d.Source == "native" || d.Source == "asm") {
			log = append(log, d.Message)
		}
	}).Check().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v\n%s", err, strings.Join(log, "\n"))
	}
	for _, fn := range model.AsmFunctions {
		units = append(units, fn.Name)
	}
	sort.Strings(units)
	return units, log, model
}

// unitsOfLog returns the names the log gives the units it has a verdict
// for, each with the number of its lines: what stands between `asm unit `
// and the colon, which is the unit's spelling, and where another unit of
// the build has the spelling the internal name beside it in parentheses
// (tellUnitApart).
func unitsOfLog(log []string) map[string]int {
	named := map[string]int{}
	for _, line := range log {
		if match := unitOfLine.FindStringSubmatch(line); match != nil {
			named[match[1]]++
		}
	}
	return named
}

var unitOfLine = regexp.MustCompile(`asm unit ([^ :()]+(?: \([^ :()]+\))?):`)

// internalName reports whether a text shows a name of the compiler's own.
func internalName(text string) bool {
	return ast.SourceSpelling(text) != text
}

// Two units never have one name in the log, and the name a unit has there
// is the one its symbol is made from. A function of the root spelled like
// a layout query is `0fn_offset_of` to the compiler and `offset_of` in the
// log. What else could be printed under that spelling is an instance,
// `offset[T]` at a type `of`: a declaration of the package owns the
// spelling, so the instance takes the generated one, in the tree and in
// the log, and that one holds the function and its argument. The same
// holds of a plain name, `pick[T]` at `u32` beside a function `pick_u32`.
// Two instances of one function differ by their arguments, which are in
// the spelling; two whose arguments spell alike differ because the second
// takes the generated spelling. And an instance of a generic function the
// compiler has under an internal name, one declared under a builtin's name
// or with a body under a layout query's, is spelled from the name the
// program gave the function, so what else has the spelling is told from it
// the same way (typechecker.instantiateFunctionTemplate).
func TestNativeLogNamesEachUnitOnce(t *testing.T) {
	generated := func(function string, arguments ...string) string {
		return modules.Specialization(function, arguments)
	}
	programs := []struct {
		name, source string
		// units are the names of the units and printed what the log calls
		// each; left are the functions the native backend leaves to the C
		// backend (one that takes a value of a refinement, and a main that
		// constructs one).
		units, printed, left []string
	}{
		{name: "a_function_and_an_instance_under_a_layout_querys_name", source: `of: type = struct { v: u32 }

offset[T]: (x: T, n: u32): u32 = n + u32(1)

offset_of: (n: u32): u32 = n + u32(2)

main: (): i32 {
  r: u32 = offset(of { v: u32(5) }, u32(30)) + offset_of(u32(9))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.BuiltinShadowName("offset_of"), ast.InstanceName(generated("offset", "of")), "main"},
			printed: []string{"offset_of", generated("offset", "of"), "main"}},
		// The same at a refinement, a value of which the native backend
		// leaves to the C backend with the function that takes it.
		{name: "a_function_and_an_instance_under_a_layout_querys_name_at_a_refinement", source: `of: type = u32 where value < 1000

offset[T]: (x: T, n: u32): u32 = n + u32(1)

offset_of: (n: u32): u32 = n + u32(2)

main: (): i32 {
  r: u32 = offset(of(u32(5)), u32(30)) + offset_of(u32(9))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.BuiltinShadowName("offset_of")},
			printed: []string{"offset_of"},
			left:    []string{"main", ast.InstanceName(generated("offset", "of"))}},
		{name: "a_function_and_an_instance_under_a_plain_name", source: `pick[T]: (x: T, n: u32): u32 = n + u32(1)

pick_u32: (n: u32): u32 = n + u32(2)

main: (): i32 {
  r: u32 = pick(u32(5), u32(30)) + pick_u32(u32(9))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.InstanceName(generated("pick", "u32")), "main", "pick_u32"},
			printed: []string{generated("pick", "u32"), "main", "pick_u32"}},
		{name: "an_instance_alone_under_a_layout_querys_name", source: `of: type = struct { v: u32 }

size[T]: (x: T, n: u32): u32 = n + u32(1)

main: (): i32 {
  size(of { v: u32(5) }, u32(41)) == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.InstanceName("size_of"), "main"},
			printed: []string{"size_of", "main"}},
		// The same at a refinement, a value of which the native backend
		// leaves to the C backend with the function that takes it.
		{name: "an_instance_alone_under_a_layout_querys_name_at_a_refinement", source: `of: type = u32 where value < 1000

size[T]: (x: T, n: u32): u32 = n + u32(1)

main: (): i32 {
  size(of(u32(5)), u32(41)) == u32(42) ? 42 | 1
}
`,
			units:   []string{},
			printed: []string{},
			left:    []string{"main", ast.InstanceName("size_of")}},
		{name: "two_instances_of_one_function", source: `pick[T]: (x: T, n: u32): u32 = n + u32(1)

main: (): i32 {
  r: u32 = pick(u32(5), u32(20)) + pick(u64(5), u32(20))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.InstanceName("pick_u32"), ast.InstanceName("pick_u64"), "main"},
			printed: []string{"pick_u32", "pick_u64", "main"}},
		// `both[a_b, c]` and `both[a, b_c]` are both spelled `both_a_b_c`:
		// the second takes the generated spelling, which keeps every
		// boundary between its arguments.
		{name: "two_instances_whose_flat_spellings_are_one", source: `a_b: type = struct { v: u32 }
c: type = struct { v: u32 }
a: type = struct { v: u32 }
b_c: type = struct { v: u32 }

both[S, T]: (x: S, y: T, n: u32): u32 = n + u32(1)

main: (): i32 {
  r: u32 = both(a_b { v: u32(1) }, c { v: u32(2) }, u32(20)) + both(a { v: u32(1) }, b_c { v: u32(2) }, u32(20))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.InstanceName("both_a_b_c"), ast.InstanceName(generated("both", "a", "b_c")), "main"},
			printed: []string{"both_a_b_c", generated("both", "a", "b_c"), "main"}},
		// The same at a refinement, a value of which the native backend
		// leaves to the C backend with the function that takes it.
		{name: "two_instances_whose_flat_spellings_are_one_at_a_refinement", source: `a_b: type = u32 where value < 1000
c: type = u32 where value < 1000
a: type = u32 where value < 1000
b_c: type = u32 where value < 1000

both[S, T]: (x: S, y: T, n: u32): u32 = n + u32(1)

main: (): i32 {
  r: u32 = both(a_b(u32(1)), c(u32(2)), u32(20)) + both(a(u32(1)), b_c(u32(2)), u32(20))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{},
			printed: []string{},
			left:    []string{"main", ast.InstanceName("both_a_b_c"), ast.InstanceName(generated("both", "a", "b_c"))}},
		{name: "a_generic_function_under_a_builtins_name_beside_a_function", source: `len[T]: (x: T, n: u32): u32 = n + u32(1)

len_u32: (n: u32): u32 = n + u32(2)

main: (): i32 {
  r: u32 = len(u32(5), u32(30)) + len_u32(u32(9))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.InstanceName(generated("len", "u32")), "len_u32", "main"},
			printed: []string{generated("len", "u32"), "len_u32", "main"}},
		{name: "a_generic_function_under_a_builtins_name_beside_an_instance", source: `b_c: type = struct { v: u32 }
c: type = struct { v: u32 }

len[T]: (x: T, n: u32): u32 = n + u32(1)

len_b[T]: (x: T, n: u32): u32 = n + u32(2)

main: (): i32 {
  r: u32 = len(b_c { v: u32(5) }, u32(30)) + len_b(c { v: u32(5) }, u32(9))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.InstanceName("len_b_c"), ast.InstanceName(generated("len_b", "c")), "main"},
			printed: []string{"len_b_c", generated("len_b", "c"), "main"}},
		// The same at a refinement, a value of which the native backend
		// leaves to the C backend with the function that takes it.
		{name: "a_generic_function_under_a_builtins_name_beside_an_instance_at_a_refinement", source: `b_c: type = u32 where value < 1000
c: type = u32 where value < 1000

len[T]: (x: T, n: u32): u32 = n + u32(1)

len_b[T]: (x: T, n: u32): u32 = n + u32(2)

main: (): i32 {
  r: u32 = len(b_c(u32(5)), u32(30)) + len_b(c(u32(5)), u32(9))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{},
			printed: []string{},
			left:    []string{"main", ast.InstanceName("len_b_c"), ast.InstanceName(generated("len_b", "c"))}},
		{name: "a_generic_function_under_a_layout_querys_name_beside_a_function", source: `size_of[T]: (x: T, n: u32): u32 = n + u32(1)

size_of_u32: (n: u32): u32 = n + u32(2)

main: (): i32 {
  r: u32 = size_of(u32(5), u32(30)) + size_of_u32(u32(9))
  r == u32(42) ? 42 | 1
}
`,
			units:   []string{ast.InstanceName(generated("size_of", "u32")), "main", "size_of_u32"},
			printed: []string{generated("size_of", "u32"), "main", "size_of_u32"}},
	}
	sorted := func(names []string) string {
		names = append([]string(nil), names...)
		sort.Strings(names)
		return strings.Join(names, ", ")
	}
	for _, program := range programs {
		for _, lane := range nativeLanes {
			t.Run(program.name+"/"+lane.Arch, func(t *testing.T) {
				units, log, model := unitsAndLog(t, New().WithSource("units.oak", program.source).WithTarget(lane))
				t.Logf("units: %s\n%s", strings.Join(units, ", "), strings.Join(log, "\n"))
				if sorted(units) != sorted(program.units) {
					t.Fatalf("units: %s, want %s", sorted(units), sorted(program.units))
				}
				// Each unit has a verdict under its own name, and what the
				// native backend left to the C backend is what the program
				// says it leaves.
				for _, unit := range units {
					if _, has := model.NativeVerdicts[unit]; !has {
						t.Errorf("no verdict under %s: %v", unit, model.NativeVerdicts)
					}
				}
				var left []string
				for name := range model.NativeFallbacks {
					left = append(left, name)
				}
				if sorted(left) != sorted(program.left) {
					t.Errorf("left to the C backend: %s, want %s (%v)", sorted(left), sorted(program.left), model.NativeFallbacks)
				}
				// The log has one name for each unit, and one verdict under
				// each name.
				var printed []string
				taken := map[string]string{}
				for _, unit := range units {
					name := ast.SourceSpelling(unit)
					if other, isTaken := taken[name]; isTaken {
						t.Errorf("%s and %s are both printed as %s", other, unit, name)
					}
					taken[name] = unit
					printed = append(printed, name)
				}
				if sorted(printed) != sorted(program.printed) {
					t.Errorf("printed as %s, want %s", sorted(printed), sorted(program.printed))
				}
				inLog := unitsOfLog(log)
				for _, name := range printed {
					if inLog[name] != 1 {
						t.Errorf("the log has %d verdicts for %s, want one", inLog[name], name)
					}
				}
				for name := range inLog {
					if taken[name] == "" {
						t.Errorf("the log has a verdict for %s, which no unit is printed as", name)
					}
				}
				for _, line := range log {
					if internalName(line) {
						t.Errorf("the log shows an internal name: %s", line)
					}
				}
			})
		}
	}
}

// The refusals of the native link are no diagnostics, and spell their
// bodies as one does. A body held back by the verified profile
// (Compilation.verifiedProfile) was listed under the key of its verdict:
// `0fn_offset_of`, `0spec_held_u32`.
func TestVerifiedProfileNamesABodyAsTheProgramDoes(t *testing.T) {
	// Every path of each body traps, which is a trusted verdict on both
	// lanes (verifiedProfileHeldProgram); `pub` keeps each out of the
	// source-level inliner, and main reaches them on a path it never takes.
	//
	// The bodies are two instances of one generic function, and a function
	// spelled like a layout query beside the instance that has its
	// spelling, `offset[T]` at `of`: four bodies, four names. `of` is a
	// record, which the native backend takes, and then a refinement, a
	// value of which it leaves to the C backend with the instance that
	// takes it (docs/spec/94-assembler.md §9, "A value of a refinement"):
	// three trusted bodies and two of the C backend's, each under the
	// name the program gave it.
	const body = `
pub held[T]: (n: T, d: u32): u32 {
  zero: u32 = u32(0)
  d / zero
}

pub offset[T]: (n: T, d: u32): u32 {
  zero: u32 = u32(0)
  d / zero
}

pub offset_of: (n: u32): u32 {
  zero: u32 = u32(0)
  n / zero
}

main: (): i32 {
  u32(6) == u32(6) ? i32_bits_u32(u32(6) - u32(6)) | i32_bits_u32(held(u32(1), u32(2)) + held(u64(1), u32(2)) + offset(OF, u32(2)) + offset_of(u32(1)))
}
`
	generated := modules.Specialization("offset", []string{"of"})
	programs := []struct {
		name, source string
		want         []string
	}{
		{"a record", "of: type = struct { v: u32 }\n" + strings.Replace(body, "OF", "of { v: u32(1) }", 1), []string{
			"verified profile: 4 bodies are not proven",
			"trusted: every path traps (4): " + generated + ", held_u32, held_u64, offset_of",
		}},
		{"a refinement", "of: type = u32 where value < 1000\n" + strings.Replace(body, "OF", "of(u32(1))", 1), []string{
			"verified profile: 5 bodies are not proven",
			"trusted: every path traps (3): held_u32, held_u64, offset_of",
			// The instance and main are the C backend's, the instance for
			// the value and main for it or for its call of the instance,
			// as the lane words it.
			"left to the C backend: a value of the refinement of (",
			generated,
			"main",
		}},
	}
	for _, program := range programs {
		for _, arch := range []string{target.ArchArm64, target.ArchRiscv64} {
			tgt := target.Target{OS: target.OSFreestanding, Arch: arch}
			_, err := New().WithSource("verified.oak", program.source).WithTarget(tgt).WithVerifiedProfile().EmitExecutable().Get()
			if err == nil {
				t.Fatalf("%s, %s: bodies that are not proven linked under the verified profile", program.name, tgt)
			}
			for _, want := range program.want {
				if !strings.Contains(err.Error(), want) {
					t.Errorf("%s, %s: refusal lacks %q:\n%s", program.name, tgt, want, err)
				}
			}
			if internalName(err.Error()) {
				t.Errorf("%s, %s: the refusal shows an internal name:\n%s", program.name, tgt, err)
			}
		}
	}
}

// A body the native backend left to the C backend refuses the native link
// (Compilation.allNative), under the name the program gave it.
func TestNativeLinkNamesABodyAsTheProgramDoes(t *testing.T) {
	// A float parameter stays with the C backend on the freestanding RISC-V
	// target (TestE2EVerifiedProfileRefusesCBodies).
	const source = `pub scale[T]: (x: T, y: f64) -> f64 = y * 2.0

pub offset_of: (y: f64) -> f64 = y * 4.0

main: (): i32 {
  scale(u32(1), 1.0) + offset_of(1.0) == 6.0 ? 0 | 1
}
`
	tgt := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}
	_, err := New().WithSource("link.oak", source).WithTarget(tgt).EmitExecutable().Get()
	if err == nil {
		t.Fatal("two bodies of the C backend linked natively")
	}
	for _, want := range []string{"link: ", "offset_of", "scale_u32", " stayed with the C backend"} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("refusal lacks %q:\n%s", want, err)
		}
	}
	if internalName(err.Error()) {
		t.Errorf("the refusal shows an internal name:\n%s", err)
	}
	_, err = New().WithSource("link.oak", source).WithTarget(tgt).WithVerifiedProfile().EmitExecutable().Get()
	if err == nil {
		t.Fatal("two bodies of the C backend linked under the verified profile")
	}
	if !strings.Contains(err.Error(), "offset_of") || !strings.Contains(err.Error(), "scale_u32") || internalName(err.Error()) {
		t.Errorf("the verified profile names the two bodies otherwise:\n%s", err)
	}
}

// The optimization report the native lane prints (--opt-report) names a
// function as the report of the model does (optimizationReport).
func TestNativeOptimizationReportNamesAFunctionAsTheProgramDoes(t *testing.T) {
	const source = `pick[T]: (x: T, n: u32): u32 = n * u32(8) + u32(2)

offset_of: (n: u32): u32 = n * u32(4) + u32(2)

main: (): i32 {
  r: u32 = pick(u32(5), u32(4)) + offset_of(u32(2))
  r == u32(44) ? 42 | 1
}
`
	printed, err := os.Create(filepath.Join(t.TempDir(), "report.txt"))
	if err != nil {
		t.Fatal(err)
	}
	saved := os.Stderr
	os.Stderr = printed
	model, checkErr := New().WithSource("report.oak", source).WithTarget(nativeLanes[0]).
		WithNativeBodies().WithNativeAsm().WithVerifyFresh().WithOptReport().Check().Get()
	os.Stderr = saved
	printed.Close()
	if checkErr != nil {
		t.Fatal(checkErr)
	}
	text, err := os.ReadFile(printed.Name())
	if err != nil {
		t.Fatal(err)
	}
	report := string(text)
	t.Logf("%s", report)
	if internalName(report) {
		t.Errorf("the printed report shows an internal name:\n%s", report)
	}
	for _, name := range []string{"pick_u32", "offset_of"} {
		if !strings.Contains(report, name+":") {
			t.Errorf("the printed report has nothing under %s:\n%s", name, report)
		}
		named := false
		for _, remark := range model.Optimizations.Remarks {
			named = named || remark.Function == name
		}
		if !named {
			t.Errorf("the report of the model has nothing under %s", name)
		}
	}
}

// A hand-written unit names its function as the program does, and takes the
// name the compiler has for it at one place, where the unit is paired with
// its declaration (Compilation.stitchAsmUnits): the unit of a function of
// the root called `offset_of` is `0fn_offset_of` from there on, whether the
// declaration has a body, which is its Oak fallback and what the unit is
// verified against, or none.
const handwrittenOffsetUnit = `
offset_of: (ipa: u64) -> u64 = {
  bind x0 = ipa
  and x0, x0, #16383
  ret
}
`

func TestHandwrittenUnitOfAFunctionUnderALayoutQuerysName(t *testing.T) {
	arm64 := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	internal := ast.BuiltinShadowName("offset_of")
	programs := []struct {
		name, declaration string
		fallback          bool
		verdict           string
	}{
		{name: "with_a_body", declaration: "offset_of: (ipa: u64) -> u64 = ipa & u64(16383)", fallback: true, verdict: "asm unit offset_of: proven"},
		{name: "without_a_body", declaration: "offset_of: (ipa: u64) -> u64", verdict: ""},
	}
	for _, program := range programs {
		t.Run(program.name, func(t *testing.T) {
			source := program.declaration + `

main: (): i32 {
  assert(offset_of(u64(16384) * u64(5) + u64(42)) == u64(42))
  42
}
`
			var log []string
			comp := New().WithSource("unit.oak", source).WithAsmUnit("offset.arm64.oakasm", handwrittenOffsetUnit)
			model, err := comp.WithTarget(arm64).WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d != nil {
					log = append(log, d.Source+": "+d.Message)
				}
			}).Check().Get()
			if err != nil {
				t.Fatalf("%v\n%s", err, strings.Join(log, "\n"))
			}
			t.Logf("%s", strings.Join(log, "\n"))
			if len(model.AsmFunctions) != 1 || model.AsmFunctions[0].Name != internal || model.AsmFunctions[0].Fallback != program.fallback {
				t.Fatalf("units: %d, want the one unit %s (fallback %v)", len(model.AsmFunctions), internal, program.fallback)
			}
			joined := strings.Join(log, "\n")
			if program.verdict != "" && !strings.Contains(joined, program.verdict) {
				t.Errorf("the log lacks %q:\n%s", program.verdict, joined)
			}
			if internalName(joined) {
				t.Errorf("the log shows an internal name:\n%s", joined)
			}
			emitted, err := comp.WithTarget(arm64).EmitC().Get()
			if err != nil {
				t.Fatal(err)
			}
			// One symbol, made from the program's spelling of the function,
			// for the unit and for the call in main.
			if !strings.Contains(emitted, "offset_of") || strings.Contains(emitted, "oak_0fn") {
				t.Errorf("the emitted C names the unit otherwise:\n%s", emitted)
			}
			for _, line := range strings.Split(emitted, "\n") {
				if strings.Contains(line, "asm unit") {
					t.Logf("emitted C: %s", line)
				}
			}
			t.Run("runtime", func(t *testing.T) {
				requireArm64Host(t)
				flagSets := [][]string{nil}
				if program.fallback {
					// The Oak body in place of the unit.
					flagSets = append(flagSets, []string{"-DOAK_PORTABLE_INTRINSICS"})
				}
				for _, flags := range flagSets {
					if _, code, abnormal := buildAndRunFrom(t, "unit_"+program.name, comp, flags...); abnormal || code != 42 {
						t.Errorf("flags %v: exit = (%d, abnormal=%v), want 42", flags, code, abnormal)
					}
				}
			})
		})
	}
}

// A hand-written unit calls a function by the name the program gave it,
// and the call reaches the function the compiler has under another name:
// the two spellings have one symbol.
func TestHandwrittenUnitCallsAFunctionUnderALayoutQuerysName(t *testing.T) {
	const source = `frame_of: (ipa: u64) -> u64

offset_of: (ipa: u64): u64 = ipa & u64(16383)

main: (): i32 {
  assert(frame_of(u64(16384) * u64(5) + u64(42)) == u64(42))
  42
}
`
	const unit = `
frame_of: (ipa: u64) -> u64 = {
  bind x0 = ipa
  clobber x29, x30
  frame 16
  stp x29, x30, [sp, #-16]!
  bl offset_of
  ldp x29, x30, [sp], #16
  ret
}
`
	comp := New().WithSource("call.oak", source).WithAsmUnit("frame.arm64.oakasm", unit)
	model, err := comp.WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if len(model.AsmFunctions) != 1 || model.AsmFunctions[0].Name != "frame_of" {
		t.Fatalf("units: %d, want the one unit frame_of", len(model.AsmFunctions))
	}
	requireArm64Host(t)
	if _, code, abnormal := buildAndRunFrom(t, "unit_call", comp); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// No hand-written unit names an instance of a generic function. The units
// are paired with the declarations of the program before it is checked,
// and an instance is made by the checker: a unit under the spelling of an
// instance, or under the name of its template, has no declaration, and a
// call to that spelling has no function, as before the instances had names
// of their own. Each is a diagnostic of the stitcher.
func TestHandwrittenUnitCannotNameAnInstance(t *testing.T) {
	const source = `pick[T]: (x: T, n: u32): u32 = n + u32(1)

helper: (n: u32) -> u32

main: (): i32 {
  pick(u32(5), u32(40)) + helper(u32(0)) == u32(42) ? 42 | 1
}
`
	const helper = `
helper: (n: u32) -> u32 = {
  bind w0 = n
  add w0, w0, #1
  ret
}
`
	units := []struct {
		name, unit, refusal string
	}{
		{name: "the_spelling_of_an_instance", refusal: "asm function pick_u32 has no Oak declaration", unit: `
pick_u32: (x: u32, n: u32) -> u32 = {
  bind w0 = x
  bind w1 = n
  add w0, w1, #1
  ret
}
`},
		{name: "the_name_of_the_template", refusal: "asm function pick has no Oak declaration", unit: `
pick: (x: u32, n: u32) -> u32 = {
  bind w0 = x
  bind w1 = n
  add w0, w1, #1
  ret
}
`},
		{name: "a_call_to_the_spelling_of_an_instance", refusal: "bl target pick_u32 is not an Oak-visible function", unit: `
helper: (n: u32) -> u32 = {
  bind w0 = n
  clobber x1, x29, x30
  frame 16
  stp x29, x30, [sp, #-16]!
  mov w1, #0
  bl pick_u32
  ldp x29, x30, [sp], #16
  ret
}
`},
	}
	arm64 := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	if _, err := New().WithSource("instance.oak", source).WithAsmUnit("helper.arm64.oakasm", helper).WithTarget(arm64).Check().Get(); err != nil {
		t.Fatalf("the program with a unit for helper alone: %v", err)
	}
	for _, unit := range units {
		t.Run(unit.name, func(t *testing.T) {
			comp := New().WithSource("instance.oak", source).WithTarget(arm64)
			if !strings.Contains(unit.unit, "helper:") {
				comp = comp.WithAsmUnit("helper.arm64.oakasm", helper)
			}
			_, err := comp.WithAsmUnit("named.arm64.oakasm", unit.unit).Check().Get()
			if err == nil || !strings.Contains(err.Error(), unit.refusal) {
				t.Fatalf("want a refusal with %q, got %v", unit.refusal, err)
			}
		})
	}
}

// The name of a unit stands in a comment and in a string of the emitted C
// as the compiler has it (asm.EmitC writes `/* asm unit: <name> ... */`
// and `#error "asm unit <name> requires ..."`), so it holds nothing that
// ends a comment or a string: no `*/`, no quote, no backslash and no line
// break. The longest names are an instance's, whose spelling is made of
// its type arguments: an instance of a generic type applied to another, a
// refinement's instance, a type of another package, and, inside an
// instance of a generic type, the arguments that have no name of their
// own: a function type and an array with its length. Each of those stands
// in the name as an identifier fragment
// (typechecker.Instantiation.MangledName) or, where a declaration owns
// that spelling, as its own text, `[4]u8` and `(u8,u16)->u32`, escaped to
// letters, digits and underscores (modules.Specialization). A function
// type or an array is no argument of a generic function by itself: it has
// no name, and the call is refused. The text of a span has the one `*` a
// type is written with, `[*]u8`, and is escaped like the others; the
// program has none, because a value that holds a span or a view inside a
// sum is not one it may keep or pass on (OAK-B0109), so the escape is
// held on the text itself.
func TestAUnitsNameIsSafeInACommentAndAString(t *testing.T) {
	module := writeModule(t, map[string]string{
		"oak.mod": "module example.com/names\noak 0.1.0\n",
		"shapes/shapes.oak": `package shapes

pub Box[A]: type = struct { a: A }

pub boxed: (v: u8): Box[u8] {
  b: Box[u8]
  b.a = v
  b
}
`,
		"main.oak": `package main

import("example.com/names/shapes")

Opt[T]: type = Some: T | None
Box[A]: type = struct { a: A }
Below[N: u32]: type = u32 where value < N

// each owns the customary symbol of an instance of Opt, which takes the
// escaped one: of [4]u8 and of (u8, u16) -> u32
Opt_arr_u8_4: type = struct { taken: u8 }
Opt_fn_u8_u16_to_u32: type = struct { taken: u8 }

keep[T]: (x: T, n: u32): u32 = n

λ[T]: (x: T, n: u32): u32 = n

main: (): i32 = {
  inner: Box[u8]
  inner.a = u8(1)
  nested: Box[Box[u8]]
  nested.a = inner
  function: Opt[(u32) -> u32] = .None
  array: Opt[[4]u8] = .None
  refined: Below[10] = Below[10](u32(5))
  refinement: Opt[Below[10]] = .None
  foreign: shapes.Box[u8] = shapes.boxed(u8(10))
  imported: Opt[shapes.Box[u8]] = .None
  deep: Opt[Box[Opt[Below[10]]]] = .None
  two: Opt[(u8, u16) -> u32] = .None
  free: Opt[[8]u16] = .None
  owner: Opt_arr_u8_4
  owner.taken = u8(0)
  escaped: u32 = keep(two, u32(0)) + keep(free, u32(0))
  total: u32 = keep(nested, u32(1)) + keep(function, u32(2)) + keep(array, u32(3)) + keep(refined, u32(4)) + keep(refinement, u32(5)) + keep(foreign, u32(6)) + keep(imported, u32(7)) + keep(deep, u32(8)) + λ(u8(0), u32(6)) + u32(owner.taken) + escaped
  total == u32(42) ? 42 | 1
}
`,
	})
	unsafe := func(name string) string {
		switch {
		case strings.Contains(name, "*/"):
			return "the end of a comment"
		case strings.ContainsAny(name, "\"\\"):
			return "a quote or a backslash"
		case strings.ContainsAny(name, "\n\r"):
			return "a line break"
		}
		return ""
	}
	for _, lane := range nativeLanes {
		t.Run(lane.Arch, func(t *testing.T) {
			comp := New().WithPackageDir(module).WithTarget(lane).WithNativeBodies().WithNativeAsm()
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			instances := 0
			names := map[string]bool{}
			for _, fn := range model.TypeChecker.InstantiatedFunctions() {
				names[fn.Name.Value] = true
				instances++
			}
			for _, fn := range model.AsmFunctions {
				names[fn.Name] = true
			}
			if instances < 11 {
				t.Errorf("%d instances, want the eleven of keep and λ", instances)
			}
			for name := range names {
				t.Logf("%s", name)
				if what := unsafe(name); what != "" {
					t.Errorf("the name %q holds %s", name, what)
				}
			}
			// And in the emitted C each unit's comment is one comment.
			emitted, err := comp.EmitC().Get()
			if err != nil {
				t.Fatal(err)
			}
			for _, fn := range model.AsmFunctions {
				found := false
				for _, line := range strings.Split(emitted, "\n") {
					if rest, isUnit := strings.CutPrefix(line, "/* asm unit: "+fn.Name); isUnit && (strings.HasPrefix(rest, " ") || strings.HasPrefix(rest, "*")) {
						found = true
						if strings.Count(line, "*/") != 1 || !strings.HasSuffix(line, "*/") {
							t.Errorf("the comment of %s is not one comment: %s", fn.Name, line)
						}
					}
				}
				if !found {
					t.Errorf("the emitted C has no comment for the unit %s", fn.Name)
				}
			}
		})
	}
	// The escaped spelling of each text a type argument without a name has
	// is letters, digits and underscores.
	for _, text := range []string{"[4]u8", "[]u8", "[*]u8", "[*][*]u8", "(u8,u16)->u32", "()->()"} {
		spelling := modules.Specialization("keep", []string{text})
		for _, r := range spelling {
			if !(r == '_' || (r >= '0' && r <= '9') || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z')) {
				t.Errorf("the spelling of an instance at %s holds %q: %s", text, r, spelling)
			}
		}
	}
	// An argument without a name is no argument of a generic function.
	for what, value := range map[string]string{
		"a function type": "f: (u32) -> u32 = same\n  keep(f, u32(42))",
		"an array type":   "a: [4]u8\n  keep(a, u32(42))",
	} {
		source := "keep[T]: (x: T, n: u32): u32 = n\n\nsame: (v: u32): u32 = v\n\nmain: (): i32 {\n  " + value + " == u32(42) ? 42 | 1\n}\n"
		_, err := New().WithSource("unnamed.oak", source).Check().Get()
		if err == nil || !strings.Contains(err.Error(), "has no name") {
			t.Errorf("%s as the argument of a generic function: want a refusal that says it has no name, got %v", what, err)
		}
	}
}
