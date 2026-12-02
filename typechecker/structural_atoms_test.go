package typechecker

import (
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
)

// An array, a view, a span and a function type have no name, and the
// argument of a generic type that is one is identified by its spelling
// (docs/spec/20-types.md section 11.2). The spelling reads back as the
// type syntax a backend substitutes and as the fragment the instance's
// customary symbol holds.
func TestStructuralAtomReadsBackAsTheType(t *testing.T) {
	for atom, want := range map[string]struct{ syntax, fragment string }{
		"[4]u8":                 {"[4]u8", "arr_u8_4"},
		"[0]u8":                 {"[0]u8", "arr_u8_0"},
		"[]u8":                  {"[]u8", "view_u8"},
		"[*]u8":                 {"[*]u8", "span_u8"},
		"[2][4]u8":              {"[2][4]u8", "arr_arr_u8_4_2"},
		"[][*]Point":            {"[][*]Point", "view_span_Point"},
		"[2]Opt_u8":             {"[2]Opt_u8", "arr_Opt_u8_2"},
		"(u8)->u8":              {"(u8) -> u8", "fn_u8_to_u8"},
		"(u8,u16)->u32":         {"(u8, u16) -> u32", "fn_u8_u16_to_u32"},
		"()->()":                {"() -> ()", "fn_to_unit"},
		"(u8)->never":           {"(u8) -> never", "fn_u8_to_never"},
		"((u8)->u8,[]R)->[2]u8": {"((u8) -> u8, []R) -> [2]u8", "fn_fn_u8_to_u8_view_R_to_arr_u8_2"},
		"(u8)->(u16)->u32":      {"(u8) -> ((u16) -> u32)", "fn_u8_to_fn_u16_to_u32"},
		"[2](u8)->u8":           {"[2](u8) -> u8", "arr_fn_u8_to_u8_2"},
		// The symbol of an instance and a package-qualified name are names.
		"[4]__oak_spec__Opt__u8__":  {"[4]__oak_spec__Opt__u8__", "arr___oak_spec__Opt__u8___4"},
		"(std_soption__Option)->()": {"(std_soption__Option) -> ()", "fn_std_soption__Option_to_unit"},
	} {
		t.Run(atom, func(t *testing.T) {
			syntax, structural := StructuralAtomSyntax(atom)
			if !structural {
				t.Fatalf("%s is not read as a type", atom)
			}
			if got := syntax.String(); got != want.syntax {
				t.Errorf("%s reads back as %s, want %s", atom, got, want.syntax)
			}
			// The syntax is the parser's: it prints as the source does.
			if parsed := sourceTypeForFidelity(t, want.syntax); parsed.String() != want.syntax {
				t.Errorf("the source %s parses as %s", want.syntax, parsed)
			}
			if fragment, _ := structuralAtomFragment(atom); fragment != want.fragment {
				t.Errorf("%s has the fragment %s, want %s", atom, fragment, want.fragment)
			}
			if got := (Instantiation{ADT: "Opt", Args: []string{"u8", atom}}).MangledName(); got != "Opt_u8_"+want.fragment {
				t.Errorf("Opt at u8 and %s is %s, want Opt_u8_%s", atom, got, want.fragment)
			}
		})
	}
}

// A name and a constant are not spellings of a type that has no name, and
// neither is text the grammar does not derive: a backend spells each as it
// always has, an identifier or an integer literal.
func TestStructuralAtomIsNotAName(t *testing.T) {
	for _, atom := range []string{
		"", "u8", "Point", "4", "-1", "arr_u8_4", "Opt_u8", "__oak_spec__Opt__u_u8__",
		"[4", "[4]", "[x]u8", "[-1]u8", "[04]u8", "[4]u8]", "[4]u8,u8", "[4][",
		"(", "(u8", "(u8)", "(u8)->", "(u8,)->u8", "(,u8)->u8", "(u8)u8", "()", "()->", "(u8)->u8)",
	} {
		if syntax, structural := StructuralAtomSyntax(atom); structural {
			t.Errorf("%q is read as the type %s", atom, syntax)
		}
		if got := (Instantiation{ADT: "Opt", Args: []string{atom}}).MangledName(); got != "Opt_"+atom {
			t.Errorf("Opt at %q is %s, want the atom as it is", atom, got)
		}
	}
}

// instanceSymbols are the symbols of the recorded instances of template.
func instanceSymbols(tc *TypeChecker, template string) []string {
	var symbols []string
	for _, inst := range tc.ADTInstantiations() {
		if inst.ADT == template {
			symbols = append(symbols, inst.MangledName())
		}
	}
	return symbols
}

// resultSyntax is the result type function name declares, as written.
func resultSyntax(t *testing.T, program *ast.Program, name string) ast.Expression {
	t.Helper()
	for _, stmt := range program.Statements {
		if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.Name != nil && fn.Name.Value == name {
			return fn.ReturnType
		}
	}
	t.Fatalf("no function %s", name)
	return nil
}

// An instance at an argument that has no name is recorded with a symbol,
// the checker resolves its constructor to it, and the annotation that
// writes the application names the same symbol, which is how a backend
// finds the type of a binding (ADTApplicationName).
func TestInstanceAtAnUnnamedArgumentHasASymbol(t *testing.T) {
	const source = `
Opt[T]: type = Some: T | None
Box[T]: type = struct { v: T, n: u8 }
Pair[A, B]: type = struct { a: A, b: B }
R: type = struct { a: u8 }

of_array: (x: u8): Opt[[4]u8] = .Some([4]u8{ x, x, x, x })
of_nested: (x: u8): Opt[[2][2]u8] = .None
of_records: (x: u8): Opt[[2]R] = .None
of_view: (v: []u8): Opt[[]u8] = .Some(v)
of_span: (s: [*]u16): Opt[[*]u16] = .Some(s)
of_function: (f: (u8, u16) -> u32): Opt[(u8, u16) -> u32] = .Some(f)
of_procedure: (f: () -> ()): Opt[() -> ()] = .Some(f)
of_instance: (x: u8): Opt[Opt[[2]u8]] = .Some(.None)
boxed: (x: u8): Box[[2]u8] = Box { v: [2]u8{ x, x }, n: x }
both: (x: u8, f: (u8) -> u8): Pair[[2]u8, (u8) -> u8] = Pair { a: [2]u8{ x, x }, b: f }
held: (x: u8): Opt[Box[[2]u8]] = .Some(boxed(x))
`
	program := parseProgram(source)
	tc := setupTypeChecker(source)
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}
	for name, want := range map[string]string{
		"of_array":     "Opt_arr_u8_4",
		"of_nested":    "Opt_arr_arr_u8_2_2",
		"of_records":   "Opt_arr_R_2",
		"of_view":      "Opt_view_u8",
		"of_span":      "Opt_span_u16",
		"of_function":  "Opt_fn_u8_u16_to_u32",
		"of_procedure": "Opt_fn_to_unit",
		"of_instance":  "Opt_Opt_arr_u8_2",
		"boxed":        "Box_arr_u8_2",
		"both":         "Pair_arr_u8_2_fn_u8_to_u8",
		"held":         "Opt_Box_arr_u8_2",
	} {
		symbol, recorded := tc.ADTApplicationName(resultSyntax(t, program, name))
		if !recorded || symbol != want {
			t.Errorf("%s: the annotation names %q (recorded %v), want %s", name, symbol, recorded, want)
		}
	}
	// Opt[[2]u8] is recorded with the instance that holds it.
	for _, want := range []string{"Opt_arr_u8_4", "Opt_arr_u8_2", "Opt_Opt_arr_u8_2", "Opt_fn_to_unit"} {
		if !slices.Contains(instanceSymbols(tc, "Opt"), want) {
			t.Errorf("no instance %s among %v", want, instanceSymbols(tc, "Opt"))
		}
	}
	// A record instance is the nominal record of that name, with the
	// argument as the type of its field.
	record, isRecord := resultOf(t, tc, "boxed").(*RecordType)
	if !isRecord || record.Name != "Box_arr_u8_2" {
		t.Fatalf("boxed returns %v, want the record Box_arr_u8_2", resultOf(t, tc, "boxed"))
	}
	if field, isArray := record.Fields["v"].(*ArrayType); !isArray || field.Length != 2 || field.IsSlice || field.IsSpan {
		t.Errorf("Box[[2]u8].v is %v, want [2]u8", record.Fields["v"])
	}
	// The constructor of an instance is resolved to its symbol.
	for _, stmt := range program.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || fn.Name == nil || fn.Name.Value != "of_array" {
			continue
		}
		symbol, declaration, ok := tc.VariantNames(variantExpressionIn(fn.Body))
		if !ok || symbol != "Opt_arr_u8_4" || declaration != "Opt" {
			t.Errorf("the constructor in of_array is %q of %q (%v), want Opt_arr_u8_4 of Opt", symbol, declaration, ok)
		}
	}
}

// The spelling of an argument is not a name a program can declare, so an
// instance at [2]u8 and an instance at a record the program names like the
// fragment are two instances. The first takes the customary symbol and the
// second the escaped one, which prints as its application.
func TestUnnamedArgumentIsNotADeclarationOfThatSpelling(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		// customary and escaped are the applications behind each symbol.
		customary, escaped string
	}{
		{
			name: "the array first",
			source: `
Opt[T]: type = Some: T | None
arr_u8_2: type = struct { v: u8 }
a: (x: u8): Opt[[2]u8] = .None
b: (x: u8): Opt[arr_u8_2] = .None
`,
			customary: "a", escaped: "b",
		},
		{
			name: "the record first",
			source: `
Opt[T]: type = Some: T | None
arr_u8_2: type = struct { v: u8 }
b: (x: u8): Opt[arr_u8_2] = .None
a: (x: u8): Opt[[2]u8] = .None
`,
			customary: "b", escaped: "a",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			program := parseProgram(tc.source)
			checker := setupTypeChecker(tc.source)
			checker.CheckProgram(program)
			if errs := checker.Errors(); len(errs) != 0 {
				t.Fatalf("check: %v", errs)
			}
			customary, ok := checker.ADTApplicationName(resultSyntax(t, program, tc.customary))
			if !ok || customary != "Opt_arr_u8_2" {
				t.Errorf("%s is %q (%v), want the customary symbol Opt_arr_u8_2", tc.customary, customary, ok)
			}
			escaped, ok := checker.ADTApplicationName(resultSyntax(t, program, tc.escaped))
			if !ok || escaped == customary || !modules.Reserved(escaped) {
				t.Fatalf("%s is %q (%v), want a symbol of its own that no program can spell", tc.escaped, escaped, ok)
			}
			want := map[string]string{"a": "Opt[[2]u8]", "b": "Opt[arr_u8_2]"}[tc.escaped]
			if got := modules.DemangleText(escaped); got != want {
				t.Errorf("%s prints as %s, want %s", escaped, got, want)
			}
		})
	}
	// A declaration that owns the customary symbol leaves the instance the
	// escaped one, as it does for an instance at a named argument.
	const owned = `
Opt[T]: type = Some: T | None
Opt_arr_u8_2: type = struct { v: u8 }
a: (x: u8): Opt[[2]u8] = .None
`
	program := parseProgram(owned)
	checker := setupTypeChecker(owned)
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}
	symbol, ok := checker.ADTApplicationName(resultSyntax(t, program, "a"))
	if !ok || symbol == "Opt_arr_u8_2" || modules.DemangleText(symbol) != "Opt[[2]u8]" {
		t.Errorf("Opt[[2]u8] beside a declared Opt_arr_u8_2 is %q (%v), want an escaped symbol that prints as Opt[[2]u8]", symbol, ok)
	}
}

// The alignment fact of a view is not part of the instance: one symbol and
// one representation for Opt[[align 64]f32] and Opt[[]f32]. The payload
// the instance keeps claims no alignment, a use whose argument carries the
// fact still reads it, and the two sums stay two types: neither flows into
// the other.
func TestAlignmentFactIsNotPartOfAnInstance(t *testing.T) {
	for _, order := range []struct{ name, first, second string }{
		{"aligned first", "aligned", "plain"},
		{"plain first", "plain", "aligned"},
	} {
		t.Run(order.name, func(t *testing.T) {
			functions := map[string]string{
				"aligned": "aligned: (o: Opt[[align 64]f32], d: [align 64]f32): [align 64]f32 = o ? | .Some(v) => v | .None => d",
				"plain":   "plain: (o: Opt[[]f32], d: []f32): []f32 = o ? | .Some(v) => v | .None => d",
			}
			source := "Opt[T]: type = Some: T | None\nBox[T]: type = struct { v: T }\n" +
				functions[order.first] + "\n" + functions[order.second] + "\n" +
				"boxed: (b: Box[[align 64]f32]): []f32 = b.v\n"
			program := parseProgram(source)
			checker := setupTypeChecker(source)
			checker.CheckProgram(program)
			if errs := checker.Errors(); len(errs) != 0 {
				t.Fatalf("check: %v", errs)
			}
			if symbols := instanceSymbols(checker, "Opt"); !slices.Equal(symbols, []string{"Opt_view_f32"}) {
				t.Errorf("the instances of Opt are %v, want the one Opt_view_f32", symbols)
			}
			kept, isView := checker.sums.payloads["Opt_view_f32"]["Some"].(*ArrayType)
			if !isView || kept.Align != 0 {
				t.Errorf("the instance keeps the payload %v, want []f32 with no alignment fact", checker.sums.payloads["Opt_view_f32"]["Some"])
			}
			record, isRecord := checker.recordInstantiationCache["Box_view_f32"]
			if !isRecord {
				t.Fatalf("no record instance Box_view_f32")
			}
			if field, isView := record.Fields["v"].(*ArrayType); !isView || field.Align != 0 {
				t.Errorf("Box[[align 64]f32].v is %v, want []f32 with no alignment fact", record.Fields["v"])
			}
		})
	}
	// With no fact on the argument a use reads no fact: the plain payload
	// does not stand where 64 is required. And one symbol is not one type:
	// a sum at the plain view is no sum at the aligned one, nor the other
	// way about.
	for name, source := range map[string]string{
		"a plain payload read as aligned": "plain: (o: Opt[[]f32], d: [align 64]f32): [align 64]f32 = o ? | .Some(v) => v | .None => d",
		"a plain sum as an aligned one":   "strengthen: (o: Opt[[]f32]): Opt[[align 64]f32] = o",
		"an aligned sum as a plain one":   "weaken: (o: Opt[[align 64]f32]): Opt[[]f32] = o",
	} {
		source = "Opt[T]: type = Some: T | None\n" + source + "\n"
		checker := setupTypeChecker(source)
		checker.CheckProgram(parseProgram(source))
		if len(checker.Errors()) == 0 {
			t.Errorf("%s was accepted", name)
		}
	}
}

// What a generic function takes is not changed: its own type parameter
// bound to an array is the limit it was (OAK-T1007,
// docs/spec/20-types.md section 11.2), and an instance of a generic type
// is a named argument whatever it holds.
func TestGenericFunctionAtAnUnnamedArgumentStaysRefused(t *testing.T) {
	const direct = `
keep[T]: (x: T): T = x
main: (): i32 {
  xs: [2]u8 = [2]u8{ 1, 2 }
  ys: [2]u8 = keep(xs)
  i32(ys[0])
}
`
	checker := setupTypeChecker(direct)
	checker.CheckProgram(parseProgram(direct))
	if errs := checker.Errors(); len(errs) != 1 {
		t.Errorf("keep at [2]u8: got %v, want the one refusal of an argument with no name", errs)
	}
	for _, d := range checker.Diagnostics() {
		if d.Code != CodeNotSpecialized || !strings.Contains(d.Title, "[2]u8") {
			t.Errorf("keep at [2]u8: got %s %q, want %s naming the argument", d.Code, d.Title, CodeNotSpecialized)
		}
	}
	const instance = `
Opt[T]: type = Some: T | None
keep[T]: (x: T): T = x
main: (): i32 {
  o: Opt[[2]u8] = .Some([2]u8{ 42, 2 })
  k: Opt[[2]u8] = keep(o)
  k ? | .Some(xs) => i32(xs[0]) | .None => 0
}
`
	checker = setupTypeChecker(instance)
	checker.CheckProgram(parseProgram(instance))
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("keep at Opt[[2]u8]: %v", errs)
	}
	specialized := false
	for _, fn := range checker.InstantiatedFunctions() {
		if fn.Name != nil && fn.Name.Value == ast.InstanceName("keep_Opt_arr_u8_2") {
			specialized = true
			if got := fn.Parameters[0].Type.String(); got != "Opt[[2]u8]" {
				t.Errorf("the parameter of keep_Opt_arr_u8_2 is %s, want Opt[[2]u8]", got)
			}
		}
	}
	if !specialized {
		t.Errorf("no specialization keep_Opt_arr_u8_2")
	}
}

// Two instances keep the limit a generic function had at them
// (OAK-T1007, docs/spec/20-types.md section 11.2), and each is refused
// for what it is. An instance whose view states an alignment has the
// symbol of the instance that states none, so a specialization named by it
// would take its parameter without the fact: before this was reported as
// a mismatch between the two sums, which reads as a mistake of the call.
// An instance at a record shape has no symbol, and the array beside the
// shape is not what is in the way.
func TestGenericFunctionAtAnInstanceWithNoNameOfItsOwn(t *testing.T) {
	for _, program := range []struct {
		name, kind string
		compiled   bool
		source     string
	}{
		{"view that states an alignment", "a type applied to a view that states an alignment has no name", true, `
Opt[T]: type = Some: T | None
keep[T]: (x: T): T = x
strong[R]: (src: View[f32, R]): Opt[[align 64]f32] = .None
pick: (data: []f32): u32 {
  a: Opt[[align 64]f32] = strong(data)
  b: Opt[[align 64]f32] = keep(a)
  b ? | .Some(v) => len(v) | .None => u32(42)
}
`},
		{"record shape beside an array", "a type applied to a record shape that no declaration names has no name", false, `
Pair[A, B]: type = Both: A | Other: B
keep[T]: (x: T): T = x
main: (): i32 {
  p: Pair[[2]u8, { a: u8 }] = .Both([2]u8{ 42, 2 })
  q: Pair[[2]u8, { a: u8 }] = keep(p)
  q ? | .Both(xs) => i32(xs[0]) | .Other(r) => i32(r.a)
}
`},
	} {
		t.Run(program.name, func(t *testing.T) {
			checker := setupTypeChecker(program.source)
			checker.SetCompiledLaneChecks(program.compiled)
			checker.CheckProgram(parseProgram(program.source))
			diagnostics := checker.Diagnostics()
			if len(diagnostics) != 1 || diagnostics[0].Code != CodeNotSpecialized || !strings.Contains(diagnostics[0].Title, program.kind) {
				t.Errorf("got %v, want one %s saying %q", checker.Errors(), CodeNotSpecialized, program.kind)
			}
		})
	}
}
