package compiler

import (
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/calleebinding"
	"github.com/SCKelemen/oak/typechecker"
)

// The names a stage behind the checker knows a builtin by, each declared
// by a program in every way a name is called, with a body that does what
// the builtin does not (docs/spec/83-modules.md section 3.4, library
// request D76).
//
// The rows of internal/calleebinding call a name where the program
// declares something under it, and their declared function differs from
// the builtin in its value. These rows add the ways a member is called
// through a dot, and the ways a declared function can differ that only a
// stage behind the checker sees: a trap, an effect the caller forbids, an
// allocation it forbids, a borrow of storage that is lent.

// kindNames are the names the stages outside the emitters compare a callee
// with (the list of library request D76), a few of each family whose
// names are made by a grammar, and the names the lowering and the
// interpreter have for calls of their own.
var kindNames = []string{
	"view", "span", "subslice", "view_as", "span_as", "len", "str_bytes", "str_from_utf8", "is_valid_utf8",
	"assert", "assert_eq", "assert_ne", "static_assert", "volatile_zero", "address_of", "test_launch",
	"lane", "barrier", "simd_shuffle_xor", "size_of", "align_of", "offset_of",
	"core_index", "core_slice", "text_literal", "get", "try_slice",
	"u8", "u64", "i16", "int", "uint", "uptr", "byte", "f32", "string",
	"u8_trunc_u32", "u8_checked_u32", "u32_bits_i32", "u32_checked_add", "u32_saturating_add",
	"atomic_load_relaxed", "atomic_fence_seq_cst", "min", "abs", "sqrt", "is_nan",
}

// kindVariant is a way the declared function differs from the builtin of
// its name: what it takes, what its body is, the argument of the call,
// what stands before the call in the function that makes it and what the
// function's value is, the clause the function that makes the call
// carries, and the declarations of the package the body needs.
type kindVariant struct {
	name, what                     string
	params, ptypes, body, argument string
	// literal is the argument where the call is by the name alone: a
	// literal, which the constructor of a primitive type takes too. A
	// method's argument is not typed by its parameter, so a dotted call
	// passes argument, a local of the parameter's type.
	literal        string
	setup          []string
	result, clause string
	prelude        []string
	// borrows and traps name the builtins the variant's own text calls: a
	// row whose name is one of them would call the row's declaration
	// there, and is left out.
	uses []string
}

var kindVariants = []kindVariant{
	{name: "value", what: "another value",
		params: "v: u32", ptypes: "u32", body: "{\n  12\n}", argument: "a", literal: "5", setup: []string{"a: u32 = 5"}, result: "CALL"},
	{name: "trap", what: "a trap",
		params: "v: u32", ptypes: "u32", body: "{\n  t: [2]u32 = [12, 12]\n  t[v]\n}", argument: "a", literal: "5", setup: []string{"a: u32 = 5"}, result: "CALL"},
	{name: "effect", what: "an effect the caller forbids",
		params: "v: u32", ptypes: "u32", body: "{\n  u32_bits_i32(i32(sys(c.Int(i32_bits_u32(v))))) + 7\n}", argument: "a", literal: "5", setup: []string{"a: u32 = 5"}, result: "CALL",
		clause: " forbids { Os.Syscall }", prelude: []string{`sys: (n: c.Int): c.Int effects { Os.Syscall } = c.extern("abs")`},
		uses: []string{"u32_bits_i32", "i32_bits_u32", "i32"}},
	{name: "allocation", what: "an allocation the caller forbids",
		params: "v: u32", ptypes: "u32", body: "{\n  u32_bits_i32(i32(sys(c.Int(i32_bits_u32(v))))) + 7\n}", argument: "a", literal: "5", setup: []string{"a: u32 = 5"}, result: "CALL",
		clause: " forbids { Memory.Allocate }", prelude: []string{`sys: (n: c.Int): c.Int effects { Memory.Allocate } = c.extern("abs")`},
		uses: []string{"u32_bits_i32", "i32_bits_u32", "i32"}},
	{name: "borrow", what: "a write through a span of storage that is lent",
		params: "s: [*]u32", ptypes: "[*]u32", body: "{\n  s[0] = 9\n  12\n}", argument: "span(&buf)",
		setup: []string{"buf: [2]u32 = [1, 2]", "w: []u32 = view(&buf)", "n: u32 = CALL"}, result: "n + w[0] - 9",
		uses: []string{"view", "span"}},
}

// kindOfDeclaration is a way a program declares a name that is called:
// the eight of the list of library request D76, the field in the two
// forms a call reaches it by, and the function an operator is bound to,
// which the operator calls.
type kindOfDeclaration struct {
	name, what string
	// dotted says the call names the declaration after a dot, where no
	// builtin is named: such a row is the declaration's. The call an
	// operator stands for names no builtin either.
	dotted bool
	// integers says the declared function takes and gives integers only:
	// the variant whose parameter is a span is not written for it.
	integers bool
	// render writes the declarations of the package, the statements
	// before the call in the function that makes it, and the call, for
	// the declared name, the called name and a variant.
	render func(declared, called string, v kindVariant) (top, before []string, call string, wrapped bool)
}

// named is the argument of a call by the name alone.
func (v kindVariant) named() string {
	if v.literal != "" {
		return v.literal
	}
	return v.argument
}

func kindFunction(name string, v kindVariant) string {
	return name + ": (" + v.params + "): u32 " + v.body
}

var kindsOfDeclaration = []kindOfDeclaration{
	{name: "package-function", what: "a function of the package",
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			return []string{kindFunction(declared, v)}, nil, called + "(" + v.named() + ")", false
		}},
	{name: "body-function", what: "a function of a body",
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			return nil, []string{kindFunction(declared, v)}, called + "(" + v.named() + ")", false
		}},
	{name: "method", what: "a method", dotted: true,
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			return []string{"Receiver: type = Near | Far", "fn (m: Receiver) " + declared + "(" + v.params + ") -> u32 " + v.body},
				[]string{"m: Receiver = .Near"}, "m." + called + "(" + v.argument + ")", false
		}},
	{name: "local-of-function-type", what: "a local of function type",
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			return []string{kindFunction("other", v)}, []string{declared + ": (" + v.ptypes + ") -> u32 = other"}, called + "(" + v.named() + ")", false
		}},
	{name: "parameter-of-function-type", what: "a parameter of function type",
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			return []string{kindFunction("other", v)}, nil, called + "(" + v.named() + ")", true
		}},
	{name: "field-called-through-the-record", what: "a field of function type called through the record", dotted: true,
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			return []string{kindFunction("other", v), "Record: type = struct { " + declared + ": (" + v.ptypes + ") -> u32 }"},
				[]string{"r: Record = Record { " + declared + ": other }"}, "r." + called + "(" + v.argument + ")", false
		}},
	{name: "field-bound-and-called", what: "a field of function type bound to a local and called", dotted: true,
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			return []string{kindFunction("other", v), "Record: type = struct { " + declared + ": (" + v.ptypes + ") -> u32 }"},
				[]string{"r: Record = Record { " + declared + ": other }", "g: (" + v.ptypes + ") -> u32 = r." + called}, "g(" + v.argument + ")", false
		}},
	{name: "member-of-a-module", what: "a member of an imported package", dotted: true,
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			inside := append(append([]string{}, v.prelude...), "pub "+kindFunction(declared, v))
			return []string{"module pkg {\n" + indentLines(inside) + "}"}, nil, "pkg." + called + "(" + v.argument + ")", false
		}},
	// The function an operator is bound to is called where the operator
	// stands (docs/spec/10-syntax.md section 14). The compiler writes that
	// call behind the checker, under the function's name: a name the
	// program keeps where the checker lets a declaration take a builtin's
	// (`operator(+) min`), and the internal spelling elsewhere.
	{name: "operator", what: "a function an operator is bound to, called by the operator", dotted: true, integers: true,
		render: func(declared, called string, v kindVariant) ([]string, []string, string, bool) {
			return []string{kindFunction("other", v), "Vec: type = struct { x: u32 }",
					"operator(+) " + declared + ": (l: Vec, r: Vec): Vec = Vec { x: other(r.x) }"},
				nil, "(Vec { x: 0 } + Vec { x: " + v.argument + " }).x", false
		}},
}

func indentLines(lines []string) string {
	var out strings.Builder
	for _, line := range lines {
		for _, part := range strings.Split(line, "\n") {
			out.WriteString("  " + part + "\n")
		}
	}
	return out.String()
}

// kindProgram writes a row: the declaration under declared and the call
// through called. row() is the call's value, 12 where the declared
// function ran to its end, and main returns 42 for it.
func kindProgram(kind kindOfDeclaration, v kindVariant, declared, called string) string {
	top, before, call, wrapped := kind.render(declared, called, v)
	var lines []string
	if kind.name != "member-of-a-module" {
		lines = append(lines, v.prelude...)
	}
	lines = append(lines, top...)
	body := append([]string{}, before...)
	for _, line := range v.setup {
		body = append(body, strings.ReplaceAll(line, "CALL", call))
	}
	body = append(body, strings.ReplaceAll(v.result, "CALL", call))
	if wrapped {
		// The call stands in a function with the parameter, which the row
		// calls with the declared function.
		lines = append(lines,
			"inner: ("+declared+": ("+v.ptypes+") -> u32): u32"+v.clause+" {\n"+indentLines(body)+"}",
			"row: (): u32 = inner(other)")
	} else {
		lines = append(lines, "row: (): u32"+v.clause+" {\n"+indentLines(body)+"}")
	}
	lines = append(lines, "main: (): i32 = row() == 12 ? 42 | 7")
	return strings.Join(lines, "\n\n") + "\n"
}

// A declaration under a builtin's name is read by every stage as the same
// declaration under a name of its own (docs/spec/83-modules.md section
// 3.4, library request D76).
//
// A row is a name a stage knows a builtin by, a way a program declares a
// name that is called, and a way the declared function differs from the
// builtin: in its value, by a trap, by an effect or an allocation that
// the function making the call forbids, by a write through a span of
// storage that is lent. Its twin is the same program with the name
// spelled another way. The rule is that of
// TestAStageReadsACallAsTheCheckerBoundIt: `oak vet` says the same of the
// two, records the same, the interpreter gives the two the same, and the
// program's functions are the same C up to the twin's name. So an effect
// the twin is refused for is charged to the row, a borrow the twin is
// refused for is seen in the row, and a row that traps traps as its twin.
//
// What makes a row safe is one of three things, and the test counts them:
// the compiler gives a callable of the name an internal spelling before
// any stage reads it, so the row and its twin are one program; the
// checker refuses the declaration, a function under the name of a
// primitive type (OAK-T1003) and a method under the name of a string view
// builtin; or the checker reads the call as the builtin's, beside a value
// of function type named like a primitive type, and the row is held to
// the twin whose callee keeps the name. There the effect analysis charged
// the conversion `u8(a)` as a call through the value, whose effects
// nothing knows (OAK-E0103), where the twin is accepted.
//
// OAK_CALLEE_KINDS_OUT names a file to write the rows to, and
// OAK_CALLEE_KINDS_DUMP a directory to write each row's program and its
// twin to: the table that is then run through the commands.
func TestADeclarationUnderABuiltinsNameIsReadAsItsTwin(t *testing.T) {
	type row struct {
		id, name      string
		kind          kindOfDeclaration
		variant       kindVariant
		source, twin  string
		binding, what string
		facts, other  stageFacts
	}
	var rows []row
	for _, name := range kindNames {
		for _, kind := range kindsOfDeclaration {
		variants:
			for _, variant := range kindVariants {
				for _, used := range variant.uses {
					if used == name {
						continue variants
					}
				}
				if kind.integers && variant.ptypes != "u32" {
					continue
				}
				rows = append(rows, row{id: name + "/" + kind.name + "/" + variant.name, name: name, kind: kind, variant: variant,
					source: kindProgram(kind, variant, name, name)})
			}
		}
	}
	eachRow(t, len(rows), func(i int, dir string) {
		r := &rows[i]
		r.facts = stageFactsOf(dir, r.source)
		// A dotted call names no builtin: the row is the declaration's.
		// A call by the name is what the checker bound it to.
		r.binding = "declared"
		if !r.kind.dotted {
			r.binding = "-"
			typed := calleeCompilation(dir, r.source)
			typed.typedObserver = func(program *ast.Program, _ *typechecker.TypeChecker) {
				r.binding = bindingsOf(program, r.name)
			}
			_, _ = guarded(func() (*SemanticModel, error) { return typed.Check().Get() })
		}
		switch r.binding {
		case "intrinsic":
			r.twin = kindProgram(r.kind, r.variant, calleebinding.Twin, r.name)
		default:
			r.twin = kindProgram(r.kind, r.variant, calleebinding.Twin, calleebinding.Twin)
		}
		r.other = stageFactsOf(dir, r.twin)
		exception := ""
		if r.binding != "intrinsic" {
			exception = stageException(calleebinding.Row{Spelling: calleebinding.Spelling{Name: r.name}}, "declared")
		}
		r.what, _ = sameStages(r.facts, r.other, exception)
		r.facts.emitted, r.other.emitted = "", ""
	})
	if dump := os.Getenv("OAK_CALLEE_KINDS_DUMP"); dump != "" {
		for _, r := range rows {
			name := dump + "/" + strings.ReplaceAll(r.id, "/", "__")
			if err := os.WriteFile(name+".oak", []byte(r.source), 0o644); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(name+".twin.oak", []byte(r.twin), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	if out := os.Getenv("OAK_CALLEE_KINDS_OUT"); out != "" {
		var lines strings.Builder
		for _, r := range rows {
			what := r.what
			if what == "" {
				what = "same"
			}
			fmt.Fprintf(&lines, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", r.id, r.binding, what,
				r.facts.vet, r.facts.recorded, r.facts.interpreted, r.other.vet, r.other.recorded, r.other.interpreted)
		}
		if err := os.WriteFile(out, []byte(lines.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	counts := map[string]int{}
	for _, r := range rows {
		fail := func(format string, args ...any) {
			t.Errorf("%s (%s, differing by %s): %s\n  the row:  %s\n  the twin: %s\n%s", r.id, r.kind.what, r.variant.what, fmt.Sprintf(format, args...), r.facts, r.other, r.source)
		}
		function := r.kind.name == "package-function" || r.kind.name == "body-function" || r.kind.name == "member-of-a-module" || r.kind.name == "operator"
		value := r.kind.name == "local-of-function-type" || r.kind.name == "parameter-of-function-type"
		switch {
		case typechecker.ConstructorTypeName(r.name) && function:
			// A function may not take the name of a primitive type, in a
			// package or in a body: the row is refused, and its twin is
			// not.
			counts["refused: a function under a primitive type's name"]++
			if r.facts.vet != "refused (modules) OAK-T1003" {
				fail("a function under the name of a primitive type is not refused as one (OAK-T1003)")
			}
			continue
		case typechecker.ConstructorTypeName(r.name) && value && r.binding == "-":
			// A value may take the name, and the checker reads a call of
			// it as the construction of the type
			// (docs/spec/83-modules.md section 3.4, "not settled"): the
			// row's arguments are the declared function's, and the
			// checker refuses them as the constructor's.
			counts["refused: the checker reads the constructor beside a value of the name"]++
			if !strings.HasPrefix(r.facts.vet, "refused (typecheck)") {
				fail("the checker bound no call of the name, and did not refuse the row")
			}
			continue
		case (r.name == "str_bytes" || r.name == "str_from_utf8") && r.kind.name == "method":
			// The checker refuses a method under the name of one of the
			// two string-view builtins.
			counts["refused: a method under a string view builtin's name"]++
			if !strings.HasPrefix(r.facts.vet, "refused (typecheck) OAK-T0000") {
				fail("a method under the name of a string view builtin is not refused as one")
			}
			continue
		}
		if r.what != "" {
			fail("the stages do not read the row as its twin: %s", r.what)
			continue
		}
		switch {
		case r.binding == "intrinsic":
			counts["read as the builtin, beside a value of the name"]++
		case strings.HasPrefix(r.facts.vet, "refused"):
			counts["refused as its twin is: "+r.variant.name]++
		default:
			counts["read as the declaration: "+r.variant.name]++
		}
	}
	// The table is the rule's evidence only while each way a declared
	// function differs is there, accepted or refused as the twin is.
	for _, want := range []string{"read as the declaration: value", "read as the declaration: trap", "refused as its twin is: effect",
		"refused as its twin is: allocation", "refused as its twin is: borrow", "refused: a function under a primitive type's name",
		"refused: the checker reads the constructor beside a value of the name", "read as the builtin, beside a value of the name"} {
		if counts[want] == 0 {
			t.Errorf("no row is %q: the table no longer holds this", want)
		}
	}
	t.Logf("%d rows: %v", len(rows), counts)
}

// A package may not be named like a compiler-known library: an import's
// alias under such a name is refused (OAK-M0107, docs/spec/83-modules.md
// section 3.3) and so is a nested module (OAK-M0116), so no member of a
// package of the
// program is called through a library's name. The stages that read a
// dotted callee's prefix rest on that for a package, and on the checker's
// mark for a binding (ast.CallLibrary).
func TestAPackageNamedLikeALibraryIsRefused(t *testing.T) {
	type row struct{ library, member, fact, twin string }
	var rows []row
	for _, library := range []string{"c", "arm64", "simd"} {
		for _, member := range []string{"out", "span_of", "rev32", "popcount_u32", "keep"} {
			rows = append(rows, row{library: library, member: member})
		}
	}
	program := func(module, member string) string {
		return "module " + module + " {\n  pub " + member + ": (v: u32): u32 {\n    12\n  }\n}\n\nrow: (): u32 {\n  " + module + "." + member + "(5)\n}\n\nmain: (): i32 = row() == 12 ? 42 | 7\n"
	}
	eachRow(t, len(rows), func(i int, dir string) {
		r := &rows[i]
		r.fact = stageFactsOf(dir, program(r.library, r.member)).vet
		r.twin = stageFactsOf(dir, program(calleebinding.Twin, r.member)).vet
	})
	for _, r := range rows {
		if r.fact != "refused (modules) OAK-M0116" || r.twin != "accepted" {
			t.Errorf("a nested module named %s with a member %s: %s, and under a name of its own %s; want refused (modules) OAK-M0116 and accepted\n%s", r.library, r.member, r.fact, r.twin, program(r.library, r.member))
		}
	}
}
