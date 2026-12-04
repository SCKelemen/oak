package compiler

import (
	"strings"
	"testing"
)

// What the predicate of a refinement may hold, as the type checker takes
// it today (docs/spec/20-types.md section 12, library request D76).
//
// The chapter says a predicate is "a `Bool` expression over `value`,
// checked like any expression with `value` bound at the base", and does
// not say what else is in scope. The checker's answer is: the candidate,
// the const parameters of a generic refinement, the types of the package,
// the compiler-known libraries and the builtins. Nothing else of the
// package is: a function, a binding, an array, an atomic cell or a method
// named in a predicate is an unbound name.
//
// The borrow checker stands on these rows. The construction of a
// refinement runs its predicate and nothing else, and what a call reaches
// of the package's owners decides whether it may stand while one of them
// is lent (borrowchecker/refinement_reach.go). It reads the predicate for
// that, and does not assume the rule: but a form here that the checker
// came to accept, and that can reach an owner, has to be one the reading
// follows or leaves unknown. This test is where such a change is seen.
func TestWhatAPredicateMayHold(t *testing.T) {
	const tail = "\nf: (x: u16): u16 = u16(Above(x))\nmain: (): i32 = f(42) == 42 ? 42 | 7\n"
	forms := []struct {
		name, source, want string
	}{
		{"an operator over the candidate", "Above: type = u16 where value > 5" + tail, "accepted"},
		{"a conversion of the candidate", "Above: type = u16 where u32(value) + u32(65530) > u32(65535)" + tail, "accepted"},
		{"a const parameter", "Below[N: u32]: type = u16 where u32(value) < N\nf: (x: u16): u16 = u16(Below[100](x))\nmain: (): i32 = f(42) == 42 ? 42 | 7\n", "accepted"},
		{"the size of a type declared below", "Above: type = u16 where value > u16_trunc_u32(size_of[Pair]())\nPair: type = struct { a: u16, b: u16 }" + tail, "accepted"},
		{"the construction of another refinement", "Low: type = u16 where value < 100\nAbove: type = u16 where u16(Low(value)) > 5" + tail, "accepted"},
		{"a member of a library", "Above: type = u16 where arm64.rev32(u32(value)) > 5" + tail, "accepted"},
		{"a member of a library that reads a register", "Above: type = u16 where u64(value) < arm64.read_cntvct_el0()" + tail, "accepted"},
		{"a function literal called in place", "Above: type = u16 where (fn(v: u16): Bool = v > 5)(value)" + tail, "accepted"},
		{"an index into an array literal", "Above: type = u16 where [1, 2, 3][value] > 0\nf: (x: u16): u16 = u16(Above(x))\nmain: (): i32 = f(1) == 1 ? 42 | 7\n", "accepted"},
		{"the length of a literal's text", "Above: type = u16 where u32(value) < len(str_bytes(\"abcdefgh\"))\nf: (x: u16): u16 = u16(Above(x))\nmain: (): i32 = f(4) == 4 ? 42 | 7\n", "accepted"},

		{"a function of the package", "ok: (v: u16): Bool = v > 5\nAbove: type = u16 where ok(value)" + tail, "refused (typecheck) OAK-T1001"},
		{"an extern binding", "sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern(\"putchar\")\nAbove: type = u16 where i32(sys(c.Int(i32(value)))) > 5" + tail, "refused (typecheck) OAK-T1001"},
		{"a binding of the package", "limit: u16 = 5\nAbove: type = u16 where value > limit" + tail, "refused (typecheck) OAK-T1001"},
		{"an index into an array of the package", "table: [4]u16 = [1, 2, 3, 4]\nAbove: type = u16 where value > table[0]" + tail, "refused (typecheck) OAK-T1001"},
		{"a view of an array of the package", "table: [4]u16 = [1, 2, 3, 4]\nAbove: type = u16 where u32(value) > len(view(&table))" + tail, "refused (typecheck) OAK-T1001"},
		{"an atomic load of a cell of the package", "cell: Atomic[u16]\nAbove: type = u16 where value > atomic_load_relaxed(&cell)" + tail, "refused (typecheck) OAK-T0000 OAK-T1001"},
		{"a method of a sum type of the package", "Kind: type = Near | Far\nfn (k: Kind) floor(v: u16) -> u16 { 5 }\nAbove: type = u16 where value > Kind.Near.floor(value)" + tail, "refused (typecheck) OAK-T1001"},
		{"a uniform call of a function of the package", "big: (v: u16): Bool = v > 5\nAbove: type = u16 where value.big()" + tail, "refused (typecheck) OAK-T1001"},
		{"a function literal that names an array of the package", "table: [4]u16 = [1, 2, 3, 4]\nAbove: type = u16 where (fn(v: u16): Bool = v > table[0])(value)" + tail, "refused (typecheck) OAK-T1001"},
		{"the refinement itself", "Above: type = u16 where u16(Above(value)) > 5" + tail, "refused (typecheck) OAK-T1001"},
		{"a register made from the candidate", "Above: type = u16 where arm64.mmio_read_ro_u32(arm64.mmio_unsafe_ro_u32(u64(value))) > 5" + tail, "refused (typecheck) OAK-B0124"},
		{"a view as the base", "Filled: type = []u16 where len(value) > 0\nf: (x: []u16): u32 = len(Filled(x))\nmain: (): i32 = 42\n", "refused (syntax) OAK-P1010 OAK-P1003"},
		{"an unsafe block", "Above: type = u16 where { unsafe { value > 5 } }" + tail, "refused (syntax) OAK-P1001 OAK-P1003"},
		{"a record as the base", "Pair: type = struct { a: u16, b: u16 }\nOrdered: type = Pair where value.a < value.b\nf: (x: Pair): u16 = Ordered(x).a\nmain: (): i32 = f(Pair { a: 1, b: 2 }) == 1 ? 42 | 7\n", "refused (typecheck) OAK-T0602 OAK-T1001"},
	}
	facts := make([]string, len(forms))
	eachRow(t, len(forms), func(i int, dir string) {
		_, err := guarded(func() (*SemanticModel, error) {
			return calleeCompilation(dir, forms[i].source).WithCodegenChecks().SemanticModel().Get()
		})
		facts[i] = "accepted"
		if err != nil {
			facts[i] = calleeRefusal(err)
		}
	})
	for i, form := range forms {
		if facts[i] != form.want {
			t.Errorf("a predicate that holds %s is %s, and was %s when the borrow checker's reading of a predicate was written: see whether the form can reach an owner of the package (borrowchecker/refinement_reach.go)\n%s", form.name, facts[i], form.want, form.source)
		}
	}
}

// The construction of a refinement reaches what its predicate reaches
// (docs/spec/20-types.md section 12, docs/spec/50-borrowing.md, library
// request D76).
//
// The borrow checker's summary of what a call reaches looked the callee up
// by its name, among the functions of the program and in a table of
// builtins that reach nothing. A refinement is neither: under a name of
// its own its construction was a call of something unknown, which may
// write every owner of the package, and was refused while one of them was
// lent; under the name of a builtin the table took it for the builtin and
// accepted it. The same program, two verdicts, by the name of a type.
//
// Each program here constructs a refinement while a view or a span of an
// array of the package is live. Where the predicate holds nothing but
// operators, literals and builtins over the candidate, the construction
// reaches no owner and is accepted, under either name. Where it holds a
// call the summary does not follow, the construction is what it was under
// a name of its own: a call of something unknown.
func TestTheConstructionOfARefinementReachesWhatItsPredicateReaches(t *testing.T) {
	program := func(name, predicate, borrow string) string {
		return name + ": type = u16 where " + predicate + "\n" +
			"table: [4]u16 = [1, 2, 3, 4]\n" +
			"f: (x: u16): u32 {\n" +
			"  " + borrow + "\n" +
			"  y: u16 = u16(" + name + "(x))\n" +
			"  u32(w[0]) + u32(y)\n" +
			"}\n" +
			"main: (): i32 = f(41) == 42 ? 42 | 7\n"
	}
	const view, span = "w: []u16 = view(&table)", "w: [*]u16 = span(&table)"
	rows := []struct {
		what, predicate, borrow, want string
	}{
		{"a comparison, beside a view", "value > 5", view, "accepted"},
		{"a comparison, beside a span", "value > 5", span, "accepted"},
		{"conversions and arithmetic, beside a view", "u32(value) + u32(65530) > u32(65535)", view, "accepted"},
		{"a remainder, beside a span", "value % u16(2) == u16(1) || value > 5", span, "accepted"},
		{"a member of a library, beside a view", "arm64.rev32(u32(value)) > 5", view, "refused (borrowcheck) OAK-B0103"},
		{"a member of a library, beside a span", "arm64.rev32(u32(value)) > 5", span, "refused (borrowcheck) OAK-B0102"},
		{"a function literal called in place, beside a view", "(fn(v: u16): Bool = v > 5)(value)", view, "refused (borrowcheck) OAK-B0103"},
	}
	// A name of its own, a builtin type's, and two builtins' that the
	// program does not need for its borrow.
	names := []string{"Above", "u8", "len", "subslice"}
	facts := make([]string, len(rows)*len(names))
	eachRow(t, len(facts), func(i int, dir string) {
		row, name := rows[i/len(names)], names[i%len(names)]
		_, err := guarded(func() (*SemanticModel, error) {
			return calleeCompilation(dir, program(name, row.predicate, row.borrow)).WithCodegenChecks().SemanticModel().Get()
		})
		facts[i] = "accepted"
		if err != nil {
			facts[i] = calleeRefusal(err)
		}
	})
	for i, fact := range facts {
		row, name := rows[i/len(names)], names[i%len(names)]
		if fact != row.want {
			t.Errorf("a refinement named %s whose predicate is %s, constructed %s: %s, want %s\n%s", name, row.what, strings.SplitN(row.borrow, " =", 2)[0], fact, row.want, program(name, row.predicate, row.borrow))
		}
	}
}
