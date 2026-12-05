package compiler

import (
	"regexp"
	"strings"
	"testing"
)

// instanceOfABody is the C name of an instance of a generic function
// declared inside a body, which carries the compiler's count of such
// declarations: oak_0in0_g_Has, where the same function declared at the
// package is oak_g_Has.
var instanceOfABody = regexp.MustCompile(`\boak_0in[0-9]+_`)

// An instance of a generic function is one function wherever its template
// is declared and whether or not the template has a contract
// (docs/spec/20-types.md section 11.2): the stages behind the checker read
// the call of an instance as the checker recorded it
// (docs/spec/83-modules.md section 3.4), and the record is the instance's.
//
// Each family is a generic function g and a function f that calls it,
// written four ways: g in the body of f or at the package, with the
// constraint `T: Shape` or without. The body of g reads nothing of f, so
// its instance is a function of the program in all four, and the four are
// one program: `oak vet` says the same of each and records the same, and
// the interpreter gives the same value. The C of the program's functions
// is the same, up to the name of the instance, with the contract and
// without it; between a body and the package it is not compared, since
// the source inliner copies a function that declares another into its
// caller, the declaration with it, and does not copy one that calls a
// function of the package.
//
// The call of an instance of a constrained function declared in a body
// was recorded as a call through a value. Of these families, on that
// record: the tail call of g to itself and the tail cycle of equal
// signatures were recorded (OAK-D0102) and left as calls; the call that
// only reads an array of the package was refused while the array is lent
// (OAK-B0103); and the view g returns had no owner (OAK-B0109).
//
// A template that reads the body it is declared in has an instance that
// is a function of that body, and is another program than the same
// function at the package: the last family holds that the two forms in a
// body are one, with or without the contract.
func TestAnInstanceIsOneFunctionWhereverItsTemplateIsDeclared(t *testing.T) {
	const prelude = "Shape: type = { v: u32 }\nHas: type = struct { v: u32 }\n"
	const sys = "sys: (n: c.Int): c.Int effects { Os.Syscall } = c.extern(\"abs\")\n"
	const table = "table: [4]u32 = [1, 2, 3, 4]\n"
	type family struct {
		name, before, g, header string
		body                    []string
		main                    string
		// want is what `oak vet` says of every placement.
		want string
		// ofTheBody: the template reads the function around it, so the
		// placements in a body are compared with each other and not with
		// those at the package.
		ofTheBody bool
	}
	families := []family{
		{"performs nothing under an empty row", "", "g[T]: (p: T, n: u32): u32 = n",
			"f: (x: u32): u32 effects { }", []string{"g(Has { v: x }, x)"}, "f(u32(42)) == u32(42)", "accepted", false},
		{"a value for a rowed parameter", sys, "g[T]: (p: T, n: u32, run: (c.Int) -> c.Int effects { }): u32 = n",
			"f: (x: u32): u32", []string{"g(Has { v: x }, x, sys)"}, "f(u32(42)) == u32(42)", "refused (effects) OAK-E0105", false},
		{"performs what the caller forbids", sys, "g[T]: (p: T, n: u32): u32 = u32_bits_i32(i32(sys(c.Int(i32_bits_u32(n)))))",
			"f: (x: u32): u32 forbids { Os.Syscall }", []string{"g(Has { v: x }, x)"}, "f(u32(42)) == u32(42)", "refused (effects) OAK-E0101", false},
		{"performs what an empty row excludes", "", "g[T]: (p: T, n: u32): u32 {\n  arm64.isb()\n  n\n}",
			"f: (x: u32): u32 effects { }", []string{"g(Has { v: x }, x)"}, "f(u32(42)) == u32(42)", "refused (effects) OAK-E0107", false},
		{"calls itself, not in tail position", "", "g[T]: (p: T, m: u32): u32 = m == 0 ? 39 | 1 + g(p, m - 1)",
			"f: (x: u32): u32", []string{"g(Has { v: x }, 3)"}, "f(u32(0)) == u32(42)", "refused (discipline) OAK-D0101", false},
		{"calls itself in tail position", "", "g[T]: (p: T, m: u32, total: u32): u32 = m == 0 ? total | g(p, m - 1, total + 1)",
			"f: (x: u32, n: u32): u32", []string{"g(Has { v: x }, n, 0)"}, "f(u32(0), 1000) == u32(1000)", "accepted", false},
		// h makes a record on the way, which keeps f out of the source
		// inliner's reach: a build copies a function that declares
		// another into its caller, the declaration with it, and the copy
		// of g would then stand in the body of the function it calls.
		{"a tail cycle of equal signatures through a function of the package", "h: (p: Has, n: u32, acc: u32): u32 = f(Has { v: p.v + 1 }, n, acc)\n",
			"g[T]: (q: T, m: u32, total: u32): u32 = m == 0 ? total | h(Has { v: 0 }, m - 1, total + 1)",
			"f: (p: Has, n: u32, acc: u32): u32", []string{"g(p, n, acc)"}, "f(Has { v: 0 }, 1000, 0) == u32(1000)", "accepted", false},
		{"writes an array of the package that is lent", table, "g[T]: (p: T, n: u32): u32 {\n  table[0] = n\n  n\n}",
			"f: (x: u32): u32", []string{"w: []u32 = view(&table)", "y: u32 = g(Has { v: x }, x)", "y + w[1] - 2"}, "f(u32(42)) == u32(42)", "refused (borrowcheck) OAK-B0103", false},
		{"reads an array of the package that is lent for reading", table, "g[T]: (p: T, n: u32): u32 = n + table[1] - 2",
			"f: (x: u32): u32", []string{"w: []u32 = view(&table)", "y: u32 = g(Has { v: x }, x)", "y + w[1] - 2"}, "f(u32(42)) == u32(42)", "accepted", false},
		{"reads an array of the package that is lent for writing", table, "g[T]: (p: T, n: u32): u32 = n + table[1] - 2",
			"f: (x: u32): u32", []string{"s: [*]u32 = span(&table)", "y: u32 = g(Has { v: x }, x)", "s[0] = y", "y"}, "f(u32(42)) == u32(42)", "refused (borrowcheck) OAK-B0102", false},
		{"returns the view it is handed, and the owner is stored to", "", "g[T]: (p: T, w: []u32): []u32 = w",
			"f: (x: u32): u32", []string{"buf: [2]u32 = [x, 2]", "w: []u32 = g(Has { v: x }, view(&buf))", "buf[0] = 9", "w[0]"}, "f(u32(42)) == u32(42)", "refused (borrowcheck) OAK-B0103", false},
		{"returns the view it is handed, and the view is read", "", "g[T]: (p: T, w: []u32): []u32 = w",
			"f: (x: u32): u32", []string{"buf: [2]u32 = [x, 2]", "w: []u32 = g(Has { v: x }, view(&buf))", "w[0] + w[1] - 2"}, "f(u32(42)) == u32(42)", "accepted", false},
		{"reads through the view it is handed", "", "g[T]: (p: T, w: []u32): u32 = w[0]",
			"f: (x: u32): u32", []string{"buf: [2]u32 = [x, 2]", "y: u32 = g(Has { v: x }, view(&buf))", "buf[0] = 9", "y + buf[0] - 9"}, "f(u32(42)) == u32(42)", "accepted", false},
		{"calls the function around it in tail position", "", "g[T]: (p: T, m: u32, total: u32): u32 = m == 0 ? total | f(m - 1, total + 1)",
			"f: (n: u32, acc: u32): u32", []string{"g(Has { v: n }, n, acc)"}, "f(u32(1000), 0) == u32(1000)", "refused (discipline) OAK-D0101", true},
	}
	placements := []struct {
		name                string
		inBody, constrained bool
	}{
		// The function with the contract stands first in each place: the
		// one without is compared with it.
		{"declared in the body with the contract", true, true},
		{"declared in the body without one", true, false},
		{"declared at the package with the contract", false, true},
		{"declared at the package without one", false, false},
	}
	for _, family := range families {
		t.Run(family.name, func(t *testing.T) {
			var first stageFacts
			var firstSource string
			// The C of the function with the contract, in a body and at
			// the package.
			contract := map[bool]string{}
			for index, placement := range placements {
				if family.ofTheBody && !placement.inBody {
					continue
				}
				g := family.g
				if placement.constrained {
					g = strings.Replace(g, "g[T]", "g[T: Shape]", 1)
				}
				source := prelude + family.before
				var body []string
				if placement.inBody {
					for _, line := range strings.Split(g, "\n") {
						body = append(body, "  "+line)
					}
				} else {
					source += g + "\n"
				}
				for _, statement := range family.body {
					body = append(body, "  "+statement)
				}
				source += family.header + " {\n" + strings.Join(body, "\n") + "\n}\nmain: (): i32 = " + family.main + " ? 42 | 1\n"
				facts := stageFactsOf(t.TempDir(), source)
				// The instance of a body has a C name of its own.
				facts.emitted = instanceOfABody.ReplaceAllString(programC(facts.emitted), "oak_")
				if facts.vet != family.want {
					t.Errorf("%s: `oak vet` says %q, want %q\n%s", placement.name, facts.vet, family.want, source)
				}
				if facts.vet == "accepted" && strings.HasPrefix(facts.emitted, "refused") {
					t.Errorf("%s: `oak vet` accepts and the code generator stops: %s\n%s", placement.name, facts.emitted, source)
				}
				if placement.constrained {
					contract[placement.inBody] = facts.emitted
				} else if with := contract[placement.inBody]; !sameLines(facts.emitted, with) {
					t.Errorf("%s: the C of the program's functions is not that of the same function with the contract\n%s\n--- without the contract\n%s\n--- with it\n%s", placement.name, source, facts.emitted, with)
				}
				if index == 0 {
					first, firstSource = facts, source
					continue
				}
				switch {
				case facts.vet != first.vet:
					t.Errorf("%s: `oak vet` says %q, and %q of the function %s\n%s\n%s", placement.name, facts.vet, first.vet, placements[0].name, source, firstSource)
				case facts.recorded != first.recorded:
					t.Errorf("%s: `oak vet` records %q, and %q for the function %s\n%s\n%s", placement.name, facts.recorded, first.recorded, placements[0].name, source, firstSource)
				case facts.interpreted != first.interpreted:
					t.Errorf("%s: the interpreter gives %q, and %q for the function %s\n%s\n%s", placement.name, facts.interpreted, first.interpreted, placements[0].name, source, firstSource)
				}
			}
		})
	}
}

// sameLines reports whether two emitted units hold the same lines, in any
// order and without their comments: the functions of a program are
// emitted in the order the program declares them, and a template stands
// in another place in a body than at the package.
func sameLines(a, b string) bool {
	lines := func(text string) map[string]int {
		count := map[string]int{}
		for _, line := range strings.Split(text, "\n") {
			line = strings.TrimSpace(line)
			if line == "" || strings.HasPrefix(line, "//") {
				continue
			}
			count[line]++
		}
		return count
	}
	left, right := lines(a), lines(b)
	if len(left) != len(right) {
		return false
	}
	for line, n := range left {
		if right[line] != n {
			return false
		}
	}
	return true
}
