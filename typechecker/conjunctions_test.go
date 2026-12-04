package typechecker

import (
	"fmt"
	"math/rand"
	"reflect"
	"sort"
	"strings"
	"testing"
)

// The facts of a conjunction are kept from one derivation to the next
// (conjunctions.go), and resolved through a table where the conjunction has
// many pairs (resolveIndexPairsByBound). Neither changes a fact: the tests
// hold what the checker proves with them to what it proves without, and
// hold the derivations of a line of `&&` to the length of the line.

// checkedWith checks a source with the derivations of conjunctions kept or
// not, and returns what the checker reported and what it proved: the
// identity of every proof, which is over the position and the proposition.
func checkedWith(source string, kept bool) (errors, proofs []string) {
	tc := setupTypeChecker(source)
	tc.conjunctions.off = !kept
	tc.CheckProgram(parseProgram(source))
	errors = tc.Errors()
	for id, proof := range tc.IndexProofs() {
		proofs = append(proofs, id+" "+proof.Container+" "+proof.Proposition+" "+proof.Witness)
	}
	sort.Strings(proofs)
	return errors, proofs
}

// conjunctionPrograms are functions whose element accesses stand under
// conjunctions, with what makes a derivation go stale between two of
// them: an operand that writes a binding, a call that may write a global
// index, a conditional among the operands, a conjunction on the right, a
// Bool binding, the arm of a conditional.
var conjunctionPrograms = []struct {
	name, source string
	// proven is the containers of the accesses that end proven.
	proven []string
}{
	{"two bounds and a read", "f: (v: []u8, i: u32, j: u32): Bool = i < len(v) && j < len(v) && v[i] == v[j]\n", []string{"v", "v"}},
	{"a bound through an upper bound", "f: (v: []u8, i: u32, n: u32): Bool = n <= len(v) && i < n && v[i] == u8(0)\n", []string{"v"}},
	{"a bound after the read", "f: (v: []u8, i: u32): Bool = v[i] == u8(0) && i < len(v)\n", nil},
	{"an operand that writes the index", "f: (v: []u8, n: u32): Bool {\n  i: u32 = n\n  i < len(v) && (true ? { i = u32(6); true } | false) && v[i] == u8(0)\n}\n", nil},
	{"an operand that writes another binding", "f: (v: []u8, n: u32): Bool {\n  i: u32 = n\n  k: u32 = n\n  i < len(v) && (true ? { k = u32(6); true } | false) && v[i] == u8(0)\n}\n", []string{"v"}},
	{"a conditional among the operands", "f: (v: []u8, i: u32, c: Bool): Bool = i < len(v) && (c ? true | false) && v[i] == u8(0)\n", []string{"v"}},
	{"a conjunction on the right", "f: (v: []u8, i: u32, j: u32, a: Bool): Bool = a && (i < len(v) && j < len(v) && v[i] == v[j])\n", []string{"v", "v"}},
	{"a conjunction on the right of a bound", "f: (v: []u8, i: u32, j: u32): Bool = i < len(v) && (j < len(v) && v[i] == v[j]) && v[j] == u8(1)\n", []string{"v", "v", "v"}},
	{"the arm of a conditional", "f: (v: []u8, i: u32, ok: Bool): u8 = i < len(v) && ok ? v[i] | u8(0)\n", []string{"v"}},
	{"the arm of a conditional after a line", "f: (v: []u8, i: u32, j: u32, k: u32): u8 = i < len(v) && j < len(v) && k < len(v) ? v[i] + v[j] + v[k] | u8(0)\n", []string{"v", "v", "v"}},
	{"a Bool binding", "f: (v: []u8, i: u32, j: u32): u8 {\n  ok: Bool = i < len(v) && j < len(v)\n  ok ? v[i] + v[j] | u8(0)\n}\n", []string{"v", "v"}},
	{"a literal bound on an owned array", "f: (v: [8]u8, i: u32, j: u32): Bool = i < u32(8) && j < i && v[i] == v[j]\n", []string{"v", "v"}},
	{"a global index and a call that writes it", "IDX: u32 = 0\nT: [4]u32 = [u32(0), u32(0), u32(0), u32(0)]\nsmash: (): Bool {\n  IDX = u32(9)\n  true\n}\nf: (): Bool = IDX < len(T) && smash() && T[IDX] == u32(0)\n", nil},
	{"two lines in two statements", "f: (v: []u8, i: u32, j: u32): Bool {\n  a: Bool = i < len(v) && v[i] == u8(0)\n  b: Bool = j < len(v) && v[j] == u8(0) && v[i] == u8(1)\n  a && b\n}\n", []string{"v", "v"}},
}

// TestKeptConjunctionsProveWhatTheLineProves: with the derivations kept and
// with every conjunction derived from its line, the checker reports the
// same and proves the same accesses, by the same propositions.
func TestKeptConjunctionsProveWhatTheLineProves(t *testing.T) {
	for _, program := range conjunctionPrograms {
		t.Run(program.name, func(t *testing.T) {
			errors, proofs := checkedWith(program.source, true)
			plainErrors, plainProofs := checkedWith(program.source, false)
			if !reflect.DeepEqual(errors, plainErrors) {
				t.Errorf("reported with the derivations kept:\n%v\nand derived from the line:\n%v", errors, plainErrors)
			}
			if !reflect.DeepEqual(proofs, plainProofs) {
				t.Errorf("proven with the derivations kept:\n%s\nand derived from the line:\n%s", strings.Join(proofs, "\n"), strings.Join(plainProofs, "\n"))
			}
			if len(errors) != 0 {
				t.Fatalf("the program is refused: %v\n%s", errors, program.source)
			}
			var containers []string
			for _, proof := range proofs {
				containers = append(containers, strings.Fields(proof)[1])
			}
			if !reflect.DeepEqual(containers, program.proven) {
				t.Errorf("proven accesses: %v, want %v\n%s", containers, program.proven, program.source)
			}
		})
	}
}

// conjunctionLine is a function whose body is one line of n operands of
// `&&`, in three kinds: Bool parameters, comparisons of two parameters (a
// fact and a pair each), and bounds of an index, with a read under them at
// the end.
func conjunctionLine(kind string, n int) string {
	var b strings.Builder
	switch kind {
	case "bindings":
		b.WriteString("f: (a: Bool, b: Bool): Bool = a")
		for i := 0; i < n; i++ {
			b.WriteString(" && b")
		}
	case "comparisons":
		b.WriteString("f: (x: u32, y: u32): Bool = x < y")
		for i := 0; i < n; i++ {
			b.WriteString(" && x < y")
		}
	case "bounds":
		b.WriteString("f: (v: []u8, i: u32, j: u32): Bool = i < len(v)")
		for i := 0; i < n; i++ {
			if i%2 == 0 {
				b.WriteString(" && j < len(v)")
			} else {
				b.WriteString(" && i < len(v)")
			}
		}
		b.WriteString(" && v[i] == v[j]")
	}
	b.WriteString("\n")
	return b.String()
}

// TestConjunctionOfALineIsDerivedOnce counts the conditions the checker
// derives facts from (internal/stats: condition-derivations) for a line of
// `&&` and for one four times as long: at most four and a half times as
// many, and a handful for each operand. Derived from the line for every
// node of it, a line of n operands was n*n/2 derivations, each of which
// walked the line: `a && b && ...`, 3,200 operands, took over a minute.
func TestConjunctionOfALineIsDerivedOnce(t *testing.T) {
	const small, large = 250, 1000
	derivations := func(source string, kept bool) uint64 {
		before := conditionDerivations.Load()
		if errors, _ := checkedWith(source, kept); len(errors) != 0 {
			t.Fatalf("the line is refused: %v", errors)
		}
		return conditionDerivations.Load() - before
	}
	for _, kind := range []string{"bindings", "comparisons", "bounds"} {
		t.Run(kind, func(t *testing.T) {
			few, many := derivations(conjunctionLine(kind, small), true), derivations(conjunctionLine(kind, large), true)
			if few == 0 || 10*many > 45*few {
				t.Errorf("%d derivations for %d operands and %d for %d: more than 4.5 times as many for four times the line", few, small, many, large)
			}
			if many > 8*large {
				t.Errorf("%d derivations for a line of %d operands: more than 8 for each", many, large)
			}
			// The count is of what the test is about: with nothing kept
			// the line is derived for each of its nodes.
			if plain := derivations(conjunctionLine(kind, small), false); plain < uint64(small*small/2) {
				t.Errorf("%d derivations for %d operands with nothing kept: the count does not see a line derived for each node", plain, small)
			}
			_, proofs := checkedWith(conjunctionLine(kind, small), true)
			_, plainProofs := checkedWith(conjunctionLine(kind, small), false)
			if !reflect.DeepEqual(proofs, plainProofs) || (kind == "bounds") != (len(proofs) == 2) {
				t.Errorf("a line of %d operands proves %d accesses with the derivations kept and %d derived from the line", small, len(proofs), len(plainProofs))
			}
		})
	}
}

// TestResolveIndexPairsByBoundGivesWhatTheLoopGives: the table gives the
// facts the loop gives, in the same order, for facts in force and facts of
// the condition of every kind, dead ones and invalidated ones among them,
// and for pairs that are resolved through what an earlier pair derived.
func TestResolveIndexPairsByBoundGivesWhatTheLoopGives(t *testing.T) {
	random := rand.New(rand.NewSource(47))
	names := []string{"a", "b", "c", "d", "e", "i", "j", "n"}
	name := func() string { return names[random.Intn(len(names))] }
	kinds := []extentFactKind{factUpperBound, factDivUpper, factIndexLit, factIndexBound, factMinLen, factLowerLit, factBelow}
	fact := func() extentFact {
		return extentFact{
			kind: kinds[random.Intn(len(kinds))], container: name(), other: name(), via: name(),
			bound: int64(random.Intn(4)), dead: random.Intn(5) == 0, viaBinding: random.Intn(2) == 0,
		}
	}
	for round := 0; round < 2000; round++ {
		tc := setupTypeChecker("")
		for i := random.Intn(12); i > 0; i-- {
			tc.extentFacts = append(tc.extentFacts, fact())
		}
		var facts []extentFact
		for i := random.Intn(12); i > 0; i-- {
			facts = append(facts, fact())
		}
		var pairs []indexPair
		for i := random.Intn(resolveByBoundFrom); i > 0; i-- {
			pairs = append(pairs, indexPair{index: name(), bound: name()})
		}
		var inv conditionInvalidation
		if random.Intn(3) == 0 {
			inv.prior = map[string]bool{name(): true}
		}
		if random.Intn(3) == 0 {
			inv.loop = map[string]bool{name(): true}
		}
		// Each takes a list of its own: both extend the one they are given.
		loop := tc.resolveIndexPairs(append([]extentFact(nil), facts...), pairs, inv)
		table := tc.resolveIndexPairsByBound(append([]extentFact(nil), facts...), pairs, inv)
		if !reflect.DeepEqual(loop, table) {
			t.Fatalf("round %d: %d facts in force, %d of the condition, %d pairs:\nthe loop gives  %s\nthe table gives %s",
				round, len(tc.extentFacts), len(facts), len(pairs), factList(loop), factList(table))
		}
	}
}

func factList(facts []extentFact) string {
	var out []string
	for _, fact := range facts {
		out = append(out, fmt.Sprintf("{%d %s %s via %s %d dead=%v}", fact.kind, fact.container, fact.other, fact.via, fact.bound, fact.dead))
	}
	return strings.Join(out, " ")
}
