package typechecker

import (
	"math"
	"math/rand"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The literal-only question decides how an operator is typed and emitted
// (docs/spec/25-type-inference.md section 3a), and three passes ask it of
// the operands of every operator they visit. The tests below hold the two
// things a LiteralOnly record is for: its answers are the plain walk's, in
// whatever order they are asked for, and asking costs the size of the
// expression, not its square.

// operatorTree builds a random expression of size nodes from the operators
// and the leaves the question tells apart. lean is where the weight goes: 1
// is the left-deep chain a line of operators parses as, 0 its mirror, 0.5 a
// random tree, and between them a tree that mostly leans one way.
func operatorTree(r *rand.Rand, size int, lean float64, nodes *[]ast.Expression) ast.Expression {
	var built ast.Expression
	switch {
	case size <= 1:
		switch r.Intn(8) {
		case 0:
			built = &ast.Identifier{Value: "x"}
		case 1:
			built = &ast.FloatLiteral{Value: 1.5}
		default:
			built = &ast.IntegerLiteral{Value: int64(r.Intn(9))}
		}
	case size == 2 || r.Intn(12) == 0:
		// "!" and "^" are not signs: a literal under one is not literal-only.
		operators := []string{"-", "+", "-", "+", "!", "^"}
		built = &ast.PrefixExpression{Operator: operators[r.Intn(len(operators))], Right: operatorTree(r, size-1, lean, nodes)}
	default:
		below := size - 1 // the nodes of the two operands
		left := 1 + r.Intn(below-1)
		if skew := 2*lean - 1; skew != 0 && r.Float64() < math.Abs(skew) {
			// A chain: the lighter operand is a node or a few.
			light := 1 + r.Intn(1+(below-2)/64)
			if lean >= 1 || lean <= 0 {
				light = 1
			}
			left = light
			if skew > 0 {
				left = below - light
			}
		}
		// One operator in sixteen is a comparison, which ends the question.
		operators := []string{"+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "+", "+", "+", "+", "+", "<"}
		built = &ast.InfixExpression{
			Operator: operators[r.Intn(len(operators))],
			Left:     operatorTree(r, left, lean, nodes),
			Right:    operatorTree(r, below-left, lean, nodes),
		}
	}
	*nodes = append(*nodes, built)
	return built
}

// TestLiteralOnlyRecordAgreesWithTheWalk asks one record about every node of
// random expressions, from a few nodes to thousands, in the order a pass
// descends, in the opposite order and in a shuffled one, and requires the
// answer of IsLiteralOnlyExpression each time: an answer that was kept is
// the answer the walk would give.
func TestLiteralOnlyRecordAgreesWithTheWalk(t *testing.T) {
	r := rand.New(rand.NewSource(20261201))
	asked, kept := 0, 0
	for _, shape := range []struct {
		size int
		lean float64
	}{
		{1, 0.5}, {3, 0.5}, {9, 0.5}, {31, 0.5}, {33, 0.5}, {64, 0.5}, {200, 0.5}, {2000, 0.5},
		{40, 1}, {500, 1}, {4000, 1}, // left-deep, as a line of operators parses
		{40, 0}, {500, 0}, {4000, 0}, // right-deep
		{300, 0.9}, {3000, 0.9}, {300, 0.1}, {3000, 0.1},
	} {
		for round := 0; round < 6; round++ {
			var nodes []ast.Expression
			root := operatorTree(r, shape.size, shape.lean, &nodes)
			want := make(map[ast.Expression]bool, len(nodes))
			for _, node := range nodes {
				want[node] = IsLiteralOnlyExpression(node)
			}
			order := append([]ast.Expression(nil), nodes...)
			switch round % 3 {
			case 0: // operands after their operator: nodes is post-order
				for i, j := 0, len(order)-1; i < j; i, j = i+1, j-1 {
					order[i], order[j] = order[j], order[i]
				}
			case 1: // operands first
			default:
				r.Shuffle(len(order), func(i, j int) { order[i], order[j] = order[j], order[i] })
			}
			var record LiteralOnly
			// Twice: the second pass reads what the first one kept.
			for pass := 0; pass < 2; pass++ {
				for _, node := range order {
					asked++
					if got := record.Is(node); got != want[node] {
						t.Fatalf("size %d, lean %.1f, round %d: the record says %v of %s, the walk says %v (whole expression: %s)",
							shape.size, shape.lean, round, got, node, want[node], root)
					}
				}
			}
			kept += len(record.answers.known)
			if shape.size < operatorAnswersKept && len(record.answers.known) != 0 {
				t.Errorf("size %d: %d answers kept for an expression that is cheap to walk again", shape.size, len(record.answers.known))
			}
			record.Forget()
			if len(record.answers.known) != 0 {
				t.Errorf("Forget left %d answers", len(record.answers.known))
			}
		}
	}
	if kept == 0 {
		t.Fatal("no answer was ever kept: the test compares the plain walk with itself")
	}
	t.Logf("%d questions, %d answers kept", asked, kept)
}

// additionsProgram is a function whose one long line adds n terms to a
// first one: literals alone, a name and then literals, or names alone. A
// line of operators parses as a left-deep tree, n operators deep.
func additionsProgram(first, term string, n int) string {
	var b strings.Builder
	b.WriteString("main: (): i32 {\n  x: u64 = u64(1)\n  total: u64 = ")
	b.WriteString(first)
	for i := 0; i < n; i++ {
		b.WriteString("+")
		b.WriteString(term)
	}
	b.WriteString("\n  total > x ? 0 | 1\n}\n")
	return b.String()
}

// literalOnlyVisitsFor type checks one program and returns the nodes the
// literal-only question visited for it.
func literalOnlyVisitsFor(t *testing.T, source string) uint64 {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse: %d errors, first: %s", len(errs), errs[0])
	}
	tc := setupTypeChecker(source)
	before := literalOnlyVisits.Load()
	tc.CheckProgram(program)
	visits := literalOnlyVisits.Load() - before
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("check: %d errors, first: %s", len(errs), errs[0])
	}
	if len(tc.literalOnly.answers.known) != 0 {
		t.Errorf("the check kept %d answers after it was over", len(tc.literalOnly.answers.known))
	}
	return visits
}

// TestLiteralOnlyQuestionIsLinearInAnExpression holds the cost of the
// question in the checker. Each operator asks it of both operands before it
// checks either, and the plain walk went down a long operand every time: a
// line of n additions cost n squared, which was 92 percent of the 385
// billion instructions the REPL spent on one line of 100,000. The count
// here is the nodes the question visits, which depends on the program
// alone. For 2,000 and 4,000 additions of literals it was 4,002,001 and
// 16,004,001, and for the two shapes with a name 2,001,001 and 8,002,001;
// with the answers kept it is 7,999 and 15,999, and 4,000 and 8,000. A line
// twice as long may cost at most 2.5 times as much.
func TestLiteralOnlyQuestionIsLinearInAnExpression(t *testing.T) {
	for _, shape := range []struct{ name, first, term string }{
		{"literals", "1", "1"},
		{"a name, then literals", "x", "1"},
		{"names", "x", "x"},
	} {
		t.Run(shape.name, func(t *testing.T) {
			const n = 2000
			small := literalOnlyVisitsFor(t, additionsProgram(shape.first, shape.term, n))
			large := literalOnlyVisitsFor(t, additionsProgram(shape.first, shape.term, 2*n))
			t.Logf("nodes visited: %d for %d additions, %d for %d (%.2fx)", small, n, large, 2*n, float64(large)/float64(small))
			if small == 0 {
				t.Fatalf("the question visited no node for %d additions: the counter is not counting", n)
			}
			if 10*large > 25*small {
				t.Fatalf("%d nodes visited for %d additions and %d for %d: more than 2.5 times as many for twice the line", large, 2*n, small, n)
			}
		})
	}
}
