package compiler

import (
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// A source generator independent of the parser's precedence table and of
// numeric promotion in the checker. The expected width is used only to
// generate well-typed inputs and check the compiler's root judgment.
type scalarSource struct {
	op          string
	width       int
	literal     uint64
	left, right *scalarSource
}

var scalarOps = []string{"+", "-", "*", "&", "|", "^"}
var scalarLeanOp = map[string]string{"+": "add", "-": "sub", "*": "mul", "&": "and", "|": "or", "^": "xor"}

func scalarBitwise(op string) bool { return op == "&" || op == "|" || op == "^" }

func scalarPrecedence(op string) int {
	switch op {
	case "+", "-", "|", "^":
		return 1
	case "*", "&":
		return 2
	default:
		return 3
	}
}

func scalarWiden(width int, arg *scalarSource) *scalarSource {
	return &scalarSource{op: "widen", width: width, left: arg}
}

func scalarBinary(op string, left, right *scalarSource) *scalarSource {
	width := max(left.width, right.width)
	if scalarBitwise(op) {
		if left.width < width {
			left = scalarWiden(width, left)
		}
		if right.width < width {
			right = scalarWiden(width, right)
		}
	}
	return &scalarSource{op: op, width: width, left: left, right: right}
}

// Print just the parentheses the grammar requires. Operators on one level
// associate to the left, including the mixed arithmetic/bitwise levels.
func (e *scalarSource) oak(parent int, right bool) string {
	switch e.op {
	case "x", "y":
		return e.op
	case "lit":
		return fmt.Sprintf("u%d(%d)", e.width, e.literal)
	case "widen":
		return fmt.Sprintf("u%d(%s)", e.width, e.left.oak(0, false))
	}
	precedence := scalarPrecedence(e.op)
	body := e.left.oak(precedence, false) + " " + e.op + " " + e.right.oak(precedence, true)
	if precedence < parent || precedence == parent && right {
		return "(" + body + ")"
	}
	return body
}

func (e *scalarSource) surface() string {
	switch e.op {
	case "x", "y":
		return fmt.Sprintf("(.var %q)", e.op)
	case "lit":
		return fmt.Sprintf("(.lit .u%d %d)", e.width, e.literal)
	case "widen":
		return fmt.Sprintf("(.widen .u%d %s)", e.width, e.left.surface())
	default:
		return fmt.Sprintf("(.bin .%s %s %s)", scalarLeanOp[e.op], e.left.surface(), e.right.surface())
	}
}

// Evaluate the generated Oak operator spellings directly with unbounded
// arithmetic. This oracle does not know how the Lean projection names an
// operator or how the Go interpreter implements it.
func (e *scalarSource) integer(x, y uint64) *big.Int {
	switch e.op {
	case "x":
		return new(big.Int).SetUint64(x)
	case "y":
		return new(big.Int).SetUint64(y)
	case "lit":
		return new(big.Int).SetUint64(e.literal)
	case "widen":
		return e.left.integer(x, y)
	}
	a, b := e.left.integer(x, y), e.right.integer(x, y)
	switch e.op {
	case "+":
		a.Add(a, b)
	case "-":
		a.Sub(a, b)
	case "*":
		a.Mul(a, b)
	case "&":
		a.And(a, b)
	case "|":
		a.Or(a, b)
	case "^":
		a.Xor(a, b)
	}
	return a.Mod(a, new(big.Int).Lsh(big.NewInt(1), uint(e.width)))
}

type scalarElaborationCase struct {
	name string
	x, y int
	body *scalarSource
}

func scalarElaborationCorpus() []scalarElaborationCase {
	widths := []int{8, 16, 32, 64}
	rng := rand.New(rand.NewSource(0x0a4c2026))
	var cases []scalarElaborationCase
	for _, wx := range widths {
		for _, wy := range widths {
			x, y := &scalarSource{op: "x", width: wx}, &scalarSource{op: "y", width: wy}
			add := func(body *scalarSource) {
				name := fmt.Sprintf("scalar_%d", len(cases))
				cases = append(cases, scalarElaborationCase{name, wx, wy, body})
			}
			// All 36 operator pairs at both tree associations and every
			// parameter-width pair. Wrapping and explicit widening remain
			// distinct in the generated expression trees.
			for _, first := range scalarOps {
				for _, second := range scalarOps {
					add(scalarBinary(first, x, scalarBinary(second, y, x)))
					add(scalarBinary(second, scalarBinary(first, x, y), x))
				}
			}
			var generate func(int) *scalarSource
			generate = func(depth int) *scalarSource {
				if depth == 0 || rng.Intn(5) == 0 {
					switch rng.Intn(3) {
					case 0:
						return x
					case 1:
						return y
					default:
						w := widths[rng.Intn(len(widths))]
						bound := ^uint64(0) >> (64 - w)
						values := []uint64{0, 1, bound / 2, bound/2 + 1, bound - 1, bound, rng.Uint64() & bound}
						return &scalarSource{op: "lit", width: w, literal: values[rng.Intn(len(values))]}
					}
				}
				arg := generate(depth - 1)
				if rng.Intn(5) == 0 {
					var targets []int
					for _, w := range widths {
						if w >= arg.width {
							targets = append(targets, w)
						}
					}
					return scalarWiden(targets[rng.Intn(len(targets))], arg)
				}
				return scalarBinary(scalarOps[rng.Intn(len(scalarOps))], arg, generate(depth-1))
			}
			for i := 0; i < 16; i++ {
				add(generate(3 + i%3))
			}
		}
	}
	return cases
}

// The surface projection reads the parser's actual tree. The core
// projection independently reads checked expression types plus the
// arithmetic-width metadata consumed by code generation. Both share the
// syntactic traversal, and the generator supplies the expected surface.
type scalarProjection struct {
	surface, core string
	width         int
}

func scalarAST(t *testing.T, checker *typechecker.TypeChecker, expr ast.Expression) scalarProjection {
	t.Helper()
	width := 0
	if checker != nil {
		typ, ok := checker.Env().CheckedExpressionType(expr).(*typechecker.PrimitiveType)
		if !ok {
			t.Fatalf("missing checked scalar type for %T %s", expr, expr)
		}
		width = typechecker.PrimitiveBits(typ.Name)
		if len(typ.Name) == 0 || typ.Name[0] != 'u' || width < 8 || width > 64 {
			t.Fatalf("unsupported checked type %s for %s", typ.Name, expr)
		}
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		return scalarProjection{fmt.Sprintf("(.var %q)", e.Value), fmt.Sprintf("param_%s%d", e.Value, width), width}
	case *ast.InvocationExpression:
		callee, ok := e.Function.(*ast.Identifier)
		if !ok || len(e.Arguments) != 1 {
			t.Fatalf("unexpected scalar invocation %s", e)
		}
		w, err := strconv.Atoi(strings.TrimPrefix(callee.Value, "u"))
		if err != nil || checker != nil && w != width {
			t.Fatalf("unexpected conversion %s at width %d", e, width)
		}
		if n, ok := e.Arguments[0].(*ast.IntegerLiteral); ok {
			return scalarProjection{
				fmt.Sprintf("(.lit .u%d %d)", w, n.Magnitude()),
				fmt.Sprintf("(.lit .u%d (BitVec.ofNat %d %d))", w, w, n.Magnitude()), w}
		}
		a := scalarAST(t, checker, e.Arguments[0])
		return scalarProjection{fmt.Sprintf("(.widen .u%d %s)", w, a.surface), fmt.Sprintf("(.conv .u%d %s)", w, a.core), w}
	case *ast.InfixExpression:
		a, b := scalarAST(t, checker, e.Left), scalarAST(t, checker, e.Right)
		name, known := scalarLeanOp[e.Operator]
		if !known {
			t.Fatalf("unexpected checked operator %s", e.Operator)
		}
		surface := fmt.Sprintf("(.bin .%s %s %s)", name, a.surface, b.surface)
		if checker == nil {
			return scalarProjection{surface: surface}
		}
		adapt := func(arg scalarProjection) string {
			if arg.width == width {
				return arg.core
			}
			return fmt.Sprintf("(.conv .u%d %s)", width, arg.core)
		}
		if scalarBitwise(e.Operator) {
			if a.width != width || b.width != width {
				t.Fatalf("bitwise widths %d,%d→%d in %s", a.width, b.width, width, e)
			}
			return scalarProjection{surface, fmt.Sprintf("(.bit .%s %s %s rfl)", name, a.core, b.core), width}
		}
		arithmetic, ok := checker.ArithmeticType(e.Token)
		if !ok || arithmetic != fmt.Sprintf("u%d", width) {
			t.Fatalf("operation width %q, expression width %d in %s", arithmetic, width, e)
		}
		return scalarProjection{surface, fmt.Sprintf("(.arith .%s %s %s)", name, adapt(a), adapt(b)), width}
	default:
		t.Fatalf("unsupported scalar syntax %T", expr)
		return scalarProjection{}
	}
}

func scalarFunctionBodies(t *testing.T, program *ast.Program) map[string]ast.Expression {
	t.Helper()
	bodies := make(map[string]ast.Expression)
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || !strings.HasPrefix(fn.Name.Value, "scalar_") {
			continue
		}
		body := fn.Body
		if block, ok := body.(*ast.BlockExpression); ok {
			if len(block.Block.Statements) != 1 {
				t.Fatalf("%s has %d statements", fn.Name.Value, len(block.Block.Statements))
			}
			result, ok := block.Block.Statements[0].(*ast.ExpressionStatement)
			if !ok {
				t.Fatalf("%s has unexpected statement %T", fn.Name.Value, block.Block.Statements[0])
			}
			body = result.Expression
		}
		bodies[fn.Name.Value] = body
	}
	return bodies
}

func TestScalarFrontendElaboration(t *testing.T) {
	cases := scalarElaborationCorpus()
	var oak strings.Builder
	for _, tc := range cases {
		fmt.Fprintf(&oak, "%s: (x: u%d, y: u%d): u%d = %s\n", tc.name, tc.x, tc.y, tc.body.width, tc.body.oak(0, false))
	}
	comp := New().WithSource("scalar_elaboration.oak", oak.String())
	parsed, err := comp.Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	parsedBodies := scalarFunctionBodies(t, parsed.Root)
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	checkedBodies := scalarFunctionBodies(t, model.Tree.Root)
	var proof strings.Builder
	proof.WriteString("import Oak.ScalarElaboration\nopen Oak.ScalarElaboration Oak.LoweringRefinement\n")
	env := object.NewEnvironment()
	env.SetArithmeticWidths(model.TypeChecker.ArithmeticType)
	if problem, failed := evaluator.Eval(model.Tree.Root, env).(*object.Error); failed {
		t.Fatal(problem.Message)
	}
	inputs := rand.New(rand.NewSource(0x15ca1a2))
	lastX, lastY := 0, 0
	valuations := 0
	for i, tc := range cases {
		if tc.x != lastX || tc.y != lastY {
			if i != 0 {
				fmt.Fprintf(&proof, "end Case%d_%d\n", lastX, lastY)
			}
			fmt.Fprintf(&proof, "namespace Case%d_%d\nabbrev inputs := context [(\"x\", .u%d), (\"y\", .u%d)]\n", tc.x, tc.y, tc.x, tc.y)
			fmt.Fprintf(&proof, "abbrev param_x%d : X (params inputs) sp0 .u%d := .var .u%d \"x\" (by decide)\n", tc.x, tc.x, tc.x)
			fmt.Fprintf(&proof, "abbrev param_y%d : X (params inputs) sp0 .u%d := .var .u%d \"y\" (by decide)\n", tc.y, tc.y, tc.y)
			lastX, lastY = tc.x, tc.y
		}
		parsed, checked := parsedBodies[tc.name], checkedBodies[tc.name]
		if parsed == nil || checked == nil {
			t.Fatalf("missing %s in a compiler tree", tc.name)
		}
		got := scalarAST(t, nil, parsed).surface
		if want := tc.body.surface(); got != want {
			t.Fatalf("%s parses %s as\n%s\nwant %s", tc.name, tc.body.oak(0, false), got, want)
		}
		core := scalarAST(t, model.TypeChecker, checked)
		if core.surface != got || core.width != tc.body.width {
			t.Fatalf("%s checked as %s at u%d, want %s at u%d", tc.name, core.surface, core.width, got, tc.body.width)
		}
		fmt.Fprintf(&proof, "example : elaborate inputs %s = some ⟨.u%d, %s⟩ := by rfl\n", got, core.width, core.core)
		for sample := 0; sample < 3; sample++ {
			x := inputs.Uint64() >> (64 - tc.x)
			y := inputs.Uint64() >> (64 - tc.y)
			want := tc.body.integer(x, y).Uint64()
			call := &ast.InvocationExpression{
				Function:  &ast.Identifier{Value: tc.name},
				Arguments: []ast.Expression{&ast.IntegerLiteral{Value: int64(x)}, &ast.IntegerLiteral{Value: int64(y)}},
			}
			value := evaluator.Eval(call, env)
			integer, ok := value.(*object.Integer)
			if !ok || uint64(integer.Value) != want {
				t.Fatalf("%s(%d, %d) returned %v, exact u%d result %d", tc.name, x, y, value, core.width, want)
			}
			valuations++
			// Concrete values also check the correspondence from Oak's
			// operator spelling to the Lean constructor against math/big.
			if sample == 0 && i%4 == 0 {
				fmt.Fprintf(&proof, "example : (evalX (%s : X (params inputs) sp0 .u%d) (fun n => if n = \"x\" then %d else %d) (fun _ => 0) 0).map BitVec.toNat = some %d := by rfl\n", core.core, core.width, x, y, want)
			}
		}
	}
	fmt.Fprintf(&proof, "end Case%d_%d\n", lastX, lastY)
	t.Logf("%d parsed and checked functions, %d interpreted valuations", len(cases), valuations)
	t.Run("Lean", func(t *testing.T) {
		lake, err := exec.LookPath("lake")
		if err != nil {
			if os.Getenv("OAK_REQUIRE_SCALAR_ELABORATION_LEAN") == "1" {
				t.Fatal("the scalar elaboration check requires lake")
			}
			t.Skip("lake unavailable")
		}
		work := filepath.Join("..", "spec", "lean")
		build := exec.Command(lake, "build", "Oak.ScalarElaboration")
		build.Dir = work
		if out, err := build.CombinedOutput(); err != nil {
			t.Fatalf("building the scalar elaboration proof: %v\n%s", err, out)
		}
		path := filepath.Join(t.TempDir(), "ScalarFrontendCorpus.lean")
		if err := os.WriteFile(path, []byte(proof.String()), 0600); err != nil {
			t.Fatal(err)
		}
		check := exec.Command(lake, "env", "lean", path)
		check.Dir = work
		if out, err := check.CombinedOutput(); err != nil {
			t.Fatalf("checking %d frontend witnesses: %v\n%s", len(cases), err, out)
		}
	})
}
