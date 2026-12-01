package evaluator_test

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// The NaN an operation yields is some NaN (docs/spec/20-types.md section
// 11.3.3). An evaluation that tracks them counts every use of one that is
// not on the allowlist of nan_observation.go; these tests hold the
// allowlist to the interpreter: every use is classified, every allowlisted
// use is the same for every NaN when executed, and code that does not
// know the representation cannot read one silently.

// TestNaNUsesAreClassified holds the table to the interpreter's float
// operations: every operator, every intrinsic of the checker's list, and
// every other use has a row, and there is no row for anything else. A new
// intrinsic without a row fails here, and is observed until it has one.
func TestNaNUsesAreClassified(t *testing.T) {
	want := map[string]bool{}
	for _, list := range [][]string{evaluator.FloatOperators, typechecker.FloatIntrinsicNames(), evaluator.FloatUses} {
		for _, name := range list {
			if want[name] {
				t.Errorf("%q is listed twice", name)
			}
			want[name] = true
			if _, classified := evaluator.NaNUses[name]; !classified {
				t.Errorf("%q is a float operation with no row in nanUses: say whether its result depends on which NaN an operand is", name)
			}
		}
	}
	for name := range evaluator.NaNUses {
		if !want[name] {
			t.Errorf("nanUses has a row for %q, which is no operator, intrinsic, or listed use", name)
		}
	}
	// What the prover's owner keeps off the allowlist, whatever else moves.
	for _, name := range []string{"min_num", "max_num", "copysign", "total_order", evaluator.UseBits, evaluator.UseSimdLane, evaluator.UseStorageConversion, evaluator.UseConstructorStorage} {
		if evaluator.NaNUses[name] != evaluator.NaNObserved {
			t.Errorf("%q must be observed: its result depends on which NaN an operand is", name)
		}
	}
}

// TestFloatConsumersAreClassified reads the interpreter's source: every
// function that takes a value as a *object.Float, by assertion or by a
// type-switch case, is one of the functions below, each of which handles
// an operation's NaN by a row of nanUses. A new consumer fails here until
// it is written down with the row it implements; until then a SomeNaN
// does not reach its float path at all, since it is not a *object.Float.
func TestFloatConsumersAreClassified(t *testing.T) {
	classified := map[string][]string{
		// The two readers every operation goes through.
		"floatOperand":  nil,
		"observedFloat": nil,
		"carry":         nil,
		"evalFloatInfix": {
			"+", "-", "*", "/", "<", "<=", ">", ">=", "==", "!=",
		},
		"evalMinusPrefixOperatorExpression": {evaluator.UseNegate},
		"evalFloatConstructor":              {evaluator.UseConstructorCopy, evaluator.UseConstructorWiden, evaluator.UseConstructorStorage},
		// An intrinsic's argument narrower than the call is widened as
		// f64(x) is; an operation's NaN reaches the intrinsic's own row.
		"evalFloatIntrinsic": {evaluator.UseConstructorWiden},
		// Reached only through evalFloatConversion, which reads an
		// operation's NaN by floatConversionUse first.
		"floatConversion":  {evaluator.UseRoundFloat, evaluator.UseSaturatingInteger, evaluator.UseCheckedInteger, evaluator.UseTruncInteger, evaluator.UseBits, evaluator.UseStorageConversion},
		"valuesEqual":      {evaluator.UseAggregateEqual},
		"evalAssertValues": {evaluator.UseAssert},
		"zeroObjectValue":  {evaluator.UseZero},
		// Asks only whether a global's value is a scalar.
		"observeGlobal": nil,
	}
	found := map[string]bool{}
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	for _, name := range files {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Body == nil {
				continue
			}
			ast.Inspect(fn.Body, func(node ast.Node) bool {
				switch n := node.(type) {
				case *ast.TypeAssertExpr:
					if isFloatPointer(n.Type) {
						found[fn.Name.Name] = true
					}
				case *ast.CaseClause:
					for _, expr := range n.List {
						if isFloatPointer(expr) {
							found[fn.Name.Name] = true
						}
					}
				}
				return true
			})
		}
	}
	for name := range found {
		uses, known := classified[name]
		if !known {
			t.Errorf("%s reads a value as a *object.Float and is not classified: write here which row of nanUses it implements for an operation's NaN", name)
		}
		for _, use := range uses {
			if _, row := evaluator.NaNUses[use]; !row {
				t.Errorf("%s is classified by %q, which has no row in nanUses", name, use)
			}
		}
	}
	for name := range classified {
		if !found[name] {
			t.Errorf("%s no longer reads a *object.Float: remove it from this list", name)
		}
	}
}

func isFloatPointer(expr ast.Expr) bool {
	star, ok := expr.(*ast.StarExpr)
	if !ok {
		return false
	}
	selector, ok := star.X.(*ast.SelectorExpr)
	if !ok || selector.Sel.Name != "Float" {
		return false
	}
	pkg, ok := selector.X.(*ast.Ident)
	return ok && pkg.Name == "object"
}

// nanAudit is one use of a float value, as an Oak function of the operand
// x and a second operand y (unused by the unary uses).
type nanAudit struct {
	use   string
	name  string
	width int // of x and y: 64 or 32
	ret   string
	body  string
}

var nanAudits = []nanAudit{
	{"+", "add", 64, "f64", "x + y"}, {"+", "add_left", 64, "f64", "y + x"}, {"+", "add_single", 32, "f32", "x + y"},
	{"-", "sub", 64, "f64", "x - y"}, {"-", "sub_left", 64, "f64", "y - x"},
	{"*", "mul", 64, "f64", "x * y"}, {"*", "mul_left", 64, "f64", "y * x"},
	{"/", "div", 64, "f64", "x / y"}, {"/", "div_left", 64, "f64", "y / x"}, {"/", "div_single", 32, "f32", "y / x"},
	{"<", "lt", 64, "Bool", "x < y"}, {"<", "lt_left", 64, "Bool", "y < x"},
	{"<=", "le", 64, "Bool", "x <= y"}, {"<=", "le_left", 64, "Bool", "y <= x"},
	{">", "gt", 64, "Bool", "x > y"}, {">", "gt_left", 64, "Bool", "y > x"},
	{">=", "ge", 64, "Bool", "x >= y"}, {">=", "ge_left", 64, "Bool", "y >= x"},
	{"==", "eq", 64, "Bool", "x == y"}, {"==", "eq_self", 64, "Bool", "x == x"}, {"==", "eq_single", 32, "Bool", "y == x"},
	{"!=", "ne", 64, "Bool", "x != y"}, {"!=", "ne_self", 64, "Bool", "x != x"},
	{evaluator.UseNegate, "neg", 64, "f64", "-x"}, {evaluator.UseNegate, "neg_single", 32, "f32", "-x"},
	{"fma", "fma_a", 64, "f64", "fma(x, y, y)"}, {"fma", "fma_b", 64, "f64", "fma(y, x, y)"}, {"fma", "fma_c", 64, "f64", "fma(y, y, x)"}, {"fma", "fma_single", 32, "f32", "fma(y, x, y)"},
	{"sqrt", "root", 64, "f64", "sqrt(x)"}, {"sqrt", "root_single", 32, "f32", "sqrt(x)"},
	{"abs", "magnitude", 64, "f64", "abs(x)"}, {"abs", "magnitude_single", 32, "f32", "abs(x)"},
	{"floor", "down", 64, "f64", "floor(x)"}, {"ceil", "up", 64, "f64", "ceil(x)"}, {"trunc", "toward_zero", 64, "f64", "trunc(x)"},
	{"round", "nearest_away", 64, "f64", "round(x)"}, {"round_even", "nearest_even", 32, "f32", "round_even(x)"},
	{"min", "least", 64, "f64", "min(x, y)"}, {"min", "least_left", 64, "f64", "min(y, x)"}, {"min", "least_single", 32, "f32", "min(x, y)"},
	{"max", "greatest", 64, "f64", "max(x, y)"}, {"max", "greatest_left", 64, "f64", "max(y, x)"},
	{"is_nan", "nan", 64, "Bool", "is_nan(x)"}, {"is_nan", "nan_single", 32, "Bool", "is_nan(x)"},
	{"is_finite", "finite", 64, "Bool", "is_finite(x)"}, {"is_infinite", "infinite", 64, "Bool", "is_infinite(x)"},
	{"is_normal", "normal", 64, "Bool", "is_normal(x)"}, {"is_normal", "normal_single", 32, "Bool", "is_normal(x)"},
	{evaluator.UseConstructorCopy, "same_width", 64, "f64", "f64(x)"}, {evaluator.UseConstructorCopy, "same_width_single", 32, "f32", "f32(x)"},
	{evaluator.UseConstructorWiden, "widen", 32, "f64", "f64(x)"},
	{evaluator.UseRoundFloat, "narrow", 64, "f32", "f32_round_f64(x)"},
	{evaluator.UseSaturatingInteger, "saturate", 64, "i32", "i32_saturating_f64(x)"}, {evaluator.UseSaturatingInteger, "saturate_single", 32, "u8", "u8_saturating_f32(x)"},
	{evaluator.UseCheckedInteger, "checked", 64, "i32", "i32_checked_f64(x) ? | .Ok(v) => v | .Err(e) => i32(-1)"},
	{evaluator.UseTruncInteger, "truncate", 64, "i32", "i32_trunc_f64(x)"},
	{evaluator.UseAggregateEqual, "record_eq", 64, "Bool", "mk(x) == mk(y)"}, {evaluator.UseAggregateEqual, "record_eq_self", 64, "Bool", "mk(x) == mk(x)"},
	{evaluator.UseAggregateEqual, "record_ne", 64, "Bool", "mk(x) != mk(y)"}, {evaluator.UseAggregateEqual, "record_ne_left", 64, "Bool", "mk(y) != mk(x)"},
	{evaluator.UseAggregateEqual, "sum_eq", 64, "Bool", "some(x) == some(x)"}, {evaluator.UseAggregateEqual, "sum_ne", 64, "Bool", "some(y) != some(x)"},
	{evaluator.UseAssert, "asserted_ne", 64, "Bool", "asserted_ne(x, y)"}, {evaluator.UseAssert, "asserted_eq", 64, "Bool", "asserted_eq(x, y)"},
	{evaluator.UseZero, "wipe", 64, "f64", "wiped(x)"},
	{evaluator.UseNoFloat, "from_integer", 64, "f64", "f64_round_i32(i32(7))"}, {evaluator.UseNoFloat, "from_pattern", 64, "f64", "f64_bits_u64(u64(0x7FF0000000000001))"},

	// Observed: an evaluation that tracks NaNs must count each.
	{evaluator.UseBits, "bits", 64, "u64", "u64_bits_f64(x)"}, {evaluator.UseBits, "bits_single", 32, "u32", "u32_bits_f32(x)"},
	{"copysign", "sign_from", 64, "f64", "copysign(y, x)"}, {"copysign", "sign_onto", 64, "f64", "copysign(x, y)"},
	{"total_order", "ordered", 64, "Bool", "total_order(y, x)"}, {"total_order", "ordered_left", 64, "Bool", "total_order(x, y)"},
	{"min_num", "least_number", 64, "f64", "min_num(x, y)"}, {"min_num", "least_number_left", 64, "f64", "min_num(y, x)"},
	{"max_num", "greatest_number", 64, "f64", "max_num(x, y)"}, {"max_num", "greatest_number_left", 64, "f64", "max_num(y, x)"},
	{evaluator.UseStorageConversion, "to_half", 32, "u16", "u16_bits_f16(f16_round_f32(x))"},
	{evaluator.UseStorageConversion, "to_fp8", 32, "u8", "u8_bits_f8e5m2(f8e5m2_round_f32(x))"},
	{evaluator.UseSimdLane, "lane", 64, "f64", "simd.extract_f64x2(simd.splat_f64x2(x), 0)"},
	{evaluator.UseSimdLane, "lane_insert", 32, "f32", "simd.extract_f32x4(simd.insert_f32x4(simd.splat_f32x4(y), 1, x), 1)"},
}

const nanAuditPrelude = `
R: type = struct { x: f64, n: u8 }
Maybe: type = | Some: f64 | None
Result[T, E]: type = Ok: T | Err: E
Overflow: type = | Overflow
mk: (x: f64): R {
  r: R
  r.x = x
  r.n = u8(1)
  r
}
some: (x: f64): Maybe {
  m: Maybe = .Some(x)
  m
}
asserted_ne: (x: f64, y: f64): Bool {
  assert_ne(x, y)
  true
}
asserted_eq: (x: f64, y: f64): Bool {
  assert_eq(x, y)
  true
}
wiped: (x: f64): f64 {
  a: [1]f64 = [1]f64{x}
  volatile_zero(span(&a))
  a[0]
}
`

// nanPatterns is a spread of NaNs of the width: both signs, quiet and
// signaling, the least payload, an alternating one, and the greatest.
func nanPatterns(width int) []object.Object {
	var out []object.Object
	for _, sign := range []uint64{0, 1} {
		for _, quiet := range []uint64{0, 1} {
			if width == 32 {
				for _, payload := range []uint32{1, 0x155555, 0x3FFFFF} {
					bits := uint32(sign)<<31 | 0x7F800000 | uint32(quiet)<<22 | payload
					out = append(out, &object.Float{Value: object.Float32FromBits(bits), Bits: 32})
				}
				continue
			}
			for _, payload := range []uint64{1, 0x5555555555555, 0x7FFFFFFFFFFFF} {
				bits := sign<<63 | 0x7FF0000000000000 | quiet<<51 | payload
				out = append(out, &object.Float{Value: math.Float64frombits(bits), Bits: 64})
			}
		}
	}
	return out
}

// outcome spells a result up to its own NaN identity: every NaN is "NaN".
func outcome(result object.Object) string {
	switch v := result.(type) {
	case *object.Float:
		if v.Value != v.Value {
			return "NaN"
		}
		return fmt.Sprintf("%#x", math.Float64bits(v.Value))
	case object.SomeNaN:
		return "NaN"
	case *object.Error:
		return "error: " + v.Message
	}
	return result.Inspect()
}

// TestNaNAllowlistIsNaNIndependent executes every row of nanUses. For an
// allowlisted use, over NaNs of both signs, quiet and signaling, and three
// payloads, beside several second operands, the result is one outcome up
// to the result's own NaN identity; under tracking the same use of an
// operation's NaN gives that outcome, counts nothing, and — for a carried
// use — yields a NaN that is still held as some NaN. For an observed use,
// tracking counts.
func TestNaNAllowlistIsNaNIndependent(t *testing.T) {
	var src strings.Builder
	src.WriteString(nanAuditPrelude)
	for _, audit := range nanAudits {
		float := fmt.Sprintf("f%d", audit.width)
		fmt.Fprintf(&src, "use_%s: (x: %s, y: %s): %s = %s\n", audit.name, float, float, audit.ret, audit.body)
	}
	src.WriteString("main: (): i32 = 0\n")
	model, err := compiler.New().WithSource("audit.oak", src.String()).Check().Get()
	if err != nil {
		t.Fatalf("check: %v\n%s", err, src.String())
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("load: %s", failed.Message)
	}

	audited := map[string]bool{}
	for _, audit := range nanAudits {
		audited[audit.use] = true
		class, classified := evaluator.NaNUses[audit.use]
		if !classified {
			t.Errorf("%s audits %q, which has no row", audit.name, audit.use)
			continue
		}
		fn, found := env.Get("use_" + audit.name)
		if !found {
			t.Fatalf("use_%s did not load", audit.name)
		}
		others := []object.Object{
			&object.Float{Value: 1, Bits: audit.width},
			&object.Float{Value: math.Copysign(0, -1), Bits: audit.width},
			&object.Float{Value: math.Inf(1), Bits: audit.width},
			&object.Float{Value: -2.5, Bits: audit.width},
			nanPatterns(audit.width)[4],
		}
		for _, other := range others {
			// Every NaN, untracked: the interpreter on the pattern itself.
			outcomes := map[string]bool{}
			var first string
			for _, pattern := range nanPatterns(audit.width) {
				got := outcome(evaluator.Apply(fn, []object.Object{pattern, other}))
				if len(outcomes) == 0 {
					first = got
				}
				outcomes[got] = true
			}
			if class != evaluator.NaNObserved && len(outcomes) != 1 {
				t.Errorf("%s (%s, row %q) is allowlisted and its result depends on which NaN x is, beside y = %s: %v", audit.name, audit.body, audit.use, other.Inspect(), keys(outcomes))
			}
			// The same use of an operation's NaN, tracked.
			for _, pattern := range nanPatterns(audit.width) {
				nans := &object.NaNs{}
				some := nans.Some(pattern.(*object.Float))
				if _, held := some.(object.SomeNaN); !held {
					t.Fatalf("a NaN under a record is not held as some NaN")
				}
				result := evaluator.ApplyTrackingNaNs(fn, []object.Object{some, other}, nans)
				switch class {
				case evaluator.NaNObserved:
					if nans.Observed() == 0 {
						t.Errorf("%s (%s, row %q) is observed and counted nothing beside y = %s", audit.name, audit.body, audit.use, other.Inspect())
					}
					continue
				case evaluator.NaNCarried:
					if _, held := result.(object.SomeNaN); !held {
						t.Errorf("%s (%s, row %q) is carried and its result is %s (%T), not some NaN", audit.name, audit.body, audit.use, outcome(result), result)
					}
				}
				if nans.Observed() != 0 {
					t.Errorf("%s (%s, row %q) is allowlisted and counted %d observations", audit.name, audit.body, audit.use, nans.Observed())
				}
				if got := outcome(result); got != first {
					t.Errorf("%s (%s): tracked %s, untracked %s, beside y = %s", audit.name, audit.body, got, first, other.Inspect())
				}
			}
		}
	}

	// The row no Oak expression spells.
	for _, width := range []int{32, 64} {
		for _, pattern := range nanPatterns(width) {
			nans := &object.NaNs{}
			some := nans.Some(pattern.(*object.Float))
			if got, want := some.Inspect(), pattern.Inspect(); got != want || got != "NaN" {
				t.Errorf("Inspect of some NaN is %q and of the pattern %q, want NaN for both", got, want)
			}
			if nans.Observed() != 0 {
				t.Errorf("Inspect counted %d observations", nans.Observed())
			}
		}
	}
	audited[evaluator.UseInspect] = true
	// A storage format is read by the constructor: f32(f16) of some NaN.
	audited[evaluator.UseConstructorStorage] = constructorStorageObserves(t)

	var missing []string
	for use := range evaluator.NaNUses {
		if !audited[use] {
			missing = append(missing, use)
		}
	}
	sort.Strings(missing)
	if len(missing) != 0 {
		t.Errorf("rows of nanUses with no execution in this audit: %q", missing)
	}
}

// constructorStorageObserves runs f32 over an f16 that is some NaN: the
// storage formats define the NaN their conversions yield from the
// operand's, so the constructor reads it.
func constructorStorageObserves(t *testing.T) bool {
	t.Helper()
	model, err := compiler.New().WithSource("storage.oak", "widen: (h: f16): f32 = f32(h)\nmain: (): i32 = 0\n").Check().Get()
	if err != nil {
		t.Fatalf("check: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	evaluator.Eval(model.Tree.Root, env)
	fn, _ := env.Get("widen")
	nans := &object.NaNs{}
	half := nans.Some(&object.Float{Value: object.Float32FromBits(0x7FA00000), Bits: 16, Format: "f16"})
	result := evaluator.ApplyTrackingNaNs(fn, []object.Object{half}, nans)
	if outcome(result) != "NaN" {
		t.Errorf("f32 of an f16 NaN is %s", outcome(result))
	}
	if nans.Observed() == 0 {
		t.Errorf("f32 of an f16 that is some NaN counted nothing")
	}
	return true
}

func keys(set map[string]bool) []string {
	var out []string
	for key := range set {
		out = append(out, key)
	}
	sort.Strings(out)
	return out
}

// TestSomeNaNFailsClosed is what code that does not know the
// representation gets: no *object.Float, no identity, no hash, and from
// the two methods of every object nothing that tells which NaN it is.
func TestSomeNaNFailsClosed(t *testing.T) {
	nans := &object.NaNs{}
	pattern := &object.Float{Value: math.Float64frombits(0xFFF0000000000001), Bits: 64}
	some := nans.Some(pattern)
	if _, isFloat := some.(*object.Float); isFloat {
		t.Fatal("some NaN is a *object.Float: code that reads floats would read its pattern uncounted")
	}
	if nans.Yielded() != 1 {
		t.Errorf("the record yielded %d NaNs, want 1", nans.Yielded())
	}
	panics := func(name string, use func()) {
		t.Helper()
		defer func() {
			stopped := recover()
			if stopped == nil {
				t.Errorf("%s answered for some NaN instead of stopping", name)
				return
			}
			if !strings.Contains(fmt.Sprint(stopped), "object.SomeNaN") {
				t.Errorf("%s stopped with %v, which does not name object.SomeNaN: the prover recovers by that name", name, stopped)
			}
		}()
		use()
	}
	other := nans.Some(pattern)
	panics("identity", func() { _ = some == other })
	panics("a map key", func() { _ = map[object.Object]bool{some: true} })
	panics("an unchecked assertion", func() { _ = some.(*object.Float) })
	if some.Type() != object.FLOAT_OBJ || some.Inspect() != "NaN" {
		t.Errorf("some NaN is a %s printed %q, want FLOAT and NaN", some.Type(), some.Inspect())
	}
	if nans.Observed() != 0 {
		t.Errorf("%d observations before any read", nans.Observed())
	}
	// The one way to the pattern counts, in the NaN's record and in the
	// reader's when that is another.
	reader := &object.NaNs{}
	if got := some.(object.SomeNaN).Observe(reader); got != pattern {
		t.Errorf("Observe returned another pattern")
	}
	if nans.Observed() != 1 || reader.Observed() != 1 {
		t.Errorf("Observe counted %d in the NaN's record and %d in the reader's, want 1 and 1", nans.Observed(), reader.Observed())
	}
	// Without a record an operation's NaN is the Float, at no cost.
	var none *object.NaNs
	if got := none.Some(pattern); got != object.Object(pattern) {
		t.Errorf("a nil record did not return the Float itself")
	}
	if number := (&object.Float{Value: 1, Bits: 64}); nans.Some(number) != object.Object(number) {
		t.Errorf("a number under a record is not the Float itself")
	}
}

// TestNaNRolesCoverTheTable holds the source-level view of the table
// (NaNRoleOf, which the Lean guard reads by) to the table: every carried
// use is a mint or a copy and not both, every mint has a row, a use with
// no row does both, and the roles of the names a call can spell are the
// table's.
func TestNaNRolesCoverTheTable(t *testing.T) {
	for use, class := range evaluator.NaNUses {
		mints, copies := evaluator.NaNMints[use], evaluator.NaNCopies[use]
		if class == evaluator.NaNCarried && mints == copies {
			t.Errorf("%q is carried and is a mint: %v, a copy: %v; say which one", use, mints, copies)
		}
		if class == evaluator.NaNConstant && (mints || copies) {
			t.Errorf("%q yields one value for every NaN and is listed as a mint or a copy", use)
		}
		role := evaluator.NaNRoleOf(use)
		if role.Observes != (class == evaluator.NaNObserved) || role.Mints != mints {
			t.Errorf("%q: role %+v does not follow its row", use, role)
		}
	}
	for use := range evaluator.NaNMints {
		if _, row := evaluator.NaNUses[use]; !row {
			t.Errorf("%q is a mint with no row in nanUses", use)
		}
	}
	for use := range evaluator.NaNCopies {
		if _, row := evaluator.NaNUses[use]; !row {
			t.Errorf("%q is a copy with no row in nanUses", use)
		}
	}
	if role := evaluator.NaNRoleOf("a use nobody listed"); !role.Mints || !role.Observes {
		t.Errorf("an unclassified use has role %+v, want both", role)
	}
	// Every intrinsic is a call the classification knows, with its row's
	// role; and the spellings of conversions land on rows.
	for _, name := range typechecker.FloatIntrinsicNames() {
		role, known := evaluator.NaNRoleOfCall(name)
		if !known || role != evaluator.NaNRoleOf(name) {
			t.Errorf("the call %s has role %+v (known %v), its row says %+v", name, role, known, evaluator.NaNRoleOf(name))
		}
	}
	calls := map[string]evaluator.NaNRole{
		"u64_bits_f64":      {Observes: true},
		"u32_bits_f32":      {Observes: true},
		"f64_bits_u64":      {},
		"f64_round_i32":     {},
		"f32_round_f64":     {Mints: true},
		"u8_saturating_f64": {},
		"i32_checked_f32":   {},
		"i32_trunc_f64":     {},
		"f16_round_f32":     {Mints: true, Observes: true},
		"u16_bits_f16":      {Observes: true},
		"f16_bits_u16":      {},
		"f64":               {Mints: true},
		"u8":                {},
		"u8_trunc_u32":      {},
		"u8_saturating_add": {},
		"copysign":          {Observes: true},
		"total_order":       {Observes: true},
		"min_num":           {Mints: true, Observes: true},
		"abs":               {},
		"is_nan":            {},
		"sqrt":              {Mints: true},
		"assert_eq":         {},
		"len":               {},
		"view":              {},
		"atomic_load":       {},
	}
	for name, want := range calls {
		role, known := evaluator.NaNRoleOfCall(name)
		if !known {
			if name == "atomic_load" {
				continue // spelled otherwise in this toolchain
			}
			t.Errorf("the call %s is not one the classification knows", name)
			continue
		}
		if role != want {
			t.Errorf("the call %s has role %+v, want %+v", name, role, want)
		}
	}
	if _, known := evaluator.NaNRoleOfCall("some_program_function"); known {
		t.Errorf("a name the interpreter gives no meaning is reported as known")
	}
}
