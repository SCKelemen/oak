package compiler

import (
	"context"
	"fmt"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/codegen/metal/gpu"
	"github.com/SCKelemen/oak/typechecker"
)

// A call in a kernel is what the checker bound it to
// (docs/spec/56-kernels.md section 2, codegen/metal/callee.go).
//
// The float intrinsics are no reserved words: each steps aside for a
// binding of the program under its name (typechecker/floats.go). The C
// realization and the interpreter call the binding. Found on 2026-12-04
// (docs/notes/library-language-requests-2026-11.md, D68): the Metal
// emitter read the callee's spelling, so with a function `min` in the
// program a kernel's `min(x[gid], 3.0)` was the intrinsic on the device,
// 2.25 for an element of 2.25, where the host has the function's 105.25.
// The same for each intrinsic the emitter writes and for a helper's
// function parameter under such a name. A kernel under such a name could
// not be fused, an operator bound to a function under such a name was
// text the device rejects, and a function named `total_order` was refused
// as the intrinsic is.

// kernelIntrinsic is one float intrinsic: how many operands it takes,
// whether it answers a Bool, what it is in Metal, and what it gives for
// 2.25 and for 6.25, with 3.0 as a second operand and 4.0 as a third.
type kernelIntrinsic struct {
	arity     int
	predicate bool
	msl       string
	values    [2]float32
}

// kernelIntrinsics has a row for every float intrinsic of the checker
// (TestEveryFloatIntrinsicHasARowInAKernel). `total_order` is outside the
// kernel subset, and has no Metal.
var kernelIntrinsics = map[string]kernelIntrinsic{
	"sqrt":        {1, false, "precise::sqrt(", [2]float32{1.5, 2.5}},
	"abs":         {1, false, "fabs(", [2]float32{2.25, 6.25}},
	"floor":       {1, false, "floor(", [2]float32{2, 6}},
	"ceil":        {1, false, "ceil(", [2]float32{3, 7}},
	"trunc":       {1, false, "trunc(", [2]float32{2, 6}},
	"round":       {1, false, "round(", [2]float32{2, 6}},
	"round_even":  {1, false, "rint(", [2]float32{2, 6}},
	"copysign":    {2, false, "copysign(", [2]float32{2.25, 6.25}},
	"min":         {2, false, "oak_fmin(", [2]float32{2.25, 3}},
	"max":         {2, false, "oak_fmax(", [2]float32{3, 6.25}},
	"min_num":     {2, false, "fmin(", [2]float32{2.25, 3}},
	"max_num":     {2, false, "fmax(", [2]float32{3, 6.25}},
	"fma":         {3, false, "fma(", [2]float32{10.75, 22.75}},
	"is_nan":      {1, true, "isnan(", [2]float32{0, 0}},
	"is_finite":   {1, true, "isfinite(", [2]float32{1, 1}},
	"is_infinite": {1, true, "isinf(", [2]float32{0, 0}},
	"is_normal":   {1, true, "isnormal(", [2]float32{1, 1}},
	"total_order": {2, true, "", [2]float32{1, 0}},
}

func kernelIntrinsicNames() []string {
	names := make([]string, 0, len(kernelIntrinsics))
	for name := range kernelIntrinsics {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// own is what a function of the program under the intrinsic's name gives
// for 2.25 and 6.25: the sum of its operands and 100, and for a predicate
// whether the first operand is above 5.
func (k kernelIntrinsic) own() [2]float32 {
	if k.predicate {
		return [2]float32{0, 1}
	}
	return [2]float32{2.25 + 100 + float32([]int{0, 3, 7}[k.arity-1]), 6.25 + 100 + float32([]int{0, 3, 7}[k.arity-1])}
}

func (k kernelIntrinsic) parameters() string {
	return strings.Join([]string{"a: f32", "b: f32", "c: f32"}[:k.arity], ", ")
}

func (k kernelIntrinsic) result() string {
	if k.predicate {
		return "Bool"
	}
	return "f32"
}

// body is the body of a function of the program with the intrinsic's
// shape.
func (k kernelIntrinsic) body() string {
	if k.predicate {
		return "a > 5.0"
	}
	return strings.Join([]string{"a", "b", "c"}[:k.arity], " + ") + " + 100.0"
}

// call is a call of name with first as the first operand, as a value of
// f32.
func (k kernelIntrinsic) call(name, first string) string {
	term := name + "(" + strings.Join([]string{first, "3.0", "4.0"}[:k.arity], ", ") + ")"
	if k.predicate {
		return term + " ? 1.0 | 0.0"
	}
	return term
}

// kernelCallee is one kind of callee under an intrinsic's name: the
// declarations before the kernel, the value the kernel stores, and what
// the stored values are.
type kernelCallee struct {
	kind     string
	prefix   string
	declare  func(name string, k kernelIntrinsic) string
	stored   func(name string, k kernelIntrinsic) string
	values   func(k kernelIntrinsic) [2]float32
	emitted  func(name string, k kernelIntrinsic) bool
	inMetal  func(name string, k kernelIntrinsic) (holds, lacks string)
	instance func(name string) string
}

var kernelCallees = []kernelCallee{
	{
		kind: "a function of the program", prefix: "fn_",
		declare: func(name string, k kernelIntrinsic) string {
			return fmt.Sprintf("%s: (%s): %s = %s\n", name, k.parameters(), k.result(), k.body())
		},
		stored:  func(name string, k kernelIntrinsic) string { return k.call(name, "x[gid]") },
		values:  func(k kernelIntrinsic) [2]float32 { return k.own() },
		emitted: func(name string, k kernelIntrinsic) bool { return true },
		inMetal: func(name string, k kernelIntrinsic) (string, string) { return metal.Helper(name) + "(", k.msl },
	},
	{
		kind: "a helper's function parameter", prefix: "param_",
		declare: func(name string, k kernelIntrinsic) string {
			operands := strings.Join([]string{"v", "3.0", "4.0"}[:k.arity], ", ")
			return fmt.Sprintf("bound_%s: (%s): %s = %s\napply_%s: (v: f32, %s: (%s) -> %s effects { }): %s = %s(%s)\n",
				name, k.parameters(), k.result(), k.body(),
				name, name, strings.Join([]string{"f32", "f32", "f32"}[:k.arity], ", "), k.result(), k.result(), name, operands)
		},
		stored: func(name string, k kernelIntrinsic) string {
			term := "apply_" + name + "(x[gid], bound_" + name + ")"
			if k.predicate {
				return term + " ? 1.0 | 0.0"
			}
			return term
		},
		values:  func(k kernelIntrinsic) [2]float32 { return k.own() },
		emitted: func(name string, k kernelIntrinsic) bool { return true },
		inMetal: func(name string, k kernelIntrinsic) (string, string) {
			return "return " + metal.Helper("bound_"+name) + "(", k.msl
		},
		instance: func(name string) string { return metal.Helper("apply_" + name) },
	},
	{
		kind: "the intrinsic", prefix: "intrinsic_",
		declare: func(name string, k kernelIntrinsic) string { return "" },
		stored:  func(name string, k kernelIntrinsic) string { return k.call(name, "x[gid]") },
		values:  func(k kernelIntrinsic) [2]float32 { return k.values },
		emitted: func(name string, k kernelIntrinsic) bool { return k.msl != "" },
		inMetal: func(name string, k kernelIntrinsic) (string, string) { return k.msl, "oak_helper__" },
	},
}

// metalCalls reports whether text holds the given beginning of a call or
// of a name where no longer name ends in it: `floor(` is the intrinsic's
// call, and the end of `oak_helper__floor(` is not.
func metalCalls(text, begins string) bool {
	return regexp.MustCompile(`(^|[^A-Za-z0-9_])` + regexp.QuoteMeta(begins)).MatchString(text)
}

func oakFloat(v float32) string {
	text := strconv.FormatFloat(float64(v), 'f', -1, 32)
	if !strings.Contains(text, ".") {
		text += ".0"
	}
	return text
}

// program is the kind's kernels for the names, one a name, and a main
// that runs each on the host over 2.25 and 6.25 and answers 42, or the
// number of the first name whose kernel stores other values.
func (c kernelCallee) program(names []string) string {
	var declarations, kernels, runs strings.Builder
	tail := "42"
	for n := len(names) - 1; n >= 0; n-- {
		k := kernelIntrinsics[names[n]]
		want := c.values(k)
		tail = fmt.Sprintf("(y_%s[0] == %s && y_%s[1] == %s ? %s | %d)", names[n], oakFloat(want[0]), names[n], oakFloat(want[1]), tail, n+1)
	}
	for _, name := range names {
		k := kernelIntrinsics[name]
		declarations.WriteString(c.declare(name, k))
		fmt.Fprintf(&kernels, "%s%s: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {\n  gid < len(y) ? { y[gid] = %s }\n}\n", c.prefix, name, c.stored(name, k))
		fmt.Fprintf(&runs, "  y_%s: [2]f32 = [0.0, 0.0]\n  %s%s(0, view(&x), span(&y_%s))\n  %s%s(1, view(&x), span(&y_%s))\n", name, c.prefix, name, name, c.prefix, name, name)
	}
	return declarations.String() + kernels.String() + "main: (): i32 {\n  x: [2]f32 = [2.25, 6.25]\n" + runs.String() + "  " + tail + "\n}\n"
}

// names are the intrinsics whose kernel of this kind is in the subset.
func (c kernelCallee) names() []string {
	var names []string
	for _, name := range kernelIntrinsicNames() {
		if c.emitted(name, kernelIntrinsics[name]) {
			names = append(names, name)
		}
	}
	return names
}

// TestEveryFloatIntrinsicHasARowInAKernel holds the table to the
// checker's: an intrinsic it gains has a row here before this file
// passes, and so the rows below.
func TestEveryFloatIntrinsicHasARowInAKernel(t *testing.T) {
	checker := typechecker.FloatIntrinsicNames()
	if got := kernelIntrinsicNames(); strings.Join(got, " ") != strings.Join(checker, " ") {
		t.Fatalf("the rows are of\n%v\nand the checker's float intrinsics are\n%v", got, checker)
	}
}

// TestACallInAKernelIsWhatTheCheckerBoundIt reads the Metal: under the
// name of each float intrinsic a function of the program is called as the
// helper it is, a helper's function parameter as the function bound to
// it, and the intrinsic, where no declaration has the name, as the
// intrinsic.
func TestACallInAKernelIsWhatTheCheckerBoundIt(t *testing.T) {
	for _, c := range kernelCallees {
		t.Run(strings.ReplaceAll(c.kind, " ", "-"), func(t *testing.T) {
			names := c.names()
			result, err := New().WithSource("callee.oak", c.program(names)).EmitMetal().Get()
			if err != nil {
				t.Fatalf("the Metal emitter refuses %s under the names of the float intrinsics: %v", c.kind, err)
			}
			for _, name := range names {
				k := kernelIntrinsics[name]
				text := metalBody(t, result.Source, c.prefix+name)
				if c.instance != nil {
					// The call stands in the instance of the helper for the
					// function bound to its parameter.
					text = regexp.MustCompile(`(?s)static inline \w+ ` + regexp.QuoteMeta(c.instance(name)) + `__\w+\(.*?\n\}\n`).FindString(result.Source)
					if text == "" {
						t.Errorf("%s: the Metal has no instance of the helper %s", name, c.instance(name))
						continue
					}
				}
				holds, lacks := c.inMetal(name, k)
				if !metalCalls(text, holds) {
					t.Errorf("%s as %s: the Metal does not hold %q:\n%s", name, c.kind, holds, text)
				}
				if lacks != "" && metalCalls(text, lacks) {
					t.Errorf("%s as %s: the Metal holds %q:\n%s", name, c.kind, lacks, text)
				}
			}
		})
	}
}

// kernelCalleeRefusals are calls under an intrinsic's name that a kernel
// has no form for, each refused by name where the kernel is declared.
var kernelCalleeRefusals = []struct {
	what, source, want string
}{
	{
		"the intrinsic total_order",
		"k: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {\n  gid < len(y) ? { y[gid] = total_order(x[gid], 3.0) ? 1.0 | 0.0 }\n}\nmain: (): i32 = 0\n",
		"total_order is outside the kernel subset",
	},
	{
		"a top-level binding that holds a function",
		"bound: (a: f32): f32 = a + 100.0\nsqrt: (f32) -> f32 effects { } = bound\nk: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {\n  gid < len(y) ? { y[gid] = sqrt(x[gid]) }\n}\nmain: (): i32 = 0\n",
		"call to sqrt is outside the kernel subset (not a function of the program)",
	},
}

// TestACallAKernelHasNoFormForIsRefusedByName holds the two: the
// intrinsic that is outside the subset, and a call the checker bound to a
// value of the package that is no function. Until 2026-12-04 the emitter
// wrote the intrinsic for the second. No command launched it: the
// initializer of such a binding is refused where the values of a program
// are checked (OAK-T0501).
func TestACallAKernelHasNoFormForIsRefusedByName(t *testing.T) {
	for _, r := range kernelCalleeRefusals {
		if result, err := New().WithSource("refused.oak", r.source).EmitMetal().Get(); err == nil {
			t.Errorf("%s: the kernel is emitted:\n%s", r.what, result.Source)
		} else if !strings.Contains(err.Error(), r.want) {
			t.Errorf("%s: the Metal emitter says\n%v\nwant %q", r.what, err, r.want)
		}
		if _, err := New().WithSource("refused.oak", r.source).Check().Get(); err == nil || !strings.Contains(err.Error(), "OAK-K0101") || !strings.Contains(err.Error(), r.want) {
			t.Errorf("%s: a check that generates nothing says\n%v\nwant OAK-K0101 with %q", r.what, err, r.want)
		}
	}
}

// kernelCalleeOtherProgram holds three more callees under an intrinsic's
// name: a kernel fused into another, an operator the program binds to a
// function (the call is written behind the checker, and carries the
// binding the checker resolved the operator to), and a kernel that is
// launched by that name.
const kernelCalleeOtherProgram = `
Vec: type = struct {
  x: f32
  y: f32
}
operator(+) max: (a: Vec, b: Vec): Vec = Vec { x: a.x + b.x + 100.0, y: a.y + b.y }
both: (p: f32, q: f32): f32 = {
  a: Vec = Vec { x: p, y: q }
  b: Vec = Vec { x: q, y: p }
  c: Vec = a + b
  c.x
}
min: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[gid] + 100.0 }
}
fused: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {
  min(gid, x, y)
}
bound: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {
  gid < len(y) ? { y[gid] = both(x[gid], 3.0) }
}
main: (): i32 {
  x: [2]f32 = [2.25, 6.25]
  y_min: [2]f32 = [0.0, 0.0]
  min(0, view(&x), span(&y_min))
  min(1, view(&x), span(&y_min))
  y_fused: [2]f32 = [0.0, 0.0]
  fused(0, view(&x), span(&y_fused))
  fused(1, view(&x), span(&y_fused))
  y_bound: [2]f32 = [0.0, 0.0]
  bound(0, view(&x), span(&y_bound))
  bound(1, view(&x), span(&y_bound))
  (y_min[0] == 102.25 && y_min[1] == 106.25 ? (y_fused[0] == 102.25 && y_fused[1] == 106.25 ? (y_bound[0] == 105.25 && y_bound[1] == 109.25 ? 42 | 3) | 2) | 1)
}
`

var kernelCalleeOtherRows = []struct {
	kernel string
	values [2]float32
	holds  string
}{
	{"min", [2]float32{102.25, 106.25}, ""},
	{"fused", [2]float32{102.25, 106.25}, "  $H[min]($gid, $x, $#x, $y, $#y, oak_fault);"},
	{"bound", [2]float32{105.25, 109.25}, "$H[both]("},
}

// TestOtherCalleesUnderAnIntrinsicsNameInAKernel reads the Metal of the
// three: the kernel named `min` is fused as the helper it is, and the
// operator's function `max` is called by the helper that adds two
// records.
func TestOtherCalleesUnderAnIntrinsicsNameInAKernel(t *testing.T) {
	result, err := New().WithSource("other.oak", kernelCalleeOtherProgram).EmitMetal().Get()
	if err != nil {
		t.Fatalf("the Metal emitter refuses the program: %v", err)
	}
	for _, r := range kernelCalleeOtherRows {
		if body := metalBody(t, result.Source, r.kernel); !strings.Contains(body, metalText(r.holds)) {
			t.Errorf("the kernel %s: the Metal does not hold %q:\n%s", r.kernel, metalText(r.holds), body)
		}
	}
	for _, want := range []string{"$T[Vec] $c = $H[max]($a, $b, oak_fault);"} {
		if want = metalText(want); !strings.Contains(result.Source, want) {
			t.Errorf("the Metal does not hold %q:\n%s", want, result.Source)
		}
	}
	for _, lacks := range []string{"oak_fmin(oak_id", "oak_fmax(oak_id"} {
		if strings.Contains(result.Source, lacks) {
			t.Errorf("the Metal holds %q, the intrinsic over a name of the program:\n%s", lacks, result.Source)
		}
	}
}

// A call that carries no binding is refused by name
// (docs/spec/56-kernels.md section 2). The operator's call in the program
// above is bound to the function of the package, and the kernel that
// reaches it is emitted by that binding. With the binding taken away
// after the check, as a pass that wrote a call behind the checker without
// saying what it calls would leave it, the call was read as the call of
// the function of the program under its name; nothing says it is one.
func TestACallWithoutABindingInAKernelIsRefusedByName(t *testing.T) {
	model, err := New().WithSource("other.oak", kernelCalleeOtherProgram).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if _, err := metal.Emit(model.Tree.Root, model.TypeChecker); err != nil {
		t.Fatalf("the program as it was checked: %v", err)
	}
	var operators []*ast.InvocationExpression
	walkSyntaxNodes(model.Tree.Root, func(node ast.Node) {
		if call, isCall := node.(*ast.InvocationExpression); isCall {
			if callee, named := call.Function.(*ast.Identifier); named && callee.Value == "max" {
				operators = append(operators, call)
			}
		}
	})
	if len(operators) != 1 {
		t.Fatalf("the checked program holds %d calls of max, want the one the operator's rewrite wrote", len(operators))
	}
	if operators[0].CheckedBinding != ast.CallPackageBinding {
		t.Fatalf("the operator's call is bound to %v, want the function of the package", operators[0].CheckedBinding)
	}
	operators[0].CheckedBinding = ast.CallUnresolved
	const want = "call to max is outside the kernel subset (the checker bound the call to nothing)"
	if result, err := metal.Emit(model.Tree.Root, model.TypeChecker); err == nil {
		t.Errorf("the kernel is emitted with a call that nothing binds:\n%s", result.Source)
	} else if !strings.Contains(err.Error(), want) {
		t.Errorf("the Metal emitter says\n%v\nwant %q", err, want)
	}
}

// TestE2EACallInAKernelIsOneCallOnTheHost runs the kernels through the
// interpreter and the C realization: each stores what the function, the
// bound function or the intrinsic gives.
func TestE2EACallInAKernelIsOneCallOnTheHost(t *testing.T) {
	skipInShort(t)
	programs := map[string]string{"other callees": kernelCalleeOtherProgram}
	for _, c := range kernelCallees {
		programs[c.kind] = c.program(c.names())
	}
	for kind, source := range programs {
		if got := interpretChecked(t, source); got != 42 {
			t.Errorf("%s: interpreted %d, want 42 (a number is the first row with other values)", kind, got)
		}
		if code, abnormal := buildAndRun(t, "kernel_callee", source); abnormal || code != 42 {
			t.Errorf("%s: compiled exit=(%d, abnormal=%v), want 42 (a number is the first row with other values)", kind, code, abnormal)
		}
	}
}

// TestE2EACallInAKernelIsThatCallOnDevice launches every kernel over 2.25
// and 6.25: the device stores what the host has. Until 2026-12-04 it
// stored the intrinsic's value for every function and every function
// parameter under an intrinsic's name.
func TestE2EACallInAKernelIsThatCallOnDevice(t *testing.T) {
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	launch := func(result *metal.Result, kernel, what string, want [2]float32) {
		t.Helper()
		out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, kernel), 2, map[string]gpu.Arg{"x": f32s(2.25, 6.25), "y": f32s(0, 0)})
		if err != nil {
			t.Errorf("%s: %v", what, err)
			return
		}
		if got := readF32s(t, out.Spans["y"]); out.Fault != 0 || len(got) != 2 || got[0] != want[0] || got[1] != want[1] {
			t.Errorf("%s: the device has fault %d and %v, and the host has %v", what, out.Fault, got, want)
		}
	}
	for _, c := range kernelCallees {
		names := c.names()
		result, err := New().WithSource("callee.oak", c.program(names)).EmitMetal().Get()
		if err != nil {
			t.Fatalf("%s: %v", c.kind, err)
		}
		for _, name := range names {
			launch(result, c.prefix+name, name+" as "+c.kind, c.values(kernelIntrinsics[name]))
		}
	}
	result, err := New().WithSource("other.oak", kernelCalleeOtherProgram).EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range kernelCalleeOtherRows {
		launch(result, r.kernel, "the kernel "+r.kernel, r.values)
	}
}
