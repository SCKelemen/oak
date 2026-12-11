package compiler

import (
	"errors"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/typechecker"
)

func TestInlinePreservesSourceCallObligations(t *testing.T) {
	const pair = "pair: (first: [*]u8, second: [*]u8): i32 = 42\n"
	for _, test := range []struct{ name, src, code string }{
		{"unused writable arguments", pair + "probe: (v: [*]u8): i32 = pair(v, v)", "OAK-B0108"},
		{"suspended unused argument", "inspect: (x: [*]u8): i32 = 42\nprobe: (v: [*]u8): i32 { child: [*]u8 = v[0:1]; inspect(v) }", "OAK-B0107"},
		// A function declared under a builtin's name is what a call of the
		// name means (docs/spec/83-modules.md section 3.4): a call that fits
		// the builtin and not the function is refused, before and after
		// inlining, as a wrong call of the function.
		{"arity of a function named like a builtin", "len: (a: i32, b: i32): i32 = 42\nprobe: (v: []u8): i32 = len(v)", "OAK-T1201"},
	} {
		t.Run(test.name, func(t *testing.T) {
			comp := New().WithSource("original.oak", test.src+"\nmain: (): i32 = 42")
			_, plain := comp.Check().Get()
			_, emitted := comp.EmitC().Get()
			var source, optimized *DiagnosticError
			if !errors.As(plain, &source) || !errors.As(emitted, &optimized) {
				t.Fatalf("source check = %v, optimized emission = %v", plain, emitted)
			}
			if len(source.Diagnostics) == 0 || len(optimized.Diagnostics) == 0 {
				t.Fatalf("missing source diagnostic: %v, %v", plain, emitted)
			}
			a, b := source.Diagnostics[0], optimized.Diagnostics[0]
			if a.Code != test.code || b.Code != a.Code || b.Range != a.Range || optimized.Phase != source.Phase {
				t.Fatalf("source (%s, %s, %v), optimized (%s, %s, %v)", source.Phase, a.Code, a.Range, optimized.Phase, b.Code, b.Range)
			}
		})
	}
}

const disjointInlineSpans = `
peek: (left: [*]u8, right: [*]u8): u8 = left[0] + right[0]
main: (): i32 {
  data: [2]u8 = [2]u8{20, 22}
  all: [*]u8 = span(&data)
  left: [*]u8 = all[0:1]
  right: [*]u8 = all[1:2]
  i32(peek(left, right))
}
`

func TestInlineUsesCheckedFunctionBinding(t *testing.T) {
	for _, test := range []struct {
		name, src, helper string
		inlined           bool
		want              int64
	}{
		{"disjoint writable arguments", disjointInlineSpans, "peek", true, 42},
		{"shadowable float intrinsic", "abs: (v: i32): i32 = v + 1\nmain: (): i32 = abs(41)", "abs", true, 42},
		// A function declared under a builtin's name is the binding of every
		// call of that name in its package, as a value and as a callee
		// (docs/spec/83-modules.md section 3.4): the builtin `len` would
		// give 3 here.
		{"function named like a builtin, as a value", `len: (data: [*]u8): u32 = 21
main: (): i32 {
  buffer: [3]u8
  data: [*]u8 = span(&buffer)
  f := len
  i32_bits_u32(f(data) + len(data))
}`, "len", false, 42},
		{"function named like a builtin", `len: (data: [*]u8): u32 = 42
main: (): i32 {
  buffer: [3]u8
  data: [*]u8 = span(&buffer)
  i32_bits_u32(len(data))
}`, "len", true, 42},
	} {
		t.Run(test.name, func(t *testing.T) {
			comp := New().WithSource("binding.oak", test.src)
			report, err := comp.Optimizations().Get()
			if err != nil {
				t.Fatal(err)
			}
			_, inlined := decision(report, OptimizationInlineLeaf, opt.Passed, "main", "inlined "+test.helper+" ")
			if inlined != test.inlined {
				t.Fatalf("inlined %s = %t, want %t", test.helper, inlined, test.inlined)
			}
			if v := interpretChecked(t, test.src); v != test.want {
				t.Fatalf("interpreter returned %d, want %d", v, test.want)
			}
			exit, abnormal := buildAndRun(t, "inline_binding", test.src)
			if abnormal || int64(exit) != test.want {
				t.Fatalf("executable returned (%d,%t), want %d", exit, abnormal, test.want)
			}
		})
	}
}

func TestInlineOnlyRequestsSourceValidationForProposedSplices(t *testing.T) {
	for _, test := range []struct {
		name, source string
		checks       int
		unchanged    bool
	}{
		{"no proposal", "main: (): i32 = 42", 0, false},
		{"intrinsic selected", "len: (s: []u8): u32 = 42\nread: (v: []u8): u32 = len(v)\nmain: (): i32 = 42", 1, true},
		{"helper selected", disjointInlineSpans, 1, false},
	} {
		t.Run(test.name, func(t *testing.T) {
			comp := New().WithSource("validation.oak", test.source)
			tree, err := comp.Parse().Get()
			if err != nil {
				t.Fatal(err)
			}
			before := stats.Snapshot()
			factory := func() *typechecker.TypeChecker { return typechecker.New(object.NewEnvironment()) }
			checkTypes := func(tc *typechecker.TypeChecker, root *ast.Program) { tc.CheckProgram(root) }
			_, checked, err := comp.inlineCheckedCalls(tree, factory, checkTypes, nil)
			checks, _ := stats.Snapshot().Since(before).Value("type-checks")
			if err != nil || checks != uint64(test.checks) || (checked.unchanged != nil) != test.unchanged {
				t.Fatalf("source checks = %d, reusable model = %t, error = %v", checks, checked.unchanged != nil, err)
			}
		})
	}
}

func TestInlineReportsSourceWarningOnce(t *testing.T) {
	const src = `one: (): i32 = 1
initial: i32 = one()
main: (): i32 = one()`
	comp := New().WithSource("warning.oak", src)
	warnings := 0
	observe := func(d *diagnostic.Diagnostic) {
		if d.Code == typechecker.CodeGlobalInitializerNotConstant {
			warnings++
		}
	}
	report, err := comp.WithDiagnosticSink(observe).Optimizations().Get()
	if err != nil || warnings != 1 {
		t.Fatalf("warnings = %d, error = %v", warnings, err)
	}
	if _, ok := decision(report, OptimizationInlineLeaf, opt.Passed, "main", "inlined one "); !ok {
		t.Fatal("main must exercise both source and optimized checking")
	}
	_, err = comp.WithProfile("strict").Optimizations().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || len(rejected.Diagnostics) != 1 || rejected.Diagnostics[0].Code != typechecker.CodeGlobalInitializerNotConstant {
		t.Fatalf("strict source warning = %v", err)
	}
}

func BenchmarkInlineSourceValidation(b *testing.B) {
	for _, test := range []struct{ name, source string }{
		{"no-rewrite", "main: (): i32 = 42"},
		{"disjoint-spans", disjointInlineSpans},
		{"guarded-helpers", inlineHelperProgram},
	} {
		b.Run(test.name, func(b *testing.B) {
			comp := New().WithSource("bench.oak", test.source)
			b.ReportAllocs()
			for b.Loop() {
				if _, err := comp.EmitC().Get(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkInlineProjectEmission(b *testing.B) {
	for _, project := range []struct{ name, dir string }{
		{"kernels", "../benchmarks/kernels/oak"},
		{"modules", "../examples/modules"},
	} {
		b.Run(project.name, func(b *testing.B) {
			comp := New().WithPackageDir(project.dir)
			b.ReportAllocs()
			for b.Loop() {
				if _, err := comp.EmitC().Get(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
