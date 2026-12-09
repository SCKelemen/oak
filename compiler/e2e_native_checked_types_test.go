package compiler

import (
	"fmt"
	"math"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/typechecker"
)

// The checker's record in the verifier (asm.Function.CheckedTypes;
// docs/spec/94-assembler.md, "The checker's types in the verifier"). The
// bodies the Oak side declined without the record — an operand the checker
// types by its context (asm.TestVerifyConditionalTypedByItsContext) — are
// lowered by the native lane, which always read the checker, and are now
// judged by a verifier that reads it too: each must be proven, and compute
// the language's value at run time. asm's
// TestVerifyCheckedTypesDecideContextTypedOperands holds the other half:
// with the same record attached, machine code computing the reading the
// Oak side used to guess is not proven.
func TestE2ENativeCheckedTypesProveContextTypedOperands(t *testing.T) {
	// Native lowering and its execution need an AArch64 host: the x86-64 CI
	// shards have no native lane, so no native verdict is produced there.
	requireArm64Host(t)
	bools := []bool{false, true}
	u8s := []uint8{0, 1, 33, 100, 127, 128, 200, 255}
	u32s := []uint32{0, 1, 255, 65536, 4294967293, 4294967295}
	f32s := []float32{1, -0.1, 2.5, 1e20, -3.5e-12, 16777216}
	f32 := func(v float32) string { return fmt.Sprintf("f32_bits_u32(u32(0x%x))", math.Float32bits(v)) }
	f64bits := func(call string, want float64) string {
		return fmt.Sprintf("(u64_bits_f64(%s) == u64(0x%x) ? 0 | 1)", call, math.Float64bits(want))
	}
	eq := func(call, want string) string { return fmt.Sprintf("(%s == %s ? 0 | 1)", call, want) }
	for _, c := range []struct {
		name, decl string
		checks     func() []string
	}{
		{"negated conditional", "f: (a: u8, b: Bool): u16 = -(b ? a | a)", func() (out []string) {
			for _, a := range u8s {
				for _, b := range bools {
					out = append(out, eq(fmt.Sprintf("f(u8(%d), %t)", a, b), fmt.Sprintf("u16(%d)", -uint16(a))))
				}
			}
			return
		}},
		{"complemented conditional", "f: (a: u8, b: Bool): u32 = ^(b ? a | a)", func() (out []string) {
			for _, a := range u8s {
				for _, b := range bools {
					out = append(out, eq(fmt.Sprintf("f(u8(%d), %t)", a, b), fmt.Sprintf("u32(%d)", ^uint32(a))))
				}
			}
			return
		}},
		{"conditional left of a sum", "f: (a: u32, d: u8, c: Bool): u64 = (c ? d | d) + a", func() (out []string) {
			for _, a := range u32s {
				for _, d := range u8s {
					out = append(out, eq(fmt.Sprintf("f(u32(%d), u8(%d), %t)", a, d, d%2 == 0), fmt.Sprintf("u64(%d)", uint64(d)+uint64(a))))
				}
			}
			return
		}},
		{"conditional left of a shift", "f: (a: u8, c: Bool): u64 = (c ? a | a) << 4", func() (out []string) {
			for _, a := range u8s {
				for _, b := range bools {
					out = append(out, eq(fmt.Sprintf("f(u8(%d), %t)", a, b), fmt.Sprintf("u64(%d)", uint64(a)<<4)))
				}
			}
			return
		}},
		{"conditional of literals", "f: (c: Bool, x: u8): u32 = (c ? 200 | 100) + x", func() (out []string) {
			for _, x := range u8s {
				out = append(out, eq(fmt.Sprintf("f(true, u8(%d))", x), fmt.Sprintf("u32(%d)", 200+uint32(x))))
				out = append(out, eq(fmt.Sprintf("f(false, u8(%d))", x), fmt.Sprintf("u32(%d)", 100+uint32(x))))
			}
			return
		}},
		// The post-check canonical rewrites (compiler/canonical_integer.go)
		// put a context-typed operand in its parent's slot; the operand
		// keeps its own entry in the record.
		{"canonicalized negation", "f: (a: u8, b: Bool): u16 = -(b ? a | a) + 0", func() (out []string) {
			for _, a := range u8s {
				for _, b := range bools {
					out = append(out, eq(fmt.Sprintf("f(u8(%d), %t)", a, b), fmt.Sprintf("u16(%d)", -uint16(a))))
				}
			}
			return
		}},
		{"canonicalized conditional in a sum", "f: (a: u32, d: u8, c: Bool): u64 = (c ? d | d) * 1 + a", func() (out []string) {
			for _, a := range u32s {
				for _, d := range u8s {
					out = append(out, eq(fmt.Sprintf("f(u32(%d), u8(%d), %t)", a, d, d%2 == 0), fmt.Sprintf("u64(%d)", uint64(d)+uint64(a))))
				}
			}
			return
		}},
		{"conditional of float literals", "f: (c: Bool, b: f32): f64 = (c ? 0.1 | 2.5) - b", func() (out []string) {
			for _, b := range f32s {
				out = append(out, f64bits(fmt.Sprintf("f(true, %s)", f32(b)), 0.1-float64(b)))
				out = append(out, f64bits(fmt.Sprintf("f(false, %s)", f32(b)), 2.5-float64(b)))
			}
			return
		}},
	} {
		t.Run(c.name, func(t *testing.T) {
			checks := c.checks()
			source := fmt.Sprintf("%s\n\nmain: (): i32 {\n  %s\n}\n", c.decl, strings.Join(checks, " +\n  "))
			var msgs []string
			comp := New().WithSource("checked.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			model, err := comp.SemanticModel().Get()
			if err != nil {
				t.Fatalf("the native lane must build %s: %v\n%s", c.decl, err, strings.Join(msgs, "\n"))
			}
			verdict, lowered := model.NativeVerdicts["f"]
			if !lowered {
				t.Fatalf("%s was not lowered natively\n%s", c.decl, strings.Join(msgs, "\n"))
			}
			if verdict.Kind != asm.VerdictProven {
				t.Errorf("%s: want proven with the checker's types, got %s: %s", c.decl, verdict.Kind, verdict.Message)
			}
			if failures, abnormal := runNativeLane(t, "checked", source); abnormal || failures != 0 {
				t.Errorf("%d of %d rows computed the wrong value on the native lane (abnormal exit: %v)\n%s", failures, len(checks), abnormal, source)
			}
		})
	}
}

// checkedTypesProgram checks a program and returns its functions with the
// checker's record of them.
func checkedTypesProgram(t *testing.T, source string) (map[string]*ast.FunctionStatement, *typechecker.TypeEnvironment) {
	t.Helper()
	model, err := New().WithSource("key.oak", source).Check().Get()
	if err != nil {
		t.Fatalf("check: %v\n%s", err, source)
	}
	functions := map[string]*ast.FunctionStatement{}
	for _, statement := range model.Tree.Root.Statements {
		if fn, ok := statement.(*ast.FunctionStatement); ok && fn.Name != nil {
			functions[fn.Name.Value] = fn
		}
	}
	return functions, checkedTypesOf(model.TypeChecker)
}

// The verdict key covers what the verifier reads of the checker's record
// (verdictCacheKeyChecked). Two functions of one text whose expressions the
// checker typed differently — here a name that is a u8 in one program and
// a u16 in the other — must not share a verdict, whether the difference is
// in the function or in a callee it reaches; and the key does not depend
// on which parse of a program the record is of.
func TestVerdictCacheKeyCoversCheckedTypes(t *testing.T) {
	program := func(width string) string {
		return fmt.Sprintf("k: %s = 7\n\nleaf: (x: u64): u64 = x + u64(k)\n\nroot: (x: u64): u64 = leaf(x) + u64(1)\n\nmain: (): i32 {\n  0\n}\n", width)
	}
	digest := strings.Repeat("c", 64)
	narrow, narrowTypes := checkedTypesProgram(t, program("u8"))
	again, againTypes := checkedTypesProgram(t, program("u8"))
	wide, wideTypes := checkedTypesProgram(t, program("u16"))
	key := func(functions map[string]*ast.FunctionStatement, types *typechecker.TypeEnvironment, name string) string {
		machine := &asm.Function{Name: name, Arch: asm.ArchArm64, Signature: functions[name], CheckedTypes: types}
		return verdictCacheKeyFor(digest, machine, functions[name], functions, "")
	}
	for _, name := range []string{"leaf", "root"} {
		if narrow[name].String() != wide[name].String() {
			t.Fatalf("%s must have one text in both programs:\n%s\n%s", name, narrow[name], wide[name])
		}
		// Without the record the key is of the text, and the two share it
		// (the declarations, which a build keys too, are left out here).
		if key(narrow, nil, name) != key(wide, nil, name) {
			t.Fatalf("%s: equal text, no record: the keys must agree", name)
		}
		if key(narrow, narrowTypes, name) == key(wide, wideTypes, name) {
			t.Errorf("%s: one text, k a u8 in one program and a u16 in the other: the verdict key is shared", name)
		}
		if key(narrow, narrowTypes, name) != key(again, againTypes, name) {
			t.Errorf("%s: one program checked twice: the verdict keys differ", name)
		}
		if key(narrow, narrowTypes, name) == key(narrow, nil, name) {
			t.Errorf("%s: a verdict reached with the record shares a key with one reached without it", name)
		}
		// The pass's precomputed digests give the key computed here.
		shared := newNativeMaterializationShared(narrow, nil, nil, nil, nil, nil, nil, "", "")
		shared.coverCheckedTypes(narrowTypes, narrow)
		machine := &asm.Function{Name: name, Arch: asm.ArchArm64, Signature: narrow[name], CheckedTypes: narrowTypes}
		precomputed := &checkedTypeKey{own: checkedTypeSpelling(narrowTypes, narrow[name]), ownSet: true, digests: shared.checkedTypeDigests}
		got := verdictCacheKeyChecked(digest, nativegen.Describe(machine), shared.fnStrings[name], shared.directCallees[name], shared.fnStrings, shared.calleeDigests, precomputed, machine, narrow[name], narrow, "")
		if want := key(narrow, narrowTypes, name); got != want {
			t.Errorf("%s: the precomputed checked-type key %s is not the computed one %s", name, got, want)
		}
	}
	// The record's reading of k is what differs.
	if a, b := checkedTypeSpelling(narrowTypes, narrow["leaf"]), checkedTypeSpelling(wideTypes, wide["leaf"]); a == b || !strings.Contains(a, "u8int") || !strings.Contains(b, "u16int") {
		t.Errorf("leaf's checked-type spellings: %q and %q", a, b)
	}
}
