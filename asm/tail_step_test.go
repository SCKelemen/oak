package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

func TestScalarTailStep(t *testing.T) {
	const decl = "left: (n: u32, a: u64, b: u64) -> u64"
	const source = "n == u32(0) ? a | right(n - u32(1), b, a)"
	const machine = `  bind w0 = n
  bind x1 = a
  bind x2 = b
  clobber x9
  cbnz w0, transfer
  mov x0, x1
  ret
transfer:
  sub w0, w0, #1
  mov x9, x1
  mov x1, x2
  mov x2, x9
  b right`
	peer, err := parseSignatureWithBody("right: (n: u32, a: u64, b: u64) -> u64 = left(n,a,b)")
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name, body, code string
		proven           bool
	}{
		{"forward", source, machine, true},
		{"transfer on true", "n != u32(0) ? right(n - u32(1), b, a) | a", machine, true},
		{"wrong branch", source, strings.Replace(machine, "cbnz", "cbz", 1), false},
		{"wrong base", source, strings.Replace(machine, "mov x0, x1", "mov x0, x2", 1), false},
		{"wrong step", source, strings.Replace(machine, "#1", "#2", 1), false},
		{"wrong permutation", source, strings.Replace(machine, "mov x2, x9", "mov x2, x1", 1), false},
		{"wrong peer", source, strings.Replace(machine, "b right", "b other", 1), false},
		{"high word of input", source, strings.Replace(machine, "cbnz w0", "cbnz x0", 1), false},
		{"drops high word of value", source, strings.Replace(machine, "mov x1, x2", "mov w1, w2", 1), false},
		{"trapping argument", strings.Replace(source, "b, a", "b / a, a", 1), machine, false},
		{"reaches end", "right(n, a, b)", "  cbz w0, end\n  b right\nend:", false},
		{"peer shadowed by label", source, machine + "\nright:\n  ret", false},
		{"extra call", source, strings.Replace(machine, "sub w0", "bl other\n  sub w0", 1), false},
		{"back edge", source, strings.Replace(machine, "mov x9", "cbz w0, transfer\n  mov x9", 1), false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fn := tailTestFunction(t, decl, tc.code, peer)
			sig, err := parseSignatureWithBody(decl + " = " + tc.body)
			if err != nil {
				t.Fatal(err)
			}
			v := Verify(fn, sig, sig.Body)
			if (v.Kind == VerdictProven) != tc.proven || tc.proven && strings.Join(v.Callees, ",") != "right" {
				t.Fatalf("got %v %s (dependencies %v)", v.Kind, v.Message, v.Callees)
			}
		})
	}
}

func tailTestFunction(t *testing.T, decl, code string, peer *ast.FunctionStatement) *Function {
	t.Helper()
	unit, errs := ParseUnit("tail.oakasm", decl+" = {\n"+code+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	fn := unit.Functions[0]
	fn.Callees = map[string]*ast.FunctionStatement{peer.Name.Value: peer}
	return fn
}

func TestScalarTailBoolUsesWholeABIWord(t *testing.T) {
	const decl = "first: (n: u32) -> Bool"
	sig, err := parseSignatureWithBody(decl + " = n == u32(0) ? true | second(true)")
	if err != nil {
		t.Fatal(err)
	}
	peer, err := parseSignatureWithBody("second: (a: Bool) -> Bool = a")
	if err != nil {
		t.Fatal(err)
	}
	const code = "  bind w0 = n\n  cbnz w0, jump\n  mov w0, #1\n  ret\njump:\n  mov w0, #1\n  b second"
	for _, tc := range []struct {
		body   string
		proven bool
	}{
		{code, true},
		{strings.Replace(code, "#1", "#3", 1), false},
		{strings.Replace(code, "#1\n  b second", "#3\n  b second", 1), false},
	} {
		fn := tailTestFunction(t, decl, tc.body, peer)
		if v := Verify(fn, sig, sig.Body); (v.Kind == VerdictProven) != tc.proven {
			t.Fatalf("got %s for\n%s", v.Message, tc.body)
		}
	}
}

func TestFramedScalarTailStep(t *testing.T) {
	const decl = "left: (n: u32, a: u64) -> u64"
	const source = "n == u32(0) ? a | right(step(n), a)"
	sig, err := parseSignatureWithBody(decl + " = " + source)
	if err != nil {
		t.Fatal(err)
	}
	peer, err := parseSignatureWithBody("right: (n: u32, a: u64) -> u64 = left(n,a)")
	if err != nil {
		t.Fatal(err)
	}
	const leaf = "step: (n: u32) -> u32 = n - u32(1)"
	const code = `  bind w0 = n
  bind x1 = a
  frame 16
  sub sp, sp, #16
  stp x19, x30, [sp]
  mov x19, x1
  cbnz w0, next
  mov x0, x19
  ldp x19, x30, [sp]
  add sp, sp, #16
  ret
next:
  bl step
  mov x1, x19
  ldp x19, x30, [sp]
  add sp, sp, #16
  b right`
	for _, tc := range []struct {
		name, code, leaf string
		proven           bool
	}{
		{"restores both exits", code, leaf, true},
		{"base clobbers preserved register", strings.Replace(code, "  add sp", "  mov x19, x0\n  add sp", 1), leaf, false},
		{"base restores wrong LR", strings.Replace(code, "ldp x19, x30", "ldp x30, x19", 1), leaf, false},
		{"tail restores wrong LR", strings.Replace(code, "mov x1, x19\n  ldp x19, x30", "mov x1, x19\n  ldp x30, x19", 1), leaf, false},
		{"call destroys unsaved LR", strings.ReplaceAll(code, "x19, x30, [sp]", "x19, x20, [sp]"), leaf, false},
		{"narrow save loses upper bits", strings.ReplaceAll(code, "x19, x30, [sp]", "w19, w30, [sp]"), leaf, false},
		{"base keeps frame", strings.Replace(code, "add sp, sp, #16\n  ret", "ret", 1), leaf, false},
		{"tail keeps frame", strings.Replace(code, "add sp, sp, #16\n  b right", "b right", 1), leaf, false},
		{"escapes private frame", strings.ReplaceAll(code, "[sp]", "[sp, #8]"), leaf, false},
		{"overwrites saved word", strings.Replace(code, "  bl step", "  str w0, [sp, #12]\n  bl step", 1), leaf, false},
		{"uses clobbered argument", strings.Replace(code, "mov x1, x19", "mov x1, x1", 1), leaf, false},
		{"call uses wrong argument", strings.Replace(code, "  bl step", "  mov w0, w19\n  bl step", 1), leaf, false},
		{"reads helper's undefined upper word", strings.Replace(code, "mov x1, x19", "mov x1, x19\n  tbz x0, #63, keep\n  mov x1, x0\nkeep:", 1), leaf, false},
		{"uses platform register", strings.ReplaceAll(code, "x19", "x18"), leaf, false},
		{"label shadows call", code + "\nstep:\n  ret", leaf, false},
		{"trapping helper", code, "step: (n: u32) -> u32 = u32(1) / n", false},
		{"recursive helper", code, "step: (n: u32) -> u32 = step(n)", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fn := tailTestFunction(t, decl, tc.code, peer)
			helper, err := parseSignatureWithBody(tc.leaf)
			if err != nil {
				t.Fatal(err)
			}
			fn.Callees["step"] = helper
			v := Verify(fn, sig, sig.Body)
			if (v.Kind == VerdictProven) != tc.proven || tc.proven && strings.Join(v.Callees, ",") != "right,step" {
				t.Fatalf("got %+v", v)
			}
		})
	}
}

func TestScalarTailDispatch(t *testing.T) {
	const decl = "route: (n: u32, x: u64) -> u64"
	const dispatch = "n == u32(0) ? x | (n == u32(1) ? first(n, x) | second(x))"
	const code = `  bind w0 = n
  bind x1 = x
  cbnz w0, choose
  mov x0, x1
  ret
choose:
  cmp w0, #1
  b.ne other
  b first
other:
  mov x0, x1
  b second`
	const same = `  bind w0 = n
  bind x1 = x
  cbz w0, next
  add x1, x1, #1
next:
  b first`
	framed := strings.NewReplacer(
		"  cbnz", "  frame 16\n  sub sp, sp, #16\n  cbnz",
		"  ret", "  add sp, sp, #16\n  ret",
		"  b first", "  add sp, sp, #16\n  b first",
		"  b second", "  add sp, sp, #16\n  b second",
	).Replace(code)
	first, err := parseSignatureWithBody("first: (n: u32, x: u64) -> u64 = route(n,x)")
	if err != nil {
		t.Fatal(err)
	}
	second, err := parseSignatureWithBody("second: (x: u64) -> u64 = route(u32(0),x)")
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name, source, code, wantDeps string
	}{
		{"three exits", dispatch, code, "first,second"},
		{"framed exits", dispatch, framed, "first,second"},
		{"second peer keeps frame", dispatch, strings.Replace(framed, "add sp, sp, #16\n  b second", "b second", 1), ""},
		{"wrong guard", dispatch, strings.Replace(code, "b.ne", "b.eq", 1), ""},
		{"wrong destination", dispatch, strings.Replace(code, "b first", "b second", 1), ""},
		{"wrong payload", dispatch, strings.Replace(code, "other:\n  mov x0, x1", "other:\n  mov w0, w1", 1), ""},
		{"extra return", dispatch, strings.Replace(code, "b first", "ret", 1), ""},
		{"falls off a leaf", dispatch, strings.TrimSuffix(code, "  b second"), ""},
		{"undeclared target", dispatch, strings.Replace(code, "b second", "b third", 1), ""},
		{"trapping sibling argument", strings.Replace(dispatch, "second(x)", "second(x / x)", 1), code, ""},
		{"same destination with different words", "n == u32(0) ? first(n,x) | first(n,x+u64(1))", same, "first"},
		{"same destination loses update", "n == u32(0) ? first(n,x) | first(n,x+u64(1))", strings.Replace(same, "#1", "#0", 1), ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fn := tailTestFunction(t, decl, tc.code, first)
			fn.Callees["second"] = second
			sig, err := parseSignatureWithBody(decl + " = " + tc.source)
			if err != nil {
				t.Fatal(err)
			}
			v := Verify(fn, sig, sig.Body)
			if tc.wantDeps == "" && v.Kind == VerdictProven || tc.wantDeps != "" && (v.Kind != VerdictProven || strings.Join(v.Callees, ",") != tc.wantDeps) {
				t.Fatalf("unexpected verdict %+v", v)
			}
		})
	}
}
