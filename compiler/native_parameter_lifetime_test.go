package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/nativegen"
)

func TestNativeParameterLastUse(t *testing.T) {
	const source = `
step: (v: u32): u32 = v ^ u32(17)
calculate: (salt: u32, retained: u32): u32 {
  first: u32 = u32(0)
  i: u32 = u32(0)
  while i < u32(2) {
    first = step(first + salt) + i
    i = i + u32(1)
  }
  next: u32 = step(retained)
  last: u32 = step(next)
  first + next + last + retained
}`
	for _, width := range []struct {
		typ   string
		class asm.RegClass
	}{{"u32", asm.ClassW}, {"u64", asm.ClassX}} {
		t.Run(width.typ, func(t *testing.T) {
			checkParameterLastUse(t, strings.ReplaceAll(source, "u32", width.typ), width.class)
		})
	}
}

func checkParameterLastUse(t *testing.T, source string, view asm.RegClass) {
	t.Helper()
	model, err := New().WithSource("params.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	fns := map[string]*ast.FunctionStatement{}
	for _, stmt := range model.Tree.Root.Statements {
		fn := stmt.(*ast.FunctionStatement)
		fns[fn.Name.Value] = fn
	}
	fn := fns["calculate"]
	body, err := nativegen.CompileFor(nativegen.Lane{Arch: asm.ArchArm64}, fn, fns, nil, nil, nil, model.TypeChecker)
	if err != nil {
		t.Fatal(err)
	}
	body.Callees = fns
	if ds := asm.Check(body, fn, map[string]bool{"calculate": true, "step": true}); len(ds) != 0 {
		t.Fatal(ds)
	}
	if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
		t.Fatalf("machine verification: %s", v.Message)
	}
	// The first parameter moves from argument register zero to its home in the
	// prologue. Both loop iterations need it. The call after the loop places
	// its result in that same home.
	home, calls := -1, 0
	for i, item := range body.Items {
		ins, ok := item.(asm.Instruction)
		if !ok {
			continue
		}
		if ins.Mnemonic == "bl" {
			calls++
			continue
		}
		if ins.Mnemonic != "mov" || len(ins.Operands) != 2 {
			continue
		}
		dst, isDst := ins.Operands[0].(asm.Register)
		src, isSrc := ins.Operands[1].(asm.Register)
		if !isDst || !isSrc || src.Class != view || src.Num != 0 || dst.Class != view {
			continue
		}
		if calls == 0 && dst.Num >= 19 && dst.Num <= 28 {
			home = dst.Num
		}
		if calls == 2 && dst.Num == home {
			src.Num = 31
			ins.Operands = []asm.Operand{dst, src}
			body.Items[i] = ins
			if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictMismatch {
				t.Fatalf("zeroed live local in recycled home: %s", v.Message)
			}
			return
		}
	}
	t.Fatalf("the second call did not reuse the dead parameter home:\n%s", nativegen.Describe(body))
}
