package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/nativegen"
)

func TestNativeEntryArgumentHomes(t *testing.T) {
	const source = `
step: (u: u32, v: u32, w: u32, z: u32): u32 = (u & w) ^ (v & z)
busy: (a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32, h: u32): u32 {
  ab: u32 = a & b
  bc: u32 = b & c
  cd: u32 = c & d
  de: u32 = d & e
  ef: u32 = e & f
  fg: u32 = f & g
  gh: u32 = g & h
  ha: u32 = h & a
  ac: u32 = a & c
  bd: u32 = b & d
  ce: u32 = c & e
  df: u32 = d & f
  eg: u32 = e & g
  fh: u32 = f & h
  result: u32 = step(ac, eg, ce, bd)
  result ^ ac ^ bd ^ ce ^ df ^ eg ^ fh ^ ab ^ bc ^ cd ^ de ^ ef ^ fg ^ gh ^ ha ^ a ^ b ^ c ^ d ^ e ^ f ^ g ^ h
}`
	model, err := New().WithSource("entry_homes.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	functions := map[string]*ast.FunctionStatement{}
	for _, stmt := range model.Tree.Root.Statements {
		fn := stmt.(*ast.FunctionStatement)
		functions[fn.Name.Value] = fn
	}
	fn := functions["busy"]
	body, err := nativegen.CompileFor(nativegen.Lane{Arch: asm.ArchArm64}, fn, functions, nil, nil, nil, model.TypeChecker)
	if err != nil {
		t.Fatal(err)
	}
	body.Callees = functions
	if findings := asm.Check(body, fn, map[string]bool{"busy": true, "step": true}); len(findings) != 0 {
		t.Fatal(findings)
	}
	if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
		t.Fatalf("entry argument reuse: %s", v.Message)
	}
	// Every GPR argument is occupied on entry. These stores can only
	// protect locals that reused an argument register after the prologue.
	for i, item := range body.Items {
		ins, ok := item.(asm.Instruction)
		if !ok || ins.Mnemonic != "str" {
			continue
		}
		r, ok := ins.Operands[0].(asm.Register)
		if !ok || r.Class != asm.ClassX || r.Num < 2 || r.Num > 7 {
			continue
		}
		r.Num = 31 // corrupt the saved local before the call
		ins.Operands = append([]asm.Operand{r}, ins.Operands[1:]...)
		body.Items[i] = ins
		if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictMismatch {
			t.Fatalf("corrupted caller save: %s", v.Message)
		}
		return
	}
	t.Fatalf("no recycled argument register saved across the call:\n%s", nativegen.Describe(body))
}
