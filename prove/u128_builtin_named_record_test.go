package prove

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A program may declare a record under a builtin type's name, and the name
// written as a type is the builtin all the same (docs/spec/20-types.md
// section 11.0c): `x: uint` beside `uint: type = struct { a: u32 }` is a
// machine-sized unsigned integer, which the lowering of a theorem over
// u128 does not model, and not the record. bindParam and zeroSlotOfType
// found the record by the annotation's spelling.
func TestU128AnnotationOfABuiltinNameIsNotItsRecord(t *testing.T) {
	model := check(t, `
uint: type = struct { a: u32 }
named: theorem (x: uint, w: u128) { w == w }
main: (): i32 = 0
`)
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	if _, declared := decls.Records["uint"]; !declared {
		t.Fatal("the record declared under uint is not among the declarations")
	}
	if _, reason, ok := lowerU128Theorem(functions["named"], functions, nil, decls); ok || !strings.Contains(reason, "uint") {
		t.Errorf("a parameter annotated uint was bound (ok=%v, reason %q); want it refused as the builtin, which is not modeled", ok, reason)
	}
	lo := &u128Lowerer{decls: decls, guards: nil, locals: map[string]*u128Slot{}, params: map[string]u128ParamInfo{}, pathCond: uBoolConst(true), inCall: map[string]bool{}}
	if slot, _, ok := lo.zeroSlotOfType(&ast.Identifier{Value: "uint"}); ok {
		t.Errorf("a local annotated uint was given the record's zero value (kind %v); want it refused", slot.kind)
	}
}
