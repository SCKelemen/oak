package asm

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// Where a type is written a builtin's name is the builtin, whatever the
// program declares under it (docs/spec/94-assembler.md §9, "A builtin
// type's name where a type is written"). The lowering read such a name
// through the decider's guards, so with `int: type = u32 where value >
// 5` a field `f: int` was the refinement's base under its predicate,
// and a theorem over the record assumed the predicate of a field that
// holds any int; and through the program's records and sum types, so a
// parameter `f: uint` was the type declared under `uint`. For every
// builtin name the lowering has no model of, beside a refinement, a
// record and a sum type under that name: the name is no type here, and
// a record with a field of it is none either. The fixed widths are the
// builtins they were, whatever is declared under them.
func TestBuiltinTypeNameIsNotReadThroughADeclaration(t *testing.T) {
	ident := func(name string) *ast.Identifier { return &ast.Identifier{Value: name} }
	predicate, err := parseSignatureWithBody("p: (value: u32) -> Bool = value > 5")
	if err != nil {
		t.Fatal(err)
	}
	record := func(fields ...string) *ast.RecordLiteral {
		lit := &ast.RecordLiteral{}
		for i := 0; i+1 < len(fields); i += 2 {
			lit.FieldOrder = append(lit.FieldOrder, ast.RecordField{Name: fields[i], Value: ident(fields[i+1])})
			if lit.Fields == nil {
				lit.Fields = map[string]ast.Expression{}
			}
			lit.Fields[fields[i]] = ident(fields[i+1])
		}
		return lit
	}
	sum := &ast.ADTType{Variants: []*ast.ADTVariant{
		{Name: ident("A"), Payload: ident("u64")},
		{Name: ident("B"), Payload: ident("u8")},
	}}
	for _, name := range []string{"int", "uint", "ptr", "uptr", "u128", "string", "never", "any", "f16", "bf16"} {
		if !typechecker.BuiltinTypeName(name) {
			t.Fatalf("%s is not a builtin type's name", name)
		}
		for _, kind := range []struct {
			name  string
			under func(lo *oakLowering)
		}{
			{"a refinement", func(lo *oakLowering) {
				lo.guards = map[string]Guard{name: {Base: ident("u32"), Predicate: predicate.Body}}
			}},
			{"a record", func(lo *oakLowering) {
				lo.records[name] = record("a", "u64", "b", "u64")
			}},
			{"a sum type", func(lo *oakLowering) {
				sum.Name = ident(name)
				lo.adts[name] = sum
			}},
		} {
			lo := &oakLowering{records: map[string]*ast.RecordLiteral{"R": record("f", name, "g", "u32")}, adts: map[string]*ast.ADTType{}}
			kind.under(lo)
			if typ, ok := lo.oakTypeOf(ident(name)); ok {
				t.Errorf("%s beside %s under its name is read as %+v", name, kind.name, typ)
			}
			if typ, ok := lo.oakTypeOf(ident("R")); ok {
				t.Errorf("a record with a field of %s beside %s under that name is read as %+v", name, kind.name, typ)
			}
		}
	}
	// A fixed width under a refinement of its name is the builtin, with
	// no predicate; and a refinement under a name of its own is still its
	// base under its predicate.
	lo := &oakLowering{records: map[string]*ast.RecordLiteral{}, adts: map[string]*ast.ADTType{}}
	lo.guards = map[string]Guard{
		"u8":    {Base: ident("u32"), Predicate: predicate.Body},
		"Above": {Base: ident("u32"), Predicate: predicate.Body},
	}
	if typ, ok := lo.oakTypeOf(ident("u8")); !ok || typ.width != 8 || typ.refinement != "" {
		t.Errorf("u8 beside a refinement of its name is read as %+v (%v)", typ, ok)
	}
	if typ, ok := lo.oakTypeOf(ident("Above")); !ok || typ.width != 32 || typ.refinement != "Above" {
		t.Errorf("a refinement under its own name is read as %+v (%v)", typ, ok)
	}
}
