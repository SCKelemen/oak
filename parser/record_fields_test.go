package parser

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
)

// A copy holds a record literal's field once (docs/spec/90-backend.md
// section 17a).
//
// A record literal holds the value of a field in two views, the written
// order and the map a lookup reads, and the parser gives both the node it
// parsed (ast.RecordLiteral.AddField). The lowering of a return copies the
// statements below it, and a deferred statement is copied to each exit of
// its block. The copier copied the two views apart, so a tree as parsed
// held literals with two nodes for a field before any pass had read it,
// and a pass that then changed one of them changed what some stages read
// and not the others (compiler/record_fields_test.go).

// splitLiterals returns the record literals under root that hold a field
// as two nodes, each once, and the number of record literals with a field
// under root.
func splitLiterals(root any) (split []*ast.RecordLiteral, literals int) {
	seen := map[uintptr]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer:
			if v.IsNil() || seen[v.Pointer()] {
				return
			}
			seen[v.Pointer()] = true
			if literal, isLiteral := v.Interface().(*ast.RecordLiteral); isLiteral && len(literal.FieldOrder) != 0 {
				literals++
				if len(literal.SplitFields()) != 0 {
					split = append(split, literal)
				}
			}
			walk(v.Elem())
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Struct:
			if v.Type() == tokenType {
				return
			}
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			for entries := v.MapRange(); entries.Next(); {
				walk(entries.Value())
			}
		}
	}
	walk(reflect.ValueOf(root))
	return split, literals
}

// TestALoweredBodyHoldsARecordFieldOnce parses bodies in which the
// lowering copies a statement that holds a record literal, one literal
// inside a field of another: below a guard clause, below a conditional
// two arms of which go on, and deferred before a break and the end of its
// block.
func TestALoweredBodyHoldsARecordFieldOnce(t *testing.T) {
	const types = "Slot: type = struct { x: u32, y: u32 }\nPair: type = struct { a: Slot, b: u32 }\nnote: (p: Pair): () { }\n"
	for name, source := range map[string]string{
		"below a guard clause":                         types + "f: (c: Bool, v: u32): u32 {\n  c ? { return 1 }\n  p: Pair = Pair{ a: Slot{ x: v, y: 2 }, b: 3 }\n  p.a.x\n}\n",
		"below a conditional two arms of which go on":  types + "f: (c: Bool, v: u32): Pair {\n  c ? { v == 0 ? { return Pair{ a: Slot{ x: 0, y: 0 }, b: 0 } } } | { v == 1 ? { return Pair{ a: Slot{ x: 1, y: 1 }, b: 1 } } }\n  p: Pair = Pair{ a: Slot{ x: v, y: 2 }, b: 3 }\n  p\n}\n",
		"deferred before a break and the block's end":  types + "f: (n: u32): u32 {\n  i: u32 = 0\n  while i < n {\n    defer note(Pair{ a: Slot{ x: i, y: 2 }, b: 3 })\n    i == 2 ? { break }\n    i = i + 1\n  }\n  i\n}\n",
		"deferred in a body that returns from a block": types + "f: (c: Bool, v: u32): u32 {\n  defer note(Pair{ a: Slot{ x: v, y: 2 }, b: 3 })\n  c ? { return 1 }\n  v\n}\n",
	} {
		t.Run(name, func(t *testing.T) {
			p := New(layout.New(scanner.New(source)))
			program := p.ParseProgram()
			if diagnostics := p.Diagnostics(); len(diagnostics) != 0 {
				t.Fatalf("the source raises:%s", firstDiagnostics(diagnostics))
			}
			split, literals := splitLiterals(program)
			// The two types and, in the function, at least one copy of the
			// literal and of the one inside it.
			if literals < 4 {
				t.Errorf("the lowered program holds %d record literals with a field, want the two types and the literals of the body", literals)
			}
			for _, literal := range split {
				t.Errorf("the lowered program holds a field of the literal at %d:%d as two nodes: %s", literal.Token.Line, literal.Token.Column, literal.String())
			}
		})
	}
}

// TestACopiedStatementHoldsARecordFieldOnce holds the copier itself: the
// copy of a statement has one node for each field of each literal, shares
// no node with its source, and the copier counts each node of the copy
// once. A literal that only its map holds a field of keeps that field,
// and one whose two views hold two nodes is copied from the node the map
// holds.
func TestACopiedStatementHoldsARecordFieldOnce(t *testing.T) {
	program := parseProgramForBlockTest(t, "Slot: type = struct { x: u32, y: u32 }\nPair: type = struct { a: Slot, b: u32 }\nf: (v: u32): u32 {\n  p: Pair = Pair{ a: Slot{ x: v, y: 2 }, b: 3 }\n  p.a.x\n}\n")
	fn := program.Statements[2].(*ast.FunctionStatement)
	statement := fn.Body.(*ast.BlockExpression).Block.Statements[0]
	nodes := func(root any) map[uintptr]bool {
		seen := map[uintptr]bool{}
		var walk func(v reflect.Value)
		walk = func(v reflect.Value) {
			switch v.Kind() {
			case reflect.Pointer:
				if !v.IsNil() && !seen[v.Pointer()] {
					seen[v.Pointer()] = true
					walk(v.Elem())
				}
			case reflect.Interface:
				if !v.IsNil() {
					walk(v.Elem())
				}
			case reflect.Struct:
				for i := 0; i < v.NumField(); i++ {
					if v.Type().Field(i).IsExported() {
						walk(v.Field(i))
					}
				}
			case reflect.Slice:
				for i := 0; i < v.Len(); i++ {
					walk(v.Index(i))
				}
			case reflect.Map:
				for entries := v.MapRange(); entries.Next(); {
					walk(entries.Value())
				}
			}
		}
		walk(reflect.ValueOf(root))
		return seen
	}
	written := nodes(statement)
	var c cloner
	copied := c.value(reflect.ValueOf(statement)).Interface().(ast.Statement)
	if split, literals := splitLiterals(copied); len(split) != 0 || literals != 2 {
		t.Errorf("the copy holds %d literals, %d of them with a field as two nodes: want 2 and none", literals, len(split))
	}
	made := nodes(copied)
	if len(made) != len(written) {
		t.Errorf("the copy holds %d nodes, its source %d", len(made), len(written))
	}
	if c.nodes != len(made) {
		t.Errorf("the copier counted %d nodes for a copy of %d", c.nodes, len(made))
	}
	for node := range made {
		if written[node] {
			t.Errorf("the copy holds a node of its source")
		}
	}
	if copied.String() != statement.String() {
		t.Errorf("the copy reads %s, its source %s", copied.String(), statement.String())
	}

	pair := statement.(*ast.VariableDeclaration).Value.(*ast.RecordLiteral)
	// A field that only the map holds, and a field whose two views hold
	// two nodes.
	pair.Fields["c"] = &ast.IntegerLiteral{Value: 4}
	pair.Fields["b"] = &ast.IntegerLiteral{Value: 30}
	again := cloneStatement(statement).(*ast.VariableDeclaration).Value.(*ast.RecordLiteral)
	if value, isInteger := again.Fields["c"].(*ast.IntegerLiteral); !isInteger || value.Value != 4 || value == pair.Fields["c"] {
		t.Errorf("the copy holds %v for a field that only the map of its source holds", again.Fields["c"])
	}
	if value, isInteger := again.Fields["b"].(*ast.IntegerLiteral); !isInteger || value.Value != 30 || again.FieldOrder[1].Value != ast.Expression(value) {
		t.Errorf("the copy of a field whose views hold two nodes is %v in the map and %v in the order: want one copy of the node the map holds", again.Fields["b"], again.FieldOrder[1].Value)
	}
	if split := again.SplitFields(); len(split) != 1 || split[0].Name != "c" {
		t.Errorf("the copy's views differ in %d fields: want the one field that only the map holds", len(split))
	}
}
