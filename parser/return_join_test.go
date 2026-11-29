package parser

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
)

// Each operand has two normal exits and an early function return.
// Count occurrences of a real final consumer: a copy for each possible
// combination of normal choices would grow as 2^width.
func TestReturnAggregateSharesFinalConsumer(t *testing.T) {
	for _, shape := range []string{"array", "record", "inferred function", "record with locals", "inferred function with locals"} {
		for _, n := range []int{2, 4, 8, 16} {
			parts, fields := make([]string, n), make([]string, n)
			for i := range parts {
				parts[i] = fmt.Sprintf("b ? { c ? { return 8 }; i32(%d) } | i32(%d)", i, i+1)
				if strings.HasSuffix(shape, "with locals") {
					parts[i] = fmt.Sprintf("b ? { local:=i32(%d); c ? { return 8 }; local } | i32(%d)", i, i+1)
				}
				fields[i] = fmt.Sprintf("x%d: i32", i)
			}
			function := fmt.Sprintf("f: (b: Bool,c: Bool): i32 { a:=[%d]i32{%s}; finish(a[0]) }", n, strings.Join(parts, ","))
			switch shape {
			case "record", "record with locals":
				for i := range parts {
					parts[i] = fmt.Sprintf("x%d: %s", i, parts[i])
				}
				function = fmt.Sprintf("R: type = struct {%s}\nf: (b: Bool,c: Bool): i32 { a:=R{%s}; finish(a.x0) }", strings.Join(fields, ","), strings.Join(parts, ","))
			case "inferred function", "inferred function with locals":
				function = fmt.Sprintf("f := fn(b,c) { a := [%d]i32{%s}; finish(a[0]) }", n, strings.Join(parts, ","))
			}
			p := New(layout.New(scanner.New(function)))
			tree := p.ParseProgram()
			if errs := p.Errors(); len(errs) != 0 {
				t.Fatalf("%s/%d: %v", shape, n, errs)
			}
			normalized := tree.String()
			if len(normalized) > 12*len(function)+350 {
				t.Fatalf("%s/%d expanded %d source bytes into %d normalized bytes", shape, n, len(function), len(normalized))
			}
			if count := strings.Count(normalized, "finish("); count != 1 {
				t.Fatalf("%s/%d builds the same consumer %d times", shape, n, count)
			}
		}
	}
}

// Two normal successors of a source conditional still need distinct
// declaration and initializer nodes for the checker. A single successor
// may take ownership of its continuation without copying it again.
func TestReturnForkProducesIndependentBindings(t *testing.T) {
	body, errs := parseFunctionBody(t, `f: (b:Bool,c:Bool): i32 {
       b ? { c ? { return i32(8) }; i32(1) } | i32(2)
       marker:=i32(7)
       marker
    }`)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	var bindings []*ast.VariableDeclaration
	var walk func(*ast.BlockStatement)
	walk = func(block *ast.BlockStatement) {
		for _, stmt := range block.Statements {
			switch s := stmt.(type) {
			case *ast.VariableDeclaration:
				if s.Name.Value == "marker" {
					bindings = append(bindings, s)
				}
			case *ast.ExpressionStatement:
				visitReturnBlocks(s.Expression, walk)
			}
		}
	}
	walk(body)
	if len(bindings) != 2 {
		t.Fatalf("got %d bindings in %s", len(bindings), body)
	}
	if bindings[0] == bindings[1] || bindings[0].Name == bindings[1].Name || bindings[0].Value == bindings[1].Value {
		t.Fatal("normal branches share mutable syntax")
	}
}
