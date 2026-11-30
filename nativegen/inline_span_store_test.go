package nativegen

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func TestInlineSpanHelperSnapshot(t *testing.T) {
	for _, tc := range []struct {
		name, body, result, actual string
		copies                     int
	}{
		{"read", "= mem[r.i + k]", "u32", "k", 0},
		{"store", "{ mem[k] = r.i }", "()", "k", 0},
		{"read by scalar before writes", "{ at: u32 = r.i + k; mem[at] = 4; mem[at+1] = 5 }", "()", "k", 0},
		{"first store reads aggregate", "{ at: u32 = r.i; mem[k] = r.i + at; mem[k+1] = 5 }", "()", "k", 0},
		{"later store reads aggregate", "{ at: u32 = r.i; mem[k] = at; mem[k+1] = r.i }", "()", "k", 1},
		{"later expression reads aggregate", "{ at: u32 = r.i; mem[k] = at; r.i + at }", "u32", "k", 1},
		{"effect in scalar prefix", "{ old: u32 = effect(mem); mem[k] = r.i + old }", "()", "k", 1},
		{"prior span write", "{ mem[k] = 9; r.i }", "u32", "k", 1},
		{"call in value", "{ mem[k] = effect(mem) + r.i }", "()", "k", 1},
		{"call in place", "{ mem[effect(mem)] = r.i }", "()", "k", 1},
		{"effect in later argument", "= mem[r.i + k]", "u32", "effect(mem)", 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := fmt.Sprintf(`helper: (r: Table, mem: [*]u32, k: u32): %s %s
caller: (r: Table, mem: [*]u32, k: u32): %s { helper(r, mem, %s) }`, tc.result, tc.body, tc.result, tc.actual)
			p := parser.New(layout.New(scanner.New(src)))
			prog := p.ParseProgram()
			if errs := p.Errors(); len(errs) > 0 {
				t.Fatal(errs)
			}
			helper := prog.Statements[0].(*ast.FunctionStatement)
			caller := prog.Statements[1].(*ast.FunctionStatement)
			expanded := inlineBody(caller, map[string]*ast.FunctionStatement{"helper": helper})
			if expanded == caller.Body {
				t.Fatal("missing helper expansion")
			}
			copies := 0
			walk(expanded, func(n ast.Node) {
				if d, ok := n.(*ast.VariableDeclaration); ok && strings.HasPrefix(d.Name.Value, "$inl") && d.Type.String() == "Table" {
					copies++
				}
			})
			if copies != tc.copies {
				t.Fatalf("%d aggregate snapshots, want %d", copies, tc.copies)
			}
		})
	}
}
