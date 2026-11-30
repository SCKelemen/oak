package asm

import "github.com/SCKelemen/oak/ast"

// NativePrimitiveRefinement reports a source dependency whose constructor would
// select a primitive conversion in the native subset. A refinement
// constructor checks its predicate and returns its declared carrier; truncation
// to the width suggested by its name implements neither obligation.
func NativePrimitiveRefinement(source ast.Node, functions map[string]*ast.FunctionStatement, adts map[string]*ast.ADTType) string {
	if len(adts) == 0 {
		return ""
	}
	// The scalar contracts recognized by contractBits. Ordinary programs do
	// not need a source walk, irrespective of their declaration count.
	for _, name := range [...]string{"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "Bool", "byte", "rune"} {
		if decl := adts[name]; decl != nil && decl.Refinement != nil && usesNativeRefinement(source, name, functions) {
			return name
		}
	}
	return ""
}

func usesNativeRefinement(source ast.Node, name string, functions map[string]*ast.FunctionStatement) bool {
	// Both native lowering and verification can inline helpers. The verifier
	// also uses the Oak bodies of calls retained in the final assembly.
	seen := map[ast.Node]bool{}
	pending := []ast.Node{source}
	found := false
	for len(pending) != 0 && !found {
		last := len(pending) - 1
		node := pending[last]
		pending = pending[:last]
		if seen[node] {
			continue
		}
		seen[node] = true
		walkASTNodes(node, func(n ast.Node) {
			switch x := n.(type) {
			case *ast.RecordLiteral:
				// Rewrites can update Fields while keeping the written order;
				// legacy syntax trees can also have a map-only literal.
				for _, value := range x.Fields {
					pending = append(pending, value)
				}
			case *ast.InvocationExpression:
				if id, ok := x.Function.(*ast.Identifier); ok {
					if id.Value == name {
						found = true
					} else if callee := functions[id.Value]; callee != nil {
						pending = append(pending, callee)
					}
				}
			}
		})
	}
	return found
}
