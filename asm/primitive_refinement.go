package asm

import (
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// NativePrimitiveRefinement reports a source dependency whose constructor would
// select a primitive conversion in the native subset. A refinement
// constructor checks its predicate and returns its declared carrier; truncation
// to the width suggested by its name implements neither obligation.
func NativePrimitiveRefinement(source ast.Node, functions map[string]*ast.FunctionStatement, adts map[string]*ast.ADTType) string {
	if len(adts) == 0 {
		return ""
	}
	// The names the native subset reads as its own: the scalar contracts
	// (contractBits), the named conversions and the checked arithmetic
	// family, and the float intrinsics. A refinement under a conversion's
	// name, `u8_trunc_u32: type = u32 where value > 5`, was lowered as
	// the truncation and proven against a body read the same way.
	// Ordinary programs declare no refinement under such a name and need
	// no source walk, irrespective of their declaration count.
	var names []string
	for name, decl := range adts {
		if decl != nil && decl.Refinement != nil && nativeBuiltinSpelling(name) {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	for _, name := range names {
		if usesNativeRefinement(source, name, functions) {
			return name
		}
	}
	return ""
}

// nativeBuiltinSpelling reports a name a call is read by in the native
// lowering or its verifier.
func nativeBuiltinSpelling(name string) bool {
	switch name {
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "Bool", "byte", "rune":
		return true
	case "len", "assert", "span", "view", "subslice":
		// Read by name too. A refinement's one scalar argument is not
		// what any of them takes today, which is no reason to rely on it.
		return true
	}
	if _, atomic := semir.LookupAtomicBuiltin(name); atomic {
		return true
	}
	if _, _, _, conversion := typechecker.ConversionParts(name); conversion {
		return true
	}
	if _, _, _, arithmetic := typechecker.ArithmeticParts(name); arithmetic {
		return true
	}
	return typechecker.FloatIntrinsicName(name)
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
