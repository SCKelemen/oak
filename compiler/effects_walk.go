package compiler

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// walkSyntaxNodes visits each syntax-node occurrence in the shared pre-order walk.
func walkSyntaxNodes(root ast.Node, visit func(ast.Node)) {
	walkSyntax(reflect.ValueOf(root), func(value any) bool {
		if node, ok := value.(ast.Node); ok {
			visit(node)
		}
		return true
	})
}
