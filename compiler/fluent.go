package compiler

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// stdlibFluentMethods is the closed set of bootstrap builder methods that
// lowerStdlibFluent rewrites into free calls. Module elaboration consults the
// same table so an import referenced only through a fluent call is not
// reported unused (OAK-M0107).
var stdlibFluentMethods = map[string]bool{
	"append_bytes":       true,
	"append_byte":        true,
	"finish_bytes":       true,
	"append_text":        true,
	"append_rune":        true,
	"append_u64":         true,
	"finish_text":        true,
	"append_json_string": true,
	"finish_json":        true,
}

// lowerStdlibFluent rewrites the bootstrap builder's fluent spellings into
// ordinary free calls before type, borrow and discipline checking. The receiver
// appears exactly once as the first argument. This is static sugar, not dynamic
// method lookup; names resolve through the loaded library (compiler/stdlib.go).
func lowerStdlibFluent(program *ast.Program, names libraryNames) error {
	return transformSyntax(reflect.ValueOf(program), func(expr ast.Expression) (ast.Expression, error) {
		call, ok := expr.(*ast.InvocationExpression)
		if !ok {
			return expr, nil
		}
		member, ok := call.Function.(*ast.IndexExpression)
		if !ok || !member.Dot {
			return expr, nil
		}
		name, ok := member.Index.(*ast.Identifier)
		if !ok || !stdlibFluentMethods[name.Value] {
			return expr, nil
		}
		pkg, _ := name.Token.Origin()
		target, err := names.resolveFluent(pkg, member.Left, name.Value)
		if err != nil {
			return nil, sugarImportError(name, fmt.Sprintf("fluent call .%s: %v", name.Value, err))
		}
		lowered := *call
		lowered.Function = &ast.Identifier{Token: name.Token, Value: target}
		lowered.Arguments = append([]ast.Expression{member.Left}, call.Arguments...)
		return &lowered, nil
	})
}
