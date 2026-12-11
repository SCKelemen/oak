// Package nestedrecord is the program a test hands a walk of the syntax
// tree to see that the walk is at the value of a record literal's field
// once (docs/spec/90-backend.md section 17a).
//
// A record literal declares the value of each field twice, in Fields and
// in FieldOrder, and holds one node for both. A walk that goes through
// both views is at a value nested n deep 2^n times: on the literal of this
// package, nested forty deep, it does not end.
package nestedrecord

import (
	"fmt"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Program returns a program whose one function holds a record literal
// nested depth deep in others, each built as the parser builds one, and
// the name that is the value of the innermost field. The program also
// declares a binding of the package, for the walks that read a program
// only where it has one.
func Program(depth int) (*ast.Program, *ast.Identifier) {
	innermost := &ast.Identifier{Value: "seed"}
	var value ast.Expression = innermost
	for i := 0; i <= depth; i++ {
		literal := &ast.RecordLiteral{TypeName: &ast.Identifier{Value: fmt.Sprintf("T%d", i)}}
		literal.AddField(token.Token{}, "a", value)
		value = literal
	}
	body := &ast.BlockExpression{Block: &ast.BlockStatement{Statements: []ast.Statement{&ast.ExpressionStatement{Expression: value}}}}
	global := &ast.VariableDeclaration{Name: &ast.Identifier{Value: "kept"}, Value: &ast.IntegerLiteral{Value: 1}}
	return &ast.Program{Statements: []ast.Statement{global, &ast.FunctionStatement{Name: &ast.Identifier{Value: "main"}, Body: body}}}, innermost
}

// Deadline is how long a walk of the literal nested forty deep may take
// before it is taken to go through a field's value more than once. A walk
// that is at each value once needs a few hundred steps, and one that goes
// through both views of a literal 2^40.
const Deadline = 20 * time.Second

// Ends reports whether work ends within the deadline. Work that does not
// is left running: the test that asked has failed.
func Ends(work func()) bool {
	done := make(chan struct{})
	go func() {
		defer close(done)
		work()
	}()
	select {
	case <-done:
		return true
	case <-time.After(Deadline):
		return false
	}
}
