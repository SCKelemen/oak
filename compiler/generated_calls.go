package compiler

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// Calls in the text the compiler generates (docs/spec/83-modules.md section
// 3.4).
//
// A derive, a codec, the projections of a protocol and the functions of a
// literal set are Oak syntax that no source file holds, and the checker
// reads it where it is put: in the package of the program that asked for
// it. A callee in it is a spelling, and a spelling means what the package
// declares under it before it means a builtin. `derive.reserved_zero` over
// a field `reserved: u8` writes the zero as `u8(0)`; beside
// `u8: type = u16 where value > 5` that call was the refinement's
// construction, its guard failed on 0, and a program `oak vet` accepted
// trapped on every lane.
//
// So a generator says what each call it writes is a call of. The ones that
// build syntax ask the builder for a builtin's call, a library member's, a
// helper's or a refinement's construction (compiler/synth.go). The ones
// that write text and parse it mark the builtin calls of what they parsed
// (markWrittenBuiltins), on the text as it was parsed: what a generator
// splices into it afterwards is the program's, was written by the program,
// and is never marked. The mark is ast.InvocationExpression.Written, and
// the checker reads it (typechecker, checkInvocationExpression).
//
// What a call the program writes means is not changed by any of this.

// markWrittenBuiltins writes, on every call of the statements whose callee
// is the name of a builtin, that the compiler wrote it as the builtin's.
// The statements are text a generator wrote itself, as the parser returned
// it.
func markWrittenBuiltins(statements ...ast.Statement) {
	for _, statement := range statements {
		walkSyntax(reflect.ValueOf(statement), func(node any) bool {
			if call, isCall := node.(*ast.InvocationExpression); isCall {
				if callee, named := call.Function.(*ast.Identifier); named && typechecker.WrittenBuiltinName(callee.Value) {
					call.Written = ast.CallIntrinsic
				}
			}
			return true
		})
	}
}

// parseGeneratedDeclaration parses the text of one declaration that a
// generator wrote, marks its builtin calls and gives its binders the
// compiler's spelling (compiler/own_binders.go). Both are done on the text
// as it was parsed, before anything of the program is spliced in. keep
// names the binders that the program's text will read there: `data`, and
// the element a quantifier binds. It reports false for text that does not
// parse to one statement.
func parseGeneratedDeclaration(src string, keep ...string) (ast.Statement, bool) {
	p := parser.New(layout.New(scanner.New(src)))
	program := p.ParseProgram()
	if len(p.Errors()) != 0 || program == nil || len(program.Statements) != 1 {
		return nil, false
	}
	markWrittenBuiltins(program.Statements[0])
	ownBindersOfText(program.Statements, keep...)
	return program.Statements[0], true
}
