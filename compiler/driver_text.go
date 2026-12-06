package compiler

import (
	"reflect"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The text of a driver (docs/spec/83-modules.md section 7).
//
// A tool outside the compiler can write Oak text of its own and have it
// emitted with a program: the explorer of `oak prove --explore`
// (prove/explore) writes a driver that packs the states of a protocol,
// calls its projections and evaluates its invariants. That text stands in
// the package of the program, as the compiler's generated text does
// (compiler/own_binders.go, compiler/generated_calls.go), and it met the
// program's declarations the way that text did. Its parameters and locals
// were spelled as the tool spells them, `buf`, `run`, `i`, so a global
// `buf` of the program was a second declaration in scope, and `oak prove
// --explore` refused, in text no reader can open, a program that the
// default mode decides ("parameter 'buf' already declared in outer
// scope"). And its calls of builtins were spellings, which mean what the
// package declares under them first.
//
// So the text of a driver is read as the compiler's own text is: every
// binder it declares takes the compiler's spelling (ast.CompilerBinder),
// with every identifier of it that means the binder, and its calls of
// builtins are the builtins'.
//
// A driver also names the program: it calls an invariant, a predicate and
// a projection, and it constructs a refinement. The tool writes each such
// name as DriverName spells it, and the name is the program's: it keeps
// the program's spelling, it finds what the program declares under it
// whatever binder of the driver is spelled the same, and it is never a
// builtin's call.

// driverNamePrefix begins a name of the program in the text of a driver.
// It begins with the sequence no identifier of a program contains
// (modules.Reserved, docs/spec/83-modules.md section 7).
const driverNamePrefix = "__oak_program_"

// DriverName spells name, a declaration of the program, in the text of a
// driver (ParseDriver).
func DriverName(name string) string { return driverNamePrefix + name }

// ParseDriver parses the text of a driver that a tool emits with a
// program. A name written as DriverName gives it is the program's; every
// binder of the text takes the compiler's spelling, and every call of a
// builtin it writes is the builtin's.
func ParseDriver(text string) (*ast.Program, []string) {
	p := parser.New(layout.New(scanner.New(text)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 || program == nil {
		return program, errs
	}
	programs := map[*ast.Identifier]bool{}
	walkSyntax(reflect.ValueOf(program), func(node any) bool {
		if id, isIdentifier := node.(*ast.Identifier); isIdentifier {
			if name, named := strings.CutPrefix(id.Value, driverNamePrefix); named && name != "" {
				id.Value = name
				id.Token.Literal = name
				programs[id] = true
			}
		}
		return true
	})
	for _, statement := range program.Statements {
		walkSyntax(reflect.ValueOf(statement), func(node any) bool {
			if call, isCall := node.(*ast.InvocationExpression); isCall {
				if callee, named := call.Function.(*ast.Identifier); named && !programs[callee] && typechecker.WrittenBuiltinName(callee.Value) {
					call.Written = ast.CallIntrinsic
				}
			}
			return true
		})
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction {
			ownBinders(fn, func(any, string) bool { return false }, func(id *ast.Identifier) bool { return !programs[id] })
		}
	}
	return program, nil
}
