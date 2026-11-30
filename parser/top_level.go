package parser

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
)

// What a source file holds (docs/spec/83-modules.md section 2): its package
// clause, its imports, and package-level declarations, among them
// `static_assert` claims (docs/spec/40-records.md section 6b). Nothing at
// the top level of a file runs. A program starts at `main`, and a top-level
// binding is static storage, initialized before any code runs
// (docs/spec/60-effects-allocation.md section 10a). A statement there would
// be checked and then left out of the program, so it is a syntax error where
// it stands (OAK-P1007), never a statement that is accepted and not run.
//
// A statement has one grammar: a block's, a file's and the REPL's, whose
// session is the one program that runs its top-level statements (section
// 10). So the parser accepts the statement, and whoever parses a source file
// (Compilation.Parse, the package loader) hands the tree to
// RejectTopLevelStatements.

// topLevelStatementLimit is the number of statements one file is told
// about. A file of nothing but statements, such as a script given to the
// compiler, is one mistake made many times; the count of the rest follows
// the last one reported.
const topLevelStatementLimit = 10

// RejectTopLevelStatements records an error at each statement of program
// that a source file cannot hold: at the top level, and in the body of a
// nested module, which is a package's single file (section 3.5). It records
// nothing for a program that has syntax errors, because what the parser
// recovered from them is not what the programmer wrote.
func (p *Parser) RejectTopLevelStatements(program *ast.Program) {
	if program == nil || p.errorSince(0) {
		return
	}
	var last *diagnostic.Diagnostic
	unlisted := p.rejectStatements(program.Statements, "at the top level of a file", &last, 0) - topLevelStatementLimit
	switch {
	case last == nil || unlisted <= 0:
	case unlisted == 1:
		last.AddNote("1 more statement of this file is not listed")
	default:
		last.AddNote(fmt.Sprintf("%d more statements of this file are not listed", unlisted))
	}
}

// rejectStatements reports the statements among a package body's forms and
// returns how many it has met, reported or not, counting from met.
func (p *Parser) rejectStatements(statements []ast.Statement, place string, last **diagnostic.Diagnostic, met int) int {
	for index, stmt := range statements {
		if module, nested := stmt.(*ast.ModuleDeclaration); nested {
			if module.Body != nil {
				met = p.rejectStatements(module.Body.Statements, "in the body of a nested module", last, met)
			}
			continue
		}
		form := statementForm(stmt)
		if form == "" {
			continue
		}
		met++
		if met > topLevelStatementLimit {
			continue
		}
		start := statementStart(stmt)
		d := diagnostic.NewDiagnosticFromTokenWithCode(p.anchor(&start), "parser", CodeTopLevelStatement,
			fmt.Sprintf("%s cannot stand %s, which holds imports and declarations: nothing there runs", form, place))
		d.AddHelp(statementHelp(statements[:index], stmt, start))
		p.diagnostics.AddDiagnostic(d)
		*last = d
	}
	return met
}

// statementForm names a statement that a source file cannot hold, and
// answers "" for the forms it can: the package clause, an import, a
// declaration, and a `static_assert` claim, which the compiler decides and
// never runs.
func statementForm(stmt ast.Statement) string {
	switch s := stmt.(type) {
	case *ast.PackageStatement, *ast.ImportStatement, *ast.ModuleDeclaration,
		*ast.FunctionStatement, *ast.VariableDeclaration, *ast.ADTType,
		*ast.InterfaceType, *ast.TagDeclaration, *ast.LiteralsDeclaration,
		*ast.ConcurrentDeclaration, *ast.ProtocolDeclaration:
		return ""
	case *ast.ExpressionStatement:
		call, isCall := s.Expression.(*ast.InvocationExpression)
		switch {
		case s.Discard:
			return "a discard"
		case !isCall:
			return "an expression"
		case calleeName(call) == "static_assert":
			return ""
		}
		return "a call"
	case *ast.AssignmentStatement, *ast.IndexAssignmentStatement:
		return "an assignment"
	case *ast.BlockStatement:
		if s.Order != "" {
			return "an order block"
		}
		return "a block"
	case *ast.WhileStatement:
		return "a loop"
	case *ast.BreakStatement:
		return "a break"
	case *ast.UnsafeBlock:
		return "an unsafe block"
	}
	return "a statement"
}

// statementHelp says where the statement belongs. A block that follows
// `name: T` on its line reads as that name's body, and the name is a
// variable of type T: a function's type has a parameter list. An `assert`
// that was meant to hold of the program has a compile-time form.
func statementHelp(before []ast.Statement, stmt ast.Statement, start token.Token) string {
	switch s := stmt.(type) {
	case *ast.BlockStatement:
		if s.Order != "" || len(before) == 0 {
			break
		}
		variable, isVariable := before[len(before)-1].(*ast.VariableDeclaration)
		if !isVariable || variable.Name == nil || variable.Type == nil || variable.Value != nil || variable.Name.Token.Line != start.Line {
			break
		}
		name, typ := variable.Name.Value, variable.Type.String()
		return fmt.Sprintf("%s: %s before it declares a variable; a function is written with its parameter list, %s: (): %s { ... }", name, typ, name, typ)
	case *ast.ExpressionStatement:
		if call, isCall := s.Expression.(*ast.InvocationExpression); isCall && !s.Discard && calleeName(call) == "assert" {
			return "state a fact the compiler decides with static_assert(...), or move the assertion into a function"
		}
	}
	return "move it into a function; a program starts at main"
}

// calleeName is the name a call names directly, or "".
func calleeName(call *ast.InvocationExpression) string {
	if name, isName := call.Function.(*ast.Identifier); isName && name != nil {
		return name.Value
	}
	return ""
}

// statementStart is the first token of a statement. A statement's own token
// is that token, except for an index or field assignment, `a[i] = v`, which
// carries its `=` and begins where its target does.
func statementStart(stmt ast.Statement) token.Token {
	if assignment, isIndexed := stmt.(*ast.IndexAssignmentStatement); isIndexed && assignment.Target != nil {
		if start, found := expressionStart(assignment.Target); found {
			return start
		}
	}
	start, _ := ownToken(stmt)
	return start
}

// expressionStart is the first token of an expression: the token of the
// operand that an index, a call, a slice, an infix operator or a match
// stands to the right of, however many of them are stacked.
func expressionStart(expr ast.Expression) (token.Token, bool) {
	for {
		var left ast.Expression
		switch e := expr.(type) {
		case *ast.IndexExpression:
			if e != nil {
				left = e.Left
			}
		case *ast.InvocationExpression:
			if e != nil {
				left = e.Function
			}
		case *ast.SliceExpression:
			if e != nil {
				left = e.Seq
			}
		case *ast.InfixExpression:
			if e != nil {
				left = e.Left
			}
		case *ast.MatchExpression:
			if e != nil {
				left = e.Scrutinee
			}
		}
		if left == nil {
			return ownToken(expr)
		}
		expr = left
	}
}

// ownToken is the token a node carries: every statement and expression node
// has one, as a field of its own.
func ownToken(node ast.Node) (token.Token, bool) {
	value := reflect.ValueOf(node)
	for value.Kind() == reflect.Pointer || value.Kind() == reflect.Interface {
		if value.IsNil() {
			return token.Token{}, false
		}
		value = value.Elem()
	}
	if value.Kind() != reflect.Struct {
		return token.Token{}, false
	}
	for i := 0; i < value.NumField(); i++ {
		if !value.Type().Field(i).IsExported() {
			continue
		}
		if tok, isToken := value.Field(i).Interface().(token.Token); isToken {
			return tok, true
		}
	}
	return token.Token{}, false
}
