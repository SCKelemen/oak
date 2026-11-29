package compiler

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Concurrent tests (docs/spec/110-testing.md, "Concurrent tests"): a
// declaration `Name: concurrent { setup { } thread { } thread { } check
// { } }` becomes one function per block before checking, so the checker,
// the borrow checker and every other pass see each thread body as the
// function it runs as, and `oak test` explores their interleavings under
// package modelcheck by calling them.

// concurrentPrefix starts every function a concurrent test becomes. A
// source name cannot begin with two underscores followed by `oak_`, so the
// functions never meet a declaration.
const concurrentPrefix = "__oak_concurrent_"

// ConcurrentFunctions names the functions the concurrent test name becomes:
// its setup, its threads in source order, and its check. The setup and
// check names are given whether or not the test has those clauses.
func ConcurrentFunctions(name string, threads int) (setup string, bodies []string, check string) {
	base := concurrentPrefix + name + "__"
	for i := 0; i < threads; i++ {
		bodies = append(bodies, fmt.Sprintf("%sthread%d", base, i))
	}
	return base + "setup", bodies, base + "check"
}

// lowerConcurrent replaces every concurrent test with its functions.
func lowerConcurrent(tree *SyntaxTree) {
	program := tree.Root
	found := false
	for _, stmt := range program.Statements {
		if _, isConcurrent := stmt.(*ast.ConcurrentDeclaration); isConcurrent {
			found = true
			break
		}
	}
	if !found {
		return
	}
	var out []ast.Statement
	for _, stmt := range program.Statements {
		decl, isConcurrent := stmt.(*ast.ConcurrentDeclaration)
		if !isConcurrent {
			out = append(out, stmt)
			continue
		}
		setup, bodies, check := ConcurrentFunctions(decl.Name.Value, len(decl.Threads))
		if decl.Setup != nil {
			out = append(out, concurrentFunction(decl.Name.Token, setup, decl.Setup, false))
		}
		for i, thread := range decl.Threads {
			out = append(out, concurrentFunction(decl.Name.Token, bodies[i], thread, false))
		}
		if decl.Check != nil {
			out = append(out, concurrentFunction(decl.Name.Token, check, decl.Check, true))
		}
	}
	program.Statements = out
}

// concurrentFunction is `name: (): () { block }`, or `name: (): Bool {
// block }` for a check.
func concurrentFunction(at token.Token, name string, block *ast.BlockStatement, check bool) *ast.FunctionStatement {
	nameToken := at
	nameToken.TokenKind = token.IDENT
	nameToken.Literal = name
	fn := &ast.FunctionStatement{
		Token: nameToken,
		Name:  &ast.Identifier{Token: nameToken, Value: name},
		Body:  &ast.BlockExpression{Token: block.Token, Block: block},
	}
	if check {
		boolToken := at
		boolToken.TokenKind = token.IDENT
		boolToken.Literal = "Bool"
		fn.ReturnType = &ast.Identifier{Token: boolToken, Value: "Bool"}
	}
	return fn
}
