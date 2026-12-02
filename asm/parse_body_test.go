package asm

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/asm/asmtest"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A test's Oak body is parsed and not checked, so the test stands in for
// the checker where the verifier asks for the checker's fact: the calls
// spelled as a library's are marked as the library's (asmtest).
// parseSignatureWithBody parses an Oak function declaration that may carry
// a body — the specification side of §8 verification in tests.
func parseSignatureWithBody(source string) (*ast.FunctionStatement, error) {
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		return nil, fmt.Errorf("%s", strings.Join(errors, "; "))
	}
	if program == nil || len(program.Statements) != 1 {
		return nil, fmt.Errorf("expected exactly one function declaration")
	}
	fn, ok := program.Statements[0].(*ast.FunctionStatement)
	if !ok || fn.Name == nil {
		return nil, fmt.Errorf("not a function declaration")
	}
	asmtest.MarkLibraryCalls(fn)
	return fn, nil
}
