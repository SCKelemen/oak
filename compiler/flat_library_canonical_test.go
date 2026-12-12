package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/opt"
)

// PERF-5: the flat bootstrap library is spliced into the program before the
// first check, which reads every declaration of it. Post-specialization
// canonicalization used to rewrite identities (x + 0, x << 0) in those same
// declarations, and that one rewrite made the compiler re-typecheck the
// whole program, library included. The library is unchanged between the two
// checks, so the rewrite buys nothing there: the declarations the flat
// library was spliced with are left as the first check read them.
func TestFlatLibraryIsNotCanonicalizedAgain(t *testing.T) {
	source := `package main

import(std)

main: (): i32 {
  42
}
`
	comp := New().WithSource("flat_library_recheck.oak", source)
	comp.options.InlineHelpers = true

	// One check validates the inline candidates against the source, and one
	// checks the program. A third is the post-specialization validation the
	// unchanged library used to force.
	counts := countsOf(t, comp)
	checks, ok := counts.Value("type-checks")
	if !ok {
		t.Fatal("the compiler counted no type-checks")
	}
	if checks != 2 {
		t.Fatalf("import(std) took %d whole-program type-checks, want 2: the unchanged flat library was canonicalized and rechecked", checks)
	}
}

// The skip is for the library's own declarations, not a switch that turns
// post-specialization canonicalization off: a user generic instantiated by
// the first check is still canonicalized and still forces the validation
// check, with the flat library in the program.
func TestFlatLibraryDoesNotSkipUserCanonicalization(t *testing.T) {
	source := `package main

import(std)

canonicalUser[T]: (x: u32, witness: T): u32 {
  a: u32 = x + u32(0)
  a >> u32(0)
}

main: (): i32 {
  canonicalUser(u32(42), u8(0)) == u32(42) ? 42 | 1
}
`
	comp := New().WithSource("flat_library_user_canonical.oak", source)
	comp.options.InlineHelpers = true
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}

	var specialized *ast.FunctionStatement
	for _, statement := range model.Tree.Root.Statements {
		function, ok := statement.(*ast.FunctionStatement)
		if ok && function.Name != nil && strings.HasPrefix(ast.SourceSpelling(function.Name.Value), "canonicalUser_") {
			specialized = function
			break
		}
	}
	if specialized == nil {
		t.Fatal("canonicalUser[T] was not monomorphized before canonicalization")
	}
	if body := specialized.Body.String(); strings.Contains(body, " + ") || strings.Contains(body, " >> ") {
		t.Fatalf("specialized user body was not canonicalized: %s", body)
	}

	found := false
	for _, remark := range model.Optimizations.Remarks {
		if remark.Transform == OptimizationCanonicalInteger && strings.HasPrefix(remark.Function, "canonicalUser_") {
			found = true
			if remark.Kind != opt.Passed || !strings.Contains(remark.Message, "post-specialization program re-typechecked") {
				t.Fatalf("user canonicalization remark = %+v", remark)
			}
		}
	}
	if !found {
		t.Fatalf("no integer canonicalization remark for the user specialization: %+v", model.Optimizations.Remarks)
	}
}
