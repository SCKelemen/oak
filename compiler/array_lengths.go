package compiler

// The length of an array in a compiled lane (docs/spec/90-backend.md
// section 6d).
//
// A compiled lane holds a length in a u32: `len` returns one, and a view or
// a span is a pointer and a u32 (docs/spec/40-records.md section 6b). An
// owned array may have more elements than that. The lanes lay it out, zero
// it, index it and copy it, and what they cannot do is hold its length:
// `len(a)` of a 4294967297-element array was 1 in a built program, with a
// C compiler warning about the constant, and `a[:]` was a view of one
// element with no warning at all (found after #1104, which bounded the
// bytes of a type and left its element count).
//
// checkArrayLengths refuses the four expressions whose length is known,
// when the program is compiled, not to fit: `len(a)`, `view(&a)`,
// `span(&a)` and a slice of `a` whose bounds are omitted or literal. It is
// a restriction of the compiled lanes and not a rule of the language, which
// has not settled whether a length is a u32 (docs/spec/20-types.md section
// 11.0; road map Q29), so the check belongs to code generation
// (Compilation.codegenChecks: Lower, and `oak vet`). `oak prove` and the
// REPL are not held to it.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/typechecker"
)

// CodeArrayLength reports a length the compiled lanes cannot hold: `len`, a
// view, a span or a slice of an owned array of more elements than a u32
// counts (docs/spec/90-backend.md section 6d).
const CodeArrayLength = "OAK-R0307"

// laneLengthLimit is the largest length a compiled lane holds: the largest
// u32.
const laneLengthLimit = 1<<32 - 1

// arrayLengthCheck collects the diagnostics of checkArrayLengths.
type arrayLengthCheck struct {
	tc    *typechecker.TypeChecker
	model *layoutModel
	// instance names the instantiation being checked, " in fill[u64]", and
	// is empty outside one (docs/spec/15-diagnostics.md section 4).
	instance    string
	reported    map[arrayLengthSite]bool
	diagnostics []*diagnostic.Diagnostic
}

// arrayLengthSite is where one expression is written. A template is written
// once and checked once for each instantiation.
type arrayLengthSite struct {
	pkg, file string
	at        lsp.Range
	title     string
}

// checkArrayLengths returns one diagnostic for each expression of the
// program whose length a compiled lane cannot hold: `len(a)`, `view(&a)`
// and `span(&a)` where `a` is an owned array of more than 4294967295
// elements, and a slice of such an array that is known to have more.
//
// A slice with a bound computed at run time is not refused: its length is
// not known here, and most such slices fit.
func checkArrayLengths(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if root == nil || tc == nil || tc.Env() == nil {
		return nil
	}
	check := &arrayLengthCheck{tc: tc, model: newLayoutModel(root, tc), reported: map[arrayLengthSite]bool{}}
	for _, statement := range root.Statements {
		check.instance = ""
		if function, isFunction := statement.(*ast.FunctionStatement); isFunction {
			if len(function.TypeParams) != 0 {
				// A template is compiled through its instances.
				continue
			}
			if function.Name != nil {
				if _, specialized := tc.FunctionInstantiation(function.Name.Value); specialized {
					check.instance = " in " + tc.SourceSpellingOfName(function.Name.Value)
				}
			}
		}
		walkLoweredNodes(statement, func(node ast.Node) {
			switch expression := node.(type) {
			case *ast.InvocationExpression:
				check.call(expression)
			case *ast.SliceExpression:
				check.slice(expression)
			}
		})
	}
	return check.diagnostics
}

// call checks `len(a)`, `view(&a)` and `span(&a)`.
func (c *arrayLengthCheck) call(call *ast.InvocationExpression) {
	callee, named := call.Function.(*ast.Identifier)
	if !named || len(call.Arguments) != 1 {
		return
	}
	switch callee.Value {
	case "len":
		if array, count, over := c.longArray(call.Arguments[0]); over {
			c.report(call, fmt.Sprintf("len of %s%s is %d, and a compiled lane returns it as a u32, which holds at most %d", array, c.instance, count, uint64(laneLengthLimit)))
		}
	case "view", "span":
		borrow, isBorrow := call.Arguments[0].(*ast.PrefixExpression)
		if !isBorrow || borrow.Operator != "&" {
			return
		}
		if array, count, over := c.longArray(borrow.Right); over {
			c.report(call, fmt.Sprintf("a %s of %s%s has %d elements, and a compiled lane holds its length in a u32, which holds at most %d", callee.Value, array, c.instance, count, uint64(laneLengthLimit)))
		}
	}
}

// slice checks `a[low:high]` over an owned array. The slice is a view, and
// its length is high - low, where an omitted low bound is 0 and an omitted
// high bound is the array's length.
func (c *arrayLengthCheck) slice(slice *ast.SliceExpression) {
	array, count, over := c.longArray(slice.Seq)
	if !over {
		return
	}
	low, high := uint64(0), count
	if slice.Low != nil {
		bound, constant := constantBound(slice.Low)
		if !constant {
			return
		}
		low = bound
	}
	if slice.High != nil {
		bound, constant := constantBound(slice.High)
		if !constant {
			return
		}
		high = bound
	}
	if high < low || high-low <= laneLengthLimit {
		return
	}
	c.report(slice, fmt.Sprintf("this slice of %s%s has %d elements, and a compiled lane holds a view's length in a u32, which holds at most %d", array, c.instance, high-low, uint64(laneLengthLimit)))
}

// constantBound reads a slice bound that is written as a number: a literal,
// or a literal converted to an integer type (`u32(4)`).
func constantBound(bound ast.Expression) (uint64, bool) {
	switch written := bound.(type) {
	case *ast.IntegerLiteral:
		if written.Wide {
			return written.Magnitude(), true
		}
		if written.Value < 0 {
			return 0, false
		}
		return uint64(written.Value), true
	case *ast.InvocationExpression:
		callee, named := written.Function.(*ast.Identifier)
		if !named || len(written.Arguments) != 1 {
			return 0, false
		}
		switch callee.Value {
		case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "int", "uint", "ptr", "uptr":
			if literal, isLiteral := written.Arguments[0].(*ast.IntegerLiteral); isLiteral {
				return constantBound(literal)
			}
		}
	}
	return 0, false
}

// longArray reports an expression whose checked type is an owned array of
// more elements than a compiled lane's length holds, with the array's type
// as the source spells it and its element count. An array whose type is
// over the size limit of the target is left to that rule: it is reported
// where it is declared (compiler/type_sizes.go, OAK-R0306), and on a 32-bit
// target every array this long is one.
func (c *arrayLengthCheck) longArray(expression ast.Expression) (spelled string, count uint64, over bool) {
	array, isArray := c.tc.Env().CheckedExpressionType(expression).(*typechecker.ArrayType)
	if !isArray || array.IsSlice || array.IsSpan || array.Length <= laneLengthLimit {
		return "", 0, false
	}
	if syntax, ok := checkedTypeSyntax(array); ok && c.model.oversize(syntax) != nil {
		return "", 0, false
	}
	return c.tc.SourceSpelling(array), uint64(array.Length), true
}

// report adds one diagnostic at an expression, once.
func (c *arrayLengthCheck) report(expression ast.Expression, title string) {
	diag := diagnostic.NewDiagnosticFromNodeWithCode(expression, "compiler", CodeArrayLength, title)
	site := arrayLengthSite{pkg: diag.Package, file: diag.File, at: diag.Range, title: diag.Title}
	if c.reported[site] {
		return
	}
	c.reported[site] = true
	diag.AddNote("the compiled lanes lay such an array out, zero it, index it and copy it; what they have no place for is its length, which is a u32 in `len`, in a view and in a span there (docs/spec/90-backend.md section 6d). `oak prove` and the REPL are not held to this")
	diag.AddHelp("index the array, or take a slice of at most 4294967295 elements between bounds, `a[low:high]`")
	c.diagnostics = append(c.diagnostics, diag)
}
