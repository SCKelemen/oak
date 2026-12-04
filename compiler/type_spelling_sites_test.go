package compiler

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// A checked type is spelled by one rule (library request D58).
//
// A stage behind the checker declares storage from type syntax: the
// annotation the lowering wrote on a binding, the shape it gave a list
// literal, the type a backend spells for a temporary. Each of these is
// written from a type the checker recorded, and is read back by its
// names. A program may declare a refinement under the name of a builtin
// type, `uint: type = u64 where value > 5`; a call of the name constructs
// the refinement, and where a type is written the name is the builtin's
// (docs/spec/20-types.md section 12). So the type of such a value is not
// its spelling, and a place that wrote the refinement's name had the next
// stage read the builtin: an inferred local of the refinement above was
// declared 32 bits wide, the elements of a list of `u8: type = u16 where
// value > 5` were stored as bytes, every build cut the value, and `oak
// prove` decided the theorem that says it is kept.
//
// Which name spells a value of a refinement is said in one place,
// typechecker.PrimitiveType.StorageSpelling: the refinement's, and its
// base where the refinement's name is one a type position gives to a
// builtin. This test reads the sources and builds nothing. It finds every
// function of the checker, the lowering, the compiler and the emitters
// that takes a checked type and returns syntax, and holds each to a
// record of what it does with a refinement:
//
//   - it asks the rule, itself or through a recorded function that does,
//     and the test finds that call in its body;
//   - it does not need the rule, with the reason;
//   - it is left for an owner, with what happens today.
//
// A function the record lacks fails the test, and so does a record whose
// function is gone: a new writer of type syntax is recorded with its mark,
// which is where a reviewer reads what it spells.
//
// What it cannot hold: a place that reads a checked type and writes
// something other than syntax. The emitters that do are listed at the
// end of the record with what they read, and the rows of
// TestAValueIsStoredAsTheCheckerTypedIt hold what the C backend then
// declares.

type spellerMark int

const (
	// spellerAsksTheRule: the body calls StorageSpelling, or a function recorded
	// with this mark.
	spellerAsksTheRule spellerMark = iota
	// spellerSpellsTheBase: the function writes the base of a primitive whatever
	// refinement it carries, and what it spells is the base's by the
	// language's rule.
	spellerSpellsTheBase
	// spellerWritesNoType: the syntax returned is no type.
	spellerWritesNoType
	// spellerLeftForAnOwner: the function spells a refinement by its name, and
	// a decision that is not this change's says what it should spell.
	spellerLeftForAnOwner
)

type typeSpeller struct {
	mark spellerMark
	// through names the calls the test looks for in the body of a
	// function that asks the rule.
	through []string
	why     string
}

var typeSpellers = map[string]typeSpeller{
	"typechecker.typeExpressionFor": {spellerAsksTheRule, []string{"StorageSpelling"},
		"the annotation the array-literal and defer rewrites stamp: a primitive by StorageSpelling"},
	"typechecker.declarationAnnotation": {spellerAsksTheRule, []string{"typeExpressionFor"},
		"the annotation the lowering writes on a binding and the shape it gives a list literal (LoweredDeclarationAnnotation, LoweredListLiteralShape): a primitive through typeExpressionFor; an instance of a generic type through ArgumentSpelling, recorded below"},
	"codegen.checkedTypeExpression": {spellerAsksTheRule, []string{"StorageSpelling"},
		"the one place the C backend spells a recorded type: temporaries, inferred signatures, the element of a view, the operand of an equality"},
	"codegen.callableTypeExpression": {spellerAsksTheRule, []string{"checkedTypeExpression"},
		"the signature of an inferred function value: every scalar through checkedTypeExpression; an instance of a generic type through ArgumentSpelling, recorded below"},
	"codegen.typeExpressionOf": {spellerAsksTheRule, []string{"checkedTypeExpression"},
		"the element of an owned array the equality functions name"},

	"typechecker.(*TypeChecker).layoutTypeExpression": {spellerSpellsTheBase, nil,
		"the type a layout query names for the layout model: layoutTypeName reads the carrier of a primitive and never a refinement, whose size, alignment and offsets are its base's"},
	"compiler.checkedTypeSyntax": {spellerSpellsTheBase, nil,
		"the type a size is computed of: PrimitiveType.Name, the base"},

	"lowering.NormalizeSliceBounds": {spellerWritesNoType, nil,
		"the two bounds of a slice, read against the sequence's type"},

	"typechecker.ArgumentSpelling": {spellerLeftForAnOwner, nil,
		"a type argument, for the substitution into a template and for a backend's name of an instance: a refinement by its name (typeAtom). The checker refuses an instance at a refinement named like a builtin type before any stage reads the spelling (OAK-T1101, the argument read back is the builtin), on every command. Whether a type may take such a name, and what an instance at one is, are the owner's (docs/notes/library-language-requests-2026-11.md, D58 and D59)"},
	"typechecker.(*TypeChecker).argumentSpelling": {spellerLeftForAnOwner, nil, "as ArgumentSpelling, for a substitution the checker resolves again"},
	"typechecker.spellArgument":                   {spellerLeftForAnOwner, nil, "the body of both"},
	"typechecker.spellStructuralArgument": {spellerLeftForAnOwner, nil,
		"an array, a view, a span and a function type among type arguments: each component by the speller it is handed, which is spellArgument"},
}

// What reads a checked type and writes no syntax, in the other lanes:
//
//   - codegen/lean leanTypeOf: the Lean type of a primitive is its base's
//     (PrimitiveType.Name). An annotation is read by its name, primitive
//     first, which is the checker's reading of a written type.
//   - codegen/metal fromChecker: the Metal type of a primitive is its
//     base's (PrimitiveType.Name).
//   - compiler checkedOptIRType, for core/wasm32: a value of a refinement
//     is outside the subset, whatever the refinement is named.
//   - the source inliner (compiler/inline.go) copies declared syntax: the
//     type of a temporary is the helper's declared result or parameter.

// spellerPackages are the packages whose functions the record covers,
// by directory from this one.
var spellerPackages = map[string]string{
	"typechecker": "../typechecker",
	"lowering":    "../lowering",
	"compiler":    ".",
	"codegen":     "../codegen",
	"lean":        "../codegen/lean",
	"metal":       "../codegen/metal",
	"evaluator":   "../evaluator",
	"discipline":  "../discipline",
}

func TestATypeIsSpelledByOneRule(t *testing.T) {
	found := map[string]*ast.FuncDecl{}
	for pkg, dir := range spellerPackages {
		entries, err := os.ReadDir(dir)
		if err != nil {
			t.Fatal(err)
		}
		fset := token.NewFileSet()
		for _, entry := range entries {
			name := entry.Name()
			if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
				continue
			}
			file, err := parser.ParseFile(fset, filepath.Join(dir, name), nil, 0)
			if err != nil {
				t.Fatal(err)
			}
			for _, decl := range file.Decls {
				fn, isFunc := decl.(*ast.FuncDecl)
				if !isFunc || fn.Body == nil || !takesCheckedType(fn) || !returnsSyntax(fn) {
					continue
				}
				found[pkg+"."+receiverName(fn)+fn.Name.Name] = fn
			}
		}
	}

	var names []string
	for name := range found {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		record, recorded := typeSpellers[name]
		if !recorded {
			t.Errorf("%s takes a checked type and returns syntax, and typeSpellers has no record of it: say whether it asks typechecker.PrimitiveType.StorageSpelling, does not need to, or is left, and why", name)
			continue
		}
		if record.mark != spellerAsksTheRule {
			continue
		}
		calls := calledNames(found[name])
		asked := false
		for _, through := range record.through {
			if calls[through] {
				asked = true
			}
		}
		if !asked {
			t.Errorf("%s is recorded as asking the rule through %v, and its body calls none of them", name, record.through)
		}
	}
	for name := range typeSpellers {
		if found[name] == nil {
			t.Errorf("typeSpellers records %s, and no such function takes a checked type and returns syntax", name)
		}
	}
	t.Logf("%d functions take a checked type and return syntax: %s", len(names), strings.Join(names, ", "))
}

// takesCheckedType reports a parameter of the checker's type interface or
// of its primitive type.
func takesCheckedType(fn *ast.FuncDecl) bool {
	for _, field := range fn.Type.Params.List {
		if checkedTypeSyntaxName(field.Type) {
			return true
		}
	}
	return false
}

func checkedTypeSyntaxName(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.StarExpr:
		return checkedTypeSyntaxName(e.X)
	case *ast.Ident:
		// Inside the checker's own package.
		return e.Name == "Type" || e.Name == "PrimitiveType"
	case *ast.SelectorExpr:
		pkg, qualified := e.X.(*ast.Ident)
		return qualified && pkg.Name == "typechecker" && (e.Sel.Name == "Type" || e.Sel.Name == "PrimitiveType")
	}
	return false
}

// returnsSyntax reports a result that is an expression of the program's
// syntax.
func returnsSyntax(fn *ast.FuncDecl) bool {
	if fn.Type.Results == nil {
		return false
	}
	for _, field := range fn.Type.Results.List {
		expr := field.Type
		if star, isStar := expr.(*ast.StarExpr); isStar {
			expr = star.X
		}
		selector, isSelector := expr.(*ast.SelectorExpr)
		if !isSelector {
			continue
		}
		if pkg, qualified := selector.X.(*ast.Ident); qualified && pkg.Name == "ast" && (selector.Sel.Name == "Expression" || selector.Sel.Name == "Identifier") {
			return true
		}
	}
	return false
}

func receiverName(fn *ast.FuncDecl) string {
	if fn.Recv == nil || len(fn.Recv.List) == 0 {
		return ""
	}
	expr := fn.Recv.List[0].Type
	if star, isStar := expr.(*ast.StarExpr); isStar {
		if ident, named := star.X.(*ast.Ident); named {
			return "(*" + ident.Name + ")."
		}
	}
	if ident, named := expr.(*ast.Ident); named {
		return ident.Name + "."
	}
	return ""
}

// calledNames lists the names a function's body calls: a function's, or
// the method of a selector.
func calledNames(fn *ast.FuncDecl) map[string]bool {
	names := map[string]bool{}
	ast.Inspect(fn.Body, func(node ast.Node) bool {
		call, isCall := node.(*ast.CallExpr)
		if !isCall {
			return true
		}
		switch callee := call.Fun.(type) {
		case *ast.Ident:
			names[callee.Name] = true
		case *ast.SelectorExpr:
			names[callee.Sel.Name] = true
		}
		return true
	})
	return names
}
