package compiler

// Type-qualified variant construction (docs/spec/30-adts-patterns.md,
// docs/spec/83-modules.md section 3.4): `Shape.Line(3)` and `Shape.Dot` are
// spelled as member access on a type name. The parser cannot know that
// `Shape` names an ADT, so it produces the same nodes as a method call or a
// field access; this pass — run after module elaboration, so
// `geo.Shape.Line(3)` has already become `<internal>.Line(3)` — rewrites
// those shapes into VariantExpression nodes, which the checker, lowering, and
// backend already handle. Only names declared as ADTs in the program are
// rewritten, and only members that are variants of that ADT; everything else
// is left for the checker to judge.

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

func lowerQualifiedVariants(program *ast.Program) error {
	adts := map[string]map[string]bool{}
	// written are the types the root declares under a name it gave up
	// (ast.GivenUpName, compiler/builtin_shadow.go), by the name the
	// program wrote, each with the package of its declaration. In the
	// root's own text one identifier keeps that spelling before a dot:
	// the name of a type parameter inside the declaration that has it
	// (docs/spec/20-types.md section 11.0b), `u8.Left(x)` in
	// `g[u8]: (x: u32): u32` beside a sum type `u8` of the root. The form
	// is the variant's there as it was when the type stood under its
	// name, and an instance replaces the type with the parameter's
	// argument: left a member access, it was refused as an undefined
	// name where one file is told that the argument is no sum type.
	type givenUp struct {
		variants map[string]bool
		pkg      string
	}
	written := map[string]givenUp{}
	for _, stmt := range program.Statements {
		adt, ok := stmt.(*ast.ADTType)
		if !ok || adt.Name == nil {
			continue
		}
		variants := map[string]bool{}
		for _, variant := range adt.Variants {
			if variant.Name != nil {
				variants[variant.Name.Value] = true
				// The one variant of a record, of a refinement and of a
				// declaration that names itself stands under the
				// declaration's name and shares its identifier, and with
				// it the spelling a declaration of the root takes for a
				// name it gives up (ast.GivenUpName,
				// compiler/builtin_shadow.go). The program writes that
				// label as it wrote the name, `len.len(42)`, and the form
				// is the variant's as it was: left a member access, it
				// was refused as an undefined name where one file is told
				// that the type is no sum type.
				if written, givenUp := ast.GivenUp(variant.Name.Value); givenUp {
					variants[written] = true
				}
			}
		}
		adts[adt.Name.Value] = variants
		if name, gaveUp := ast.GivenUp(adt.Name.Value); gaveUp {
			pkg, _ := adt.Name.Token.Origin()
			written[name] = givenUp{variants: variants, pkg: pkg}
		}
	}
	if len(adts) == 0 {
		return nil
	}
	qualified := func(expr ast.Expression) (*ast.Identifier, *ast.Identifier, bool) {
		access, isAccess := expr.(*ast.IndexExpression)
		if !isAccess || !access.Dot {
			return nil, nil, false
		}
		typeName, isType := access.Left.(*ast.Identifier)
		variant, isVariant := access.Index.(*ast.Identifier)
		if !isType || !isVariant {
			return nil, nil, false
		}
		variants, isADT := adts[typeName.Value]
		if !isADT {
			// The written name of a type the root gave up, in the text of
			// the package that declares it.
			if own, isOwn := written[typeName.Value]; isOwn {
				if pkg, _ := typeName.Token.Origin(); pkg == own.pkg {
					variants, isADT = own.variants, true
				}
			}
		}
		if !isADT || !variants[variant.Value] {
			return nil, nil, false
		}
		return typeName, variant, true
	}
	return transformSyntax(reflect.ValueOf(program), func(e ast.Expression) (ast.Expression, error) {
		switch n := e.(type) {
		case *ast.InvocationExpression:
			// Type.Variant(payload): exactly one argument is a payload.
			if typeName, variant, ok := qualified(n.Function); ok && len(n.Arguments) == 1 {
				return &ast.VariantExpression{
					BaseNode: n.BaseNode,
					Token:    n.Token,
					TypeName: typeName,
					Variant:  variant,
					Payload:  n.Arguments[0],
				}, nil
			}
		case *ast.IndexExpression:
			// Type.Variant without payload.
			if typeName, variant, ok := qualified(n); ok {
				return &ast.VariantExpression{
					BaseNode: n.BaseNode,
					Token:    n.Token,
					TypeName: typeName,
					Variant:  variant,
				}, nil
			}
		}
		return e, nil
	})
}
