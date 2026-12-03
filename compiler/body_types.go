package compiler

// A type declared inside a body (docs/spec/90-backend.md section 5b).
//
// The parser reads `Name: type = ...` wherever it reads a statement, and
// the checker declares the type where the statement stands. The
// interpreter holds declarations as it meets them, so a session and `oak
// prove` run a body that declares a type and uses it. The C backend emits
// the types of a package ahead of its functions and has no place for one
// that a body declares: a use of it reached the C compiler as an
// undeclared `oak_P`, and a use of a sum type ended the code generator in
// a panic.
//
// The specification says where a function may be declared inside a body
// (docs/spec/10-syntax.md section 3) and nothing of a type: whether a body
// may declare one, where it is in scope, and whether it may share a name
// with a type of the package or of another body are not settled. The
// checker does not answer either: a record a body declares ends with its
// block, and a sum type a body declares is known to every body checked
// after it.
//
// So the declaration is refused for the compiled lanes alone, when the
// program names the type: the check belongs to code generation
// (Compilation.codegenChecks: Lower, and `oak vet`), and the checker's
// verdict is what it was for every command. A type that a body declares
// and nothing names is not emitted, and such a program builds as it did.

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// CodeBodyTypeNotLowered reports a type that is declared inside a body and
// named by the program, which no compiled lane has a place for.
const CodeBodyTypeNotLowered = "OAK-C0303"

// checkBodyTypes returns one diagnostic for each type that a body declares
// and the program names: by an identifier of its spelling anywhere but at
// the declaration, or, for a sum type, by a variant the checker typed as
// that type. The second is how a value of a sum type is made without its
// name, `s := .B(1)`.
func checkBodyTypes(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if root == nil {
		return nil
	}
	// The types bodies declare, in the order the source has them.
	var declared []*ast.ADTType
	declares := map[*ast.Identifier]bool{}
	for _, statement := range root.Statements {
		switch statement.(type) {
		case *ast.ADTType, *ast.InterfaceType, *ast.TagDeclaration:
			continue
		}
		walkNodes(statement, func(node ast.Node) {
			if decl, isType := node.(*ast.ADTType); isType && decl != nil && decl.Name != nil && !declares[decl.Name] {
				declares[decl.Name] = true
				declared = append(declared, decl)
				// A record is one variant under the declaration's own
				// name, which is no use of it.
				for _, variant := range decl.Variants {
					if variant != nil && variant.Name != nil && variant.Name.Value == decl.Name.Value {
						declares[variant.Name] = true
					}
				}
			}
		})
	}
	if len(declared) == 0 {
		return nil
	}

	// What the program names: every identifier that stands outside those
	// declarations, and every variant by the type the checker gave it. A
	// variant the checker recorded no type for counts for the sum types
	// that declare its label.
	named := map[string]bool{}
	variantOf := map[string][]string{}
	isDeclared := map[*ast.ADTType]bool{}
	for _, decl := range declared {
		isDeclared[decl] = true
		for _, variant := range sumVariants(decl) {
			variantOf[variant] = append(variantOf[variant], decl.Name.Value)
		}
	}
	walkSyntax(reflect.ValueOf(root), func(value any) bool {
		switch n := value.(type) {
		case *ast.ADTType:
			// What a declaration of a body names is read below, for the
			// declarations that are named themselves.
			return !isDeclared[n]
		case *ast.Identifier:
			if n != nil {
				named[n.Value] = true
			}
		case *ast.VariantExpression:
			if n == nil || n.Variant == nil {
				return true
			}
			var checked typechecker.Type
			if tc != nil {
				checked = tc.Env().CheckedExpressionType(n)
			}
			switch t := checked.(type) {
			case *typechecker.ADTType:
				named[t.Name] = true
			case *typechecker.GenericType:
				named[t.Name] = true
			case nil:
				for _, owner := range variantOf[n.Variant.Value] {
					named[owner] = true
				}
			}
		}
		return true
	})
	// A declaration that is named names what its definition spells: a
	// composition its parts, a record the types of its fields. One that
	// nothing names is not emitted, and what it spells is not either.
	for changed := true; changed; {
		changed = false
		for _, decl := range declared {
			if !named[decl.Name.Value] {
				continue
			}
			walkNodes(decl, func(node ast.Node) {
				if id, isName := node.(*ast.Identifier); isName && id != nil && !declares[id] && !named[id.Value] {
					named[id.Value] = true
					changed = true
				}
			})
		}
	}

	var diagnostics []*diagnostic.Diagnostic
	for _, decl := range declared {
		name := decl.Name.Value
		if !named[name] {
			continue
		}
		// The declaration is spelled as its file writes it: a member of a
		// package that is not the root has an internal name here.
		written := name
		if _, member, mangled := modules.Demangle(name); mangled {
			written = member
		}
		d := diagnostic.NewDiagnosticFromNodeWithCode(decl.Name, "compiler", CodeBodyTypeNotLowered,
			fmt.Sprintf("the type %s is declared inside a body and the program names it: no compiled lane has a place for a type that a body declares (docs/spec/90-backend.md section 5b)", written))
		d.AddNote("a command that generates no code takes the declaration, as it did; whether a body may declare a type, and where one is in scope, is not settled")
		d.AddHelp(fmt.Sprintf("declare %s in the package, outside the function: a declaration of the package is in scope in every body", written))
		diagnostics = append(diagnostics, d)
	}
	return diagnostics
}

// sumVariants returns the labels of the variants a sum type declares, and
// nothing for a record, a composition or a refinement, which declare
// none.
func sumVariants(decl *ast.ADTType) []string {
	if decl == nil || decl.Refinement != nil {
		return nil
	}
	var labels []string
	for _, variant := range decl.Variants {
		if variant == nil || variant.Name == nil {
			continue
		}
		if variant.Literal != nil {
			// A record or a composition is one variant that holds the
			// declaration's fields.
			if _, isRecord := variant.Literal.(*ast.RecordLiteral); isRecord {
				return nil
			}
			if infix, isInfix := variant.Literal.(*ast.InfixExpression); isInfix && infix.Operator == "&" {
				return nil
			}
		}
		labels = append(labels, variant.Name.Value)
	}
	return labels
}
