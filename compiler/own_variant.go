package compiler

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
)

// A type that is another type (`Ow: type = u16`) has one variant, named
// like the type: a value is made by `Ow.Ow(300)`, or by `.Ow(300)` where
// the position gives the type, and read by a match on `.Ow(w)`
// (docs/spec/30-adts-patterns.md). The parser names that variant with the
// declaration's own identifier node. A variant's name is a label, which
// the pass that gives a package's declarations their internal names
// leaves as written (docs/spec/83-modules.md section 7); the declaration's
// name it renames, and the one node carried the internal name into the
// variant. The program's labels `.Ow` and `Ow.Ow` stayed as written and
// found no variant of that name: the same text was accepted in the root
// and refused in every other package (requests note, D88).

// ownVariantLabels gives the variant of each type of the file that is
// another type a node of its own for its name, so that the label stays as
// the program wrote it when the declaration is renamed. It runs before
// the pass walks the file.
func ownVariantLabels(program *ast.Program) {
	if program == nil {
		return
	}
	for _, statement := range program.Statements {
		declaration, isType := statement.(*ast.ADTType)
		if !isType || declaration == nil || declaration.Name == nil || declaration.Refinement != nil || len(declaration.Variants) != 1 {
			continue
		}
		variant := declaration.Variants[0]
		if variant == nil || variant.Name != declaration.Name || variant.Payload == nil || variant.Literal != nil {
			continue
		}
		label := *declaration.Name
		variant.Name = &label
	}
}

// variantNamesDeclaration reports whether a variant stands under the name
// of its declaration: the one variant of a type that is another type, of
// a record and of a record composition. declared is the declaration's
// name as a stage reads it, the written name in the root and the internal
// name in any other package, where the variant of a type that is another
// type keeps the written name as its label (ownVariantLabels).
func variantNamesDeclaration(variant *ast.ADTVariant, declared string) bool {
	if variant == nil || variant.Name == nil {
		return false
	}
	if variant.Name.Value == declared {
		return true
	}
	_, written, internal := modules.Demangle(declared)
	return internal && written == variant.Name.Value
}
