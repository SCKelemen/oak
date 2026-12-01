package compiler

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// These refusals were plain errors: a line of text with no code, no place
// and nothing for an editor to show (docs/spec/15-diagnostics.md section
// 1). Each is a diagnostic here, built where the refusal is known, with the
// words it had.

const (
	// CodeSourceEncoding rejects a source file that is not valid UTF-8, at
	// the first byte that is not (docs/spec/70-strings.md section 8): a
	// single file and a file of a package alike.
	CodeSourceEncoding = "OAK-S0501"
	// CodeSugarImport rejects library sugar (a fluent builder call, a
	// derived codec, a typed text literal) that resolves to a member of a
	// standard library package the program does not import
	// (docs/spec/83-modules.md section 9).
	CodeSugarImport = "OAK-M0118"
)

// sourceEncodingError is the rejection of a single source file that is not
// valid UTF-8 at the byte offset. The place is the line of that byte and
// the column after the text before it, as the package loader gives it.
func sourceEncodingError(text SourceText, offset int) error {
	d := diagnostic.NewDiagnosticWithCode(byteOffsetRange(text.Text, offset), "source", CodeSourceEncoding,
		fmt.Sprintf("source is not valid UTF-8 at byte offset %d", offset))
	d.File = text.Path
	return &DiagnosticError{Phase: "source", Diagnostics: []*diagnostic.Diagnostic{d}}
}

// libraryExportConflict is the rejection of a declaration of the program
// that repeats a name the spliced standard library declares. The library's
// names are in scope unqualified wherever it is spliced, and Oak has no
// shadowing (docs/spec/83-modules.md section 9), so this is the condition
// of typechecker.CodeRedeclared, reported at the name that repeats.
func libraryExportConflict(stmt ast.Statement, name string) error {
	var at ast.Node = stmt
	switch s := stmt.(type) {
	case *ast.ADTType:
		at = s.Name
	case *ast.FunctionStatement:
		at = s.Name
	case *ast.VariableDeclaration:
		at = s.Name
	case *ast.InterfaceType:
		at = s.Name
	case *ast.LiteralsDeclaration:
		at = s.Name
	}
	d := diagnostic.NewDiagnosticFromNodeWithCode(at, "typechecker", typechecker.CodeRedeclared,
		fmt.Sprintf("declaration %q conflicts with a standard library export", name))
	return &DiagnosticError{Phase: "typecheck", Diagnostics: []*diagnostic.Diagnostic{d}}
}

// sugarImportError is the rejection of library sugar whose flat name
// belongs to a standard library package the program does not import, at
// the name the sugar resolves: the name after the dot of a fluent call, or
// a name of generated code, which is at the clause that asked for the code
// (compiler/generated.go).
func sugarImportError(at ast.Node, message string) error {
	d := diagnostic.NewDiagnosticFromNodeWithCode(at, "compiler", CodeSugarImport, message)
	return &DiagnosticError{Phase: "modules", Diagnostics: []*diagnostic.Diagnostic{d}}
}
