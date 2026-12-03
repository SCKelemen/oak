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
	// CodeBareSource rejects what a source that is compiled without the
	// package loader cannot hold: an import of a package by path, and a
	// nested module, which is a package (docs/spec/83-modules.md sections
	// 2 and 3.5; bareSourceDiagnostics).
	CodeBareSource = "OAK-M0119"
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

// bareSourceDiagnostics holds a bare source to what it can be: a text that
// is compiled without the package loader (WithSource) is one package of
// one text, and loads no other. An import of a package by path and a
// nested module, which is a package (docs/spec/83-modules.md section 3.5),
// each need the loader, and are refused where they stand (OAK-M0119). A
// bootstrap import that is bound is the loader's refusal of the same
// import, with its code (OAK-M0111, section 9).
//
// placed says that the source is held to the place of its imports
// (lateImportDiagnostics), which every bare source is but the joined files
// of `oak test`. An import that follows a declaration is then refused for
// where it stands, and for nothing else: that is the first thing wrong
// with it, and all the loader says of such an import of a file.
//
// A file given to a command is no bare source: it is loaded as the root
// package of one file (WithFile, internal/pkgargs), and may hold both.
// What still is one: the files of a package without a package clause
// under `oak test` and `oak prove`, which are joined into one source
// (docs/spec/110-testing.md), and the one file of the commands that take
// a self-contained file. Those met the checker with a nested module in
// the tree, which it does not know (`unknown statement type:
// *ast.ModuleDeclaration`, the fallback code), and the splice of the
// library with the import, which it refused in a line without a code or a
// place (`import: unsupported module "host"`).
func bareSourceDiagnostics(root *ast.Program, file string, placed bool) []*diagnostic.Diagnostic {
	if root == nil {
		return nil
	}
	var diagnostics []*diagnostic.Diagnostic
	refuse := func(at ast.Node, code, title string) *diagnostic.Diagnostic {
		d := diagnostic.NewDiagnosticFromNodeWithCode(at, "compiler", code, title)
		d.File = file
		diagnostics = append(diagnostics, d)
		return d
	}
	explain := func(d *diagnostic.Diagnostic) {
		// The name of the module and the path of the import are the
		// program's, as it wrote them, and the texts hold no name the
		// compiler made: `module a__b` is not printed as a member `b` of a
		// package `a` (docs/spec/15-diagnostics.md section 4).
		d.AsWritten = true
		d.AddNote("a file given to a command by itself is loaded as a package, and so is a directory (docs/spec/115-tooling.md section 1); the files of a package without a package clause that `oak test` and `oak prove` join into one source are not, nor is the one file of `oak prove --certify`, `--synthesize` and `--solver self`")
		d.AddHelp("for `oak test` and `oak prove` of a directory, begin each file of the package with a package clause, such as `package main`: the package is then loaded as a directory is")
	}
	var placement importPlacement
	for _, stmt := range afterPackageClause(root.Statements) {
		if _, late := placement.next(stmt); late && placed {
			continue
		}
		switch s := stmt.(type) {
		case *ast.ModuleDeclaration:
			var at ast.Node = s
			name := "a nested module"
			if s.Name != nil {
				at, name = s.Name, "the nested module "+s.Name.Value
			}
			explain(refuse(at, CodeBareSource, name+" is a package, and this source is compiled without the package loader"))
		case *ast.ImportStatement:
			switch {
			case s.Path == nil:
				refuse(s, CodeImportPathInvalid, "import without a path")
			case bootstrapImports[s.Path.Value] && (s.Alias != nil || s.Signature != nil):
				refuse(s, CodeImportPlacement, fmt.Sprintf("the bootstrap import %s is unqualified and cannot be bound or sealed", s.Path.Value))
			case !bootstrapImports[s.Path.Value]:
				explain(refuse(s, CodeBareSource, fmt.Sprintf("import %q names a package, and this source is compiled without the package loader: it imports std and testing alone", s.Path.Value)))
			}
		}
	}
	return diagnostics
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
