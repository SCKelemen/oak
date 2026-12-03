package compiler

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
)

// The import rules of a file (docs/spec/83-modules.md section 3). Two of
// them are about where an import stands and whether anything uses it, and
// each has one place that decides it, whether the program is a directory
// or a single file:
//
//   - Imports precede declarations in a file (section 3.2, OAK-M0111).
//     importPlacement decides it. The package loader asks it for each file
//     of a package (collectImports): a directory's files, and a file given
//     alone, which is the root package of one file (WithFile,
//     internal/pkgargs). The check stage asks it for a bare source
//     (lateImportDiagnostics), a text that has no loader (WithSource).
//   - An import that nothing uses is an error (section 3.3, OAK-M0107). The
//     loader decides it once it has resolved a package's references
//     (elaborate), for every package it loads. Only the loader can: a bare
//     source imports nothing but the bootstrap library.
//
// A single file used to escape both. A file whose only imports are
// import(std) and import(testing) compiled as a bare source, which
// splices the library in without the loader (compiler/stdlib.go) and looked
// at no import's place. A file that imports a package by path was compiled
// through the in-memory route written for the REPL, and that route waived
// the unused-import rule for every root it built. A session now asks for
// the waiver (WithImportsBeforeUse), and nothing else gets it; and a file
// given alone is loaded as its directory is, whatever it imports.
//
// The bootstrap imports splice the library in unqualified and bind no
// alias (section 9). The unused-import rule is about an alias (section
// 3.3), so there is nothing for it to report for one: a directory and a
// file alike accept an import(std) none of whose names is used. Whether
// that should be an error is not settled.

// WithImportsBeforeUse waives the unused-import rule (OAK-M0107) for a
// session's own sources (WithSessionSources): a REPL session submits an
// import before the input that uses it (docs/spec/83-modules.md section
// 10). The packages a session imports stay under the rule, and so does
// every other root: a file given alone holds its sources in memory as a
// session does (WithFile), and is a file.
func (comp Compilation) WithImportsBeforeUse() Compilation {
	comp.importsBeforeUse = true
	return comp
}

// WithJoinedFiles says that the single source is several files joined in
// name order, as `oak test` assembles a package whose files carry no
// package clause (docs/spec/110-testing.md, "Entry points and discovery").
// An import of a later file follows the declarations of an earlier one
// there, so the rule that imports precede declarations, which is a file's,
// is not applied to the joined text.
func (comp Compilation) WithJoinedFiles() Compilation {
	comp.joinedFiles = true
	return comp
}

// importPlacement follows the statements of one file, after its package
// clause, in order, and says of each import whether a declaration stands
// before it.
type importPlacement struct {
	declared bool
}

// next takes the file's next statement. For an import it returns the
// import and whether it follows a declaration; any other statement is a
// declaration, and the imports after it are late.
func (p *importPlacement) next(stmt ast.Statement) (imp *ast.ImportStatement, late bool) {
	imp, isImport := stmt.(*ast.ImportStatement)
	if !isImport {
		p.declared = true
		return nil, false
	}
	return imp, p.declared
}

// lateImport is the diagnostic for an import of file that follows a
// declaration. The file is the diagnostic's own, so it is rendered
// `file:line:column` as a syntax error of the file is.
func lateImport(imp *ast.ImportStatement, file string) *diagnostic.Diagnostic {
	d := diagnostic.NewDiagnosticFromNodeWithCode(imp, "compiler", CodeImportPlacement, "imports must precede declarations")
	d.File = file
	d.AddHelp("move the import above the first declaration of the file")
	return d
}

// afterPackageClause returns a file's statements after its package clause.
func afterPackageClause(statements []ast.Statement) []ast.Statement {
	if len(statements) != 0 {
		if _, isClause := statements[0].(*ast.PackageStatement); isClause {
			return statements[1:]
		}
	}
	return statements
}

// lateImportDiagnostics holds a bare source to the place of its imports: one OAK-M0111 at each import that follows a declaration,
// import(std) and import(testing) included, as the loader reports for a
// file of a package.
func lateImportDiagnostics(root *ast.Program, file string) []*diagnostic.Diagnostic {
	if root == nil {
		return nil
	}
	var diagnostics []*diagnostic.Diagnostic
	var placement importPlacement
	for _, stmt := range afterPackageClause(root.Statements) {
		if imp, late := placement.next(stmt); late {
			diagnostics = append(diagnostics, lateImport(imp, file))
		}
	}
	return diagnostics
}
