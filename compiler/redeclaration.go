package compiler

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
)

// A package declares a name once (docs/spec/83-modules.md section 2): the
// files of a package are a storage spelling of it, all of their
// declarations share one scope, and a type, an interface or a tag schema
// declared under a name the package has already declared is OAK-M0103. One
// place decides it, whether the program is a directory or a single file:
//
//   - declaredNames decides whether a declaration repeats a name, and
//     redeclaration is the diagnostic. The package loader asks them for
//     every declaration of every file of a package (collectDeclarations): a
//     directory's files, the sources of a session, and the one file of the
//     in-memory package a single file with package imports is compiled as
//     (internal/pkgargs). The check stage asks them for a file that
//     compiles alone (redeclarationDiagnostics).
//
// A single file used to escape the rule. A file whose only imports are
// import(std) and import(testing) takes the single-source path, which
// never builds the loader's table of a package's members, so a type
// declared twice in it reached the checker, which kept the second
// declaration, and the C emitter, which laid the record out by the first:
// `P` with `x: u8` and then with `x: u32` stored 300 as 44 in the built
// program, while `oak prove` decided the theorem that it is 300. The same
// file as the only file of a directory was refused.
//
// A second declaration of a value, a function or a binding, is the
// checker's to refuse (OAK-T1003), for a directory and for a file alike:
// the loader's table leaves it there, and so does this.

// declaredNames holds, for each name a package has declared so far, the
// file that declared it.
type declaredNames map[string]string

// declare records that file declares name as a member of kind. It reports
// the file of the earlier declaration, and true, when the declaration is a
// type, an interface or a tag schema under a name the package has already
// declared; that declaration is not recorded.
func (names declaredNames) declare(name string, kind modules.MemberKind, file string) (prior string, redeclared bool) {
	if prior, declared := names[name]; declared && kind != modules.KindValue {
		return prior, true
	}
	names[name] = file
	return "", false
}

// redeclaration is the diagnostic for a declaration of file that declares
// name again; prior is the file of the first declaration. The file is the
// diagnostic's own, so it is rendered `file:line:column`.
func redeclaration(stmt ast.Statement, file, name, prior string) *diagnostic.Diagnostic {
	d := diagnostic.NewDiagnosticFromNodeWithCode(stmt, "compiler", CodePackageClause, fmt.Sprintf("%s redeclared (first in %s)", name, prior))
	d.File = file
	return d
}

// redeclarationDiagnostics holds a file that compiles alone to the rule: it
// is the root package of one file (section 2, the single-file rule), and
// each declaration that repeats a name is reported as the loader reports
// it for a file of a directory.
func redeclarationDiagnostics(root *ast.Program, file string) []*diagnostic.Diagnostic {
	if root == nil {
		return nil
	}
	var diagnostics []*diagnostic.Diagnostic
	names := declaredNames{}
	for _, stmt := range root.Statements {
		name, kind, _, _, _ := declarationMember(stmt)
		if name == "" {
			continue
		}
		if prior, redeclared := names.declare(name, kind, file); redeclared {
			diagnostics = append(diagnostics, redeclaration(stmt, file, name, prior))
		}
	}
	return diagnostics
}
