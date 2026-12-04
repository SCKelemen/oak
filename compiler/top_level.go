package compiler

// The top level of a source file (docs/spec/83-modules.md section 2). A
// file holds its package clause, its imports and package-level
// declarations; a statement there is a syntax error where it stands
// (OAK-P1007, parser.RejectTopLevelStatements), because nothing at the top
// level of a file runs and a statement that was accepted would be left out
// of the program. Both ways source reaches the parser apply the rule to
// every file they parse: Compilation.Parse for a bare source (WithSource),
// and the package loader (parseSource) for the files of a package
// directory, of the packages it imports, and for a file given alone, which
// is loaded as the root package of one file (WithFile, internal/pkgargs).
//
// A REPL session is the one program whose top-level statements run: the
// tree-walking evaluator runs its source in order (section 10). The REPL
// asks for that with WithTopLevelStatements.

// WithTopLevelStatements admits statements at the top level of the source:
// of a single source (WithSource), or of a session's own sources
// (WithSessionSources). The packages a session imports are files, and stay
// under the file rule. It is for a program that an evaluator runs from its
// first line, such as a REPL session, and for an expression parsed on its
// own. A build never sets it: the backends emit declarations only.
func (comp Compilation) WithTopLevelStatements() Compilation {
	comp.topLevelStatements = true
	return comp
}
