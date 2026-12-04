package compiler

import "github.com/SCKelemen/oak/diagnostic"

// The reserved identifiers of a bare source
// (docs/spec/83-modules.md section 7).
//
// No source may write an identifier that contains `__`, the sequence that
// joins a package to a member in the names the compiler makes, or one that
// ends in a native ABI suffix. The loader asks that of every file of a
// package before it elaborates (moduleLoader.elaborate), a file given
// alone among them (WithFile). A bare source (WithSource) never meets the
// loader, so the check stage asks the rule of it, with the loader's own
// function (reservedIdentifierDiagnostics) and on the text as it was
// written: before a return is lowered (Compilation.Parse), and before a
// driver's rewrites add the declarations they generate, whose names are
// the compiler's to spell. The files `oak test` joins are held to it as
// one file.
//
// One kind of file is written by oak itself and is given to the compiler as
// a bare source (internal/pkgargs.GeneratedFile): the witness driver of
// the prover's shell, which holds the
// text of a program and, after it, the obligations the shell generated for
// it, under the names the compiler gives such declarations
// (prove/solver/witness.oak). WithGeneratedSource is the door for that
// file, and `oak build --generated` is how the shell asks for it. The door
// opens for the sequence and for nothing else: the file is still held to
// one declaration of a name, to the place of its imports, to the native ABI
// suffixes, and to everything the checks after this one ask. It is not a
// way to give a name the meaning of the compiler's: a backend that lowers
// a builtin to a function of the standard library is told which function
// that is by the build (utf8Validator), and never finds it by a spelling.

// WithGeneratedSource says that the single source is a file oak itself
// wrote, so that its identifiers may contain `__`. It is for the tools of
// the compiler that build a file they generated, not for a program.
func (comp Compilation) WithGeneratedSource() Compilation {
	comp.generatedSource = true
	return comp
}

// reservedNames are the reserved identifiers a bare source spells: what the parse found before a return was lowered, or, for a file
// without a candidate spelling at parse, what the parsed tree holds.
func (comp Compilation) reservedNames(tree *SyntaxTree) []*diagnostic.Diagnostic {
	if len(tree.returnSourceDiagnostics) != 0 {
		return tree.returnSourceDiagnostics
	}
	return reservedIdentifierDiagnostics(tree.Root, tree.Source.Path, !comp.generatedSource)
}
