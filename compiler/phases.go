package compiler

// Where the pipeline enters the phases an internal-error report names
// (internal/ice, docs/spec/15-diagnostics.md §13.1). A stage function is
// the scope of the phases it enters (Stage.Then, Stage.Map):
//
//   - Parse: module loading for a package build, with parsing inside it
//     for each file (parseFile); parsing alone for a single source.
//   - check: elaboration, inlining, type checking, optimization, native
//     lowering, borrow checking, then discipline and effect analysis, each
//     entered where its first statement is.
//   - Lower: lowering.
//   - The Emit stages: code generation, or linking for EmitExecutable.
//
// The command enters C compilation and the resolution of link inputs
// (cbuild.go), the prover enters theorem proving (prove.TheoremsWith), and
// the test runner enters running tests (testrunner.Run).

import "github.com/SCKelemen/oak/internal/ice"

// parseFile reads one file of a package as the parsing phase. The loader
// around it is the module-loading phase, which resumes when the file is
// read, so a parser panic is reported as one whether the build was given
// the file or the directory that holds it.
func (l *moduleLoader) parseFile(path, text string) (*packageFile, bool) {
	outer := ice.Enter(ice.Parse)
	file, ok := l.parseSource(path, text)
	ice.Resume(outer)
	return file, ok
}
