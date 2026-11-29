package main

// The phases of an internal-error report (internal/ice,
// docs/spec/15-diagnostics.md §13.1) that the commands enter themselves.
// The compiler enters its own (compiler/phases.go), the prover theorem
// proving (prove.TheoremsWith) and the test runner running tests
// (testrunner.Run); a command starts in the driver phase (cliapp.New).

import "github.com/SCKelemen/oak/internal/ice"

// enterCCompile marks the C stage of a build (compileC): from here the
// build cache is consulted, the program is written out, and the C compiler
// runs.
func enterCCompile() { ice.Enter(ice.CCompile) }

// enterLink marks the resolution of the manifests' native link inputs
// (linkArguments), the part of linking that a build through the C compiler
// does itself. The Oak linker is entered by compiler.EmitExecutable.
func enterLink() { ice.Enter(ice.Link) }

// phaseMark returns the function that resumes the phase now running. A
// build inside another command's work (the solver `oak prove` builds, a
// compiled witness, `oak install`) calls it when the build is done. It is
// called on the way out and never deferred, so a panic in the build leaves
// the phase that failed in place for the report.
func phaseMark() (resume func()) {
	outer := ice.Current()
	return func() { ice.Resume(outer) }
}
