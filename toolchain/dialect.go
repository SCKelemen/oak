package toolchain

// The C dialect (docs/spec/90-backend.md §2b). What the emitted C means is
// decided by one list of compiler flags, defined here and passed unchanged
// by every driver that compiles generated C: `oak build`, `oak run`, `oak
// install`, the prover's compiled witness and the Oak solver (cbuild.go),
// and the test harness (package testrunner). A test then exercises the
// program that ships. Flags that belong to one build (the optimization
// level, debug information, defines, sanitizers, warnings) stay with their
// caller and may differ; none of them may change what a loop, a
// floating-point expression or an overflow means.

// SemanticFlags returns the flags that decide what Oak's emitted C means.
// Callers put them after the driver's own arguments (the target selection,
// OAK_CFLAGS), so those cannot select another dialect, and add their own
// build flags after them.
func SemanticFlags() []string {
	return []string{
		// One language standard, and the one under which an Oak loop is
		// never assumed to terminate (§2b; §1: a backend preserves control
		// flow). C11 §6.8.5p6 lets a compiler assume that a loop terminates
		// when its controlling expression is not constant and it performs no
		// input or output, volatile access, synchronization or atomic
		// operation; C99 has no such rule. `oak test` used -std=c11 while
		// `oak build` used -std=c99, and clang deleted such a loop under
		// test only: a test passed for a function that never returns in the
		// built program.
		//
		// The rule rests on this choice alone. -fno-finite-loops would state
		// it directly, but only some compilers know that flag, finding out
		// means starting the compiler, and a build-cache hit starts none.
		// Measured on the emitted C of a diverging side-effect-free loop at
		// -O1 to -O3: Apple clang 21.0, LLVM clang 23.1 and `zig cc` 0.16
		// (clang 21.1) delete it under -std=c11 and keep it under -std=c99;
		// GNU gcc 16.2 keeps it under -std=c99. The tests of the dialect
		// compile such a loop with the flags the drivers pass and fail if a
		// compiler deletes it (TestDialectKeepsADivergingLoop here, the
		// runner's TestHangingCalleeFailsItsTest, the command line's
		// TestBuildAndTestShareTheCDialect).
		"-std=c99",
		// Floating-point expressions are evaluated as written, never
		// contracted (docs/spec/90-backend.md §7a).
		"-ffp-contract=off",
		// Emitted C relies on byte/slice view aliases and type-punning
		// across storage views; disable strict-aliasing assumptions so
		// optimizing compilers never reorder or drop aliased accesses.
		"-fno-strict-aliasing",
	}
}
