package toolchain

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
)

// The C dialect (docs/spec/90-backend.md §2b). What the emitted C means is
// decided by one list of compiler flags, defined here and passed unchanged
// by every driver that compiles generated C: `oak build`, `oak run`, `oak
// install`, the prover's compiled witness and the Oak solver (cbuild.go),
// and the test harness (package testrunner). A test then exercises the
// program that ships. Flags that belong to one build (the optimization
// level, debug information, defines, sanitizers, warnings) stay with their
// caller and may differ; none of them may change what a loop, a
// floating-point expression or an overflow means.

// dialectFlags are the semantic flags every driver passes.
var dialectFlags = []string{
	// One language standard. C11 §6.8.5p6 lets a compiler assume that a
	// loop terminates when its controlling expression is not constant and
	// it performs no input or output, volatile access, synchronization or
	// atomic operation; C99 has no such rule. `oak test` used -std=c11
	// while `oak build` used -std=c99, and clang deleted such a loop under
	// test only: a test passed for a function that never returns in the
	// built program.
	"-std=c99",
	// Floating-point expressions are evaluated as written, never
	// contracted (docs/spec/90-backend.md §7a).
	"-ffp-contract=off",
}

// optionalFlags are semantic flags passed to a compiler that accepts them.
var optionalFlags = []string{
	// An Oak loop is never assumed to terminate (docs/spec/90-backend.md
	// §2b, and §1: a backend preserves control flow). -std=c99 already
	// withholds the assumption; this flag states the rule itself, so it
	// does not rest on the choice of standard. Measured on the emitted C
	// of a diverging side-effect-free loop: Apple clang 21.0, LLVM clang
	// 23.1 and `zig cc` 0.16 (clang 21.1) delete the loop at -O1 to -O3
	// under -std=c11 and keep it once this flag is added; GNU gcc 16.2
	// accepts the flag and reports the assumption off for C at every
	// level, so there it restates the default. A compiler that does not
	// know the flag rejects it, which is why it is asked (accepts) and
	// not assumed; where it is refused the standard alone holds the rule.
	"-fno-finite-loops",
}

// SemanticFlags returns the flags that decide what Oak's emitted C means,
// for the compiler cc invoked with args (the driver's own arguments: the
// target selection, OAK_CFLAGS). Callers put them after args, so a user's
// arguments cannot select another dialect, and add their own build flags
// after them. ctx bounds the question asked of the compiler.
func SemanticFlags(ctx context.Context, cc string, args []string) []string {
	flags := append([]string{}, dialectFlags...)
	for _, flag := range optionalFlags {
		if accepts(ctx, cc, args, flag) {
			flags = append(flags, flag)
		}
	}
	return flags
}

// SemanticFlags is the dialect for this driver: SemanticFlags for its path
// and arguments, with no deadline, as the compile that follows has none.
func (d Driver) SemanticFlags() []string {
	return SemanticFlags(context.Background(), d.Path, d.Args)
}

var (
	acceptedMu sync.Mutex
	accepted   = map[string]bool{}
)

// accepts reports whether cc, invoked with args, takes flag. The answer is
// the compiler's own: one compile of a one-line translation unit with the
// flag, asked once per compiler and argument list in a process. The probe
// compiles to an object (-c -o) because that is the one form every driver
// implements; `zig cc -fsyntax-only` fails on any input. A compiler that
// cannot be run, or a probe cut short by ctx, counts as a refusal for this
// call, and only a completed probe is remembered.
func accepts(ctx context.Context, cc string, args []string, flag string) bool {
	if cc == "" {
		return false
	}
	key := strings.Join(append(append([]string{cc}, args...), flag), "\x00")
	acceptedMu.Lock()
	defer acceptedMu.Unlock()
	if known, ok := accepted[key]; ok {
		return known
	}
	dir, err := os.MkdirTemp("", "oak-cc-probe-")
	if err != nil {
		return false
	}
	defer os.RemoveAll(dir)
	source := filepath.Join(dir, "probe.c")
	if err := os.WriteFile(source, []byte("int oak_probe;\n"), 0o600); err != nil {
		return false
	}
	argv := append(append([]string{}, args...), flag, "-c", "-o", filepath.Join(dir, "probe.o"), source)
	probe := exec.CommandContext(ctx, cc, argv...)
	probe.Dir = dir // any stray output a driver writes lands in the probe directory
	err = probe.Run()
	if ctx.Err() != nil {
		return false
	}
	accepted[key] = err == nil
	return err == nil
}
