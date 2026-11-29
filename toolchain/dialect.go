package toolchain

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"sync"
	"time"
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
	// not assumed; where it is not accepted the standard alone holds the
	// rule.
	"-fno-finite-loops",
}

// SemanticFlags returns the flags that decide what Oak's emitted C means,
// for the compiler cc invoked with args (the driver's own arguments: the
// target selection, OAK_CFLAGS). Callers put them after args, so a user's
// arguments cannot select another dialect, and add their own build flags
// after them. The result is always a complete list: a compiler that cannot
// be asked, or does not answer as a compiler does, gets the flags every
// driver passes and no optional one (accepts). ctx bounds the question;
// asked, when not nil, is given that command before it runs, so a caller
// can run it where it runs its compiler and record it as the compiler
// launch it is (`oak test` does both, for its build directory and
// --trace-processes).
func SemanticFlags(ctx context.Context, cc string, args []string, asked func(*exec.Cmd)) []string {
	flags := append([]string{}, dialectFlags...)
	for _, flag := range optionalFlags {
		if accepts(ctx, cc, args, flag, asked) {
			flags = append(flags, flag)
		}
	}
	return flags
}

// SemanticFlags is the dialect for this driver: SemanticFlags for its path
// and arguments, with no deadline, as the compile that follows has none.
func (d Driver) SemanticFlags() []string {
	return SemanticFlags(context.Background(), d.Path, d.Args, nil)
}

var (
	acceptedMu sync.Mutex
	accepted   = map[string]bool{}
)

// questionUnit is the translation unit a compiler is asked to preprocess,
// and questionMark the name it must write back. The mark occurs in the
// unit's text only, never in a path or an argument, so a program that
// echoes its arguments does not answer.
const (
	questionMark = "oak_dialect_question"
	questionUnit = "int " + questionMark + ";\n"
)

// questionTimeout bounds one question: the time `oak test` gives a whole
// compile by default (--build-timeout). A compiler preprocesses the unit in
// milliseconds, seconds on a machine under heavy load; a stand-in that
// waits for something else is not waited for beyond it.
var questionTimeout = time.Minute

// accepts reports whether the compiler cc takes flag, and never guesses:
// the compiler is asked to preprocess a one-line unit with the flag
// (`cc args flag -E unit.c`), and the flag is accepted only when it exits 0
// and writes the unit back. A compiler that rejects the flag, fails, is cut
// short by ctx or the bound, or exits 0 without the unit (a stub such as
// true(1), a script that only writes its -o file) is not asked to take it:
// the build goes on with the flags every driver passes.
//
// The question writes no file and names no output, so it cannot disturb
// what a build is about to write, and a stand-in compiler that acts on its
// -o argument has nothing to act on. Preprocessing is also the one form
// every driver answers: `zig cc -fsyntax-only` fails on any input.
//
// A compiler is asked at most once in a process, whatever the outcome and
// whichever driver asks first: the answer is kept under the executable's
// path, and the question carries that driver's arguments (`zig cc` is not
// a compiler without its first one).
func accepts(ctx context.Context, cc string, args []string, flag string, asked func(*exec.Cmd)) bool {
	if cc == "" {
		return false
	}
	key := cc + "\x00" + flag
	acceptedMu.Lock()
	defer acceptedMu.Unlock()
	if known, ok := accepted[key]; ok {
		return known
	}
	answer := ask(ctx, cc, args, flag, asked)
	accepted[key] = answer
	return answer
}

// ask puts the question to the compiler once and reads the answer.
func ask(ctx context.Context, cc string, args []string, flag string, asked func(*exec.Cmd)) bool {
	dir, err := os.MkdirTemp("", "oak-cc-probe-")
	if err != nil {
		return false
	}
	defer os.RemoveAll(dir)
	unit := filepath.Join(dir, "unit.c")
	if err := os.WriteFile(unit, []byte(questionUnit), 0o600); err != nil {
		return false
	}
	ctx, cancel := context.WithTimeout(ctx, questionTimeout)
	defer cancel()
	// Unless the caller places it, the question runs where the build
	// runs, so a compiler named by a relative path (OAK_CC=./cc) is the
	// one that is asked.
	question := exec.CommandContext(ctx, cc, append(append([]string{}, args...), flag, "-E", unit)...)
	var answer unitEcho
	question.Stdout = &answer
	// A descendant that keeps the pipe open must not keep the build waiting.
	question.WaitDelay = time.Second
	if asked != nil {
		asked(question)
	}
	return question.Run() == nil && answer.found
}

// unitEcho is the question's standard output: it notes whether the unit's
// mark came back and keeps nothing else, however much a compiler writes.
type unitEcho struct {
	tail  []byte
	found bool
}

func (e *unitEcho) Write(p []byte) (int, error) {
	if !e.found {
		window := append(append([]byte{}, e.tail...), p...)
		e.found = bytes.Contains(window, []byte(questionMark))
		if keep := len(questionMark) - 1; len(window) > keep {
			window = window[len(window)-keep:]
		}
		e.tail = window
	}
	return len(p), nil
}
