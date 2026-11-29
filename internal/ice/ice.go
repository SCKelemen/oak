// Package ice is the compiler's internal-error path
// (docs/spec/15-diagnostics.md §13.1): what a command needs to turn a panic
// anywhere in the compiler into one coded line and a documented exit status
// instead of a Go stack trace.
//
// The boundary is in the commands, not in the compiler's packages. Nothing
// here recovers a panic on behalf of a library function, so the tests of
// the parser, the checker and the rest still see their own panics. The
// package has three parts:
//
//   - The phase. Enter records the stage of the pipeline the compiler has
//     reached, and a report names the one most recently entered. Recording
//     is all Enter does: it defers nothing and recovers nothing.
//   - Goroutines. A panic cannot be recovered from another goroutine, so a
//     goroutine the compiler starts defers Relay.Catch and the goroutine
//     that waits for it calls Relay.Rethrow. The panic continues there, as
//     a *Panic that keeps the original value and stack, until a boundary
//     recovers it.
//   - The report. Recovered turns the value a boundary recovered into a
//     Report: the phase, the panic value, and the Go stack, which a command
//     prints only when OAK_BACKTRACE asks for it.
//
// The package imports the standard library alone, so every package of the
// compiler can mark a phase or hand over a goroutine's panic.
package ice

import (
	"bytes"
	"fmt"
	"io"
	"os"
	"runtime"
	"runtime/debug"
	"strings"
	"sync"
	"sync/atomic"
)

// Phase is a stage of a command's work, as an internal-error report names
// it: "internal compiler error in type checking".
type Phase uint32

// The phases, in the order a build reaches them. Driver is where every
// boundary starts: the command's own code, before the compiler runs and
// between its stages.
const (
	Driver      Phase = iota // the command itself: arguments, files, the glue between stages
	ModuleLoad               // the module loader: manifests, package graph, elaboration of imports
	Parse                    // source validation, scanner, layout and parser, for one file
	Elaborate                // the rewrites between parsing and checking: the standard library, protocols, literals, derived declarations, asm units
	Inline                   // source-level inlining of private helpers
	TypeCheck                // the type checker, generic specialization included
	Optimize                 // the optimizer that runs on the specialized program
	NativeLower              // the native backend: lowering bodies and verifying them
	BorrowCheck              // the borrow checker and resource protocols
	Analyze                  // discipline, effect and kernel analysis
	Lower                    // lowering to the core tree
	Codegen                  // emitting C, objects, headers, Lean, Metal or Wasm
	Link                     // resolving native link inputs, and the Oak linker
	CCompile                 // driving the C compiler: cache, staging, the compiler run
	RunTests                 // the test runner: generating, running and shrinking a built package's cases
	Prove                    // the prover: preparing and deciding theorems
	phaseCount
)

var phaseNames = [phaseCount]string{
	Driver:      "the command driver",
	ModuleLoad:  "module loading",
	Parse:       "parsing",
	Elaborate:   "elaboration",
	Inline:      "inlining",
	TypeCheck:   "type checking",
	Optimize:    "optimization",
	NativeLower: "native lowering",
	BorrowCheck: "borrow checking",
	Analyze:     "discipline and effect analysis",
	Lower:       "lowering",
	Codegen:     "code generation",
	Link:        "linking",
	CCompile:    "C compilation",
	RunTests:    "running tests",
	Prove:       "theorem proving",
}

// String is the phase as a report spells it after "internal compiler error
// in".
func (p Phase) String() string {
	if p < phaseCount {
		return phaseNames[p]
	}
	return fmt.Sprintf("phase %d", uint32(p))
}

// Phases returns every phase, Driver first.
func Phases() []Phase {
	phases := make([]Phase, phaseCount)
	for i := range phases {
		phases[i] = Phase(i)
	}
	return phases
}

// running is the phase now running. It is one value for the process, like
// the current pass of other compilers: a command runs one pipeline at a
// time, and the value is read only when a boundary reports a panic.
// Compilations that ran concurrently in one process would share it, and a
// report could then name the phase of another one.
var running atomic.Uint32

// onEnter is the test hook OnEnter installs.
var onEnter atomic.Pointer[func(Phase)]

// Enter records p as the phase now running and returns the phase it
// replaces. A phase lasts until the next Enter or Resume:
//
//	ice.Enter(ice.TypeCheck) // straight-line code: the next stage enters its own phase
//
//	outer := ice.Enter(ice.Parse) // a phase inside another
//	root := p.ParseProgram()
//	ice.Resume(outer)
//
// Resume is never deferred: a panic skips it, which is how the report of
// that panic names the phase that failed.
func Enter(p Phase) (outer Phase) {
	outer = Phase(running.Swap(uint32(p)))
	if hook := onEnter.Load(); hook != nil {
		(*hook)(p)
	}
	return outer
}

// Current returns the phase now running: the one most recently entered or
// resumed.
func Current() Phase {
	return Phase(running.Load())
}

// Resume returns to outer, the phase an Enter replaced or Current returned
// before a stage ran.
func Resume(outer Phase) {
	running.Store(uint32(outer))
}

// OnEnter installs fn to run inside every Enter, after the phase is
// recorded, and returns the function that removes it. It is the hook the
// tests of the internal-error path use to panic inside a chosen phase; no
// command installs one.
func OnEnter(fn func(Phase)) (remove func()) {
	onEnter.Store(&fn)
	return func() { onEnter.CompareAndSwap(&fn, nil) }
}

// Panic is a panic that left the goroutine it happened on: the value and
// that goroutine's stack. A Relay panics with it on the goroutine that
// waited, and Recovered reads the original value and stack back out of it.
type Panic struct {
	Value any
	Stack []byte
}

// Error describes the panic with the stack of the goroutine it happened
// on, so a test of a compiler package, which has no boundary, still shows
// where a worker failed.
func (p *Panic) Error() string {
	return fmt.Sprintf("panic on a goroutine the compiler started: %v\n\n%s", p.Value, p.Stack)
}

// Unwrap returns the panic value when it is an error.
func (p *Panic) Unwrap() error {
	err, _ := p.Value.(error)
	return err
}

// Relay hands a panic on a goroutine the compiler started to the goroutine
// that waits for it. The zero value is ready to use.
//
//	var crash ice.Relay
//	go func() {
//		defer wait.Done()
//		defer crash.Catch(nil)
//		work()
//	}()
//	wait.Wait()
//	crash.Rethrow()
//
// A waiter that may return before every goroutine has finished defers
// Rethrow instead, and passes Catch the function that gives it the answer
// it is blocked on.
type Relay struct {
	mu     sync.Mutex
	first  *Panic
	closed bool
}

// Catch is deferred, directly, by each goroutine: `defer relay.Catch(nil)`.
// When the goroutine panics, Catch keeps the first panic for Rethrow and
// then calls then, if it is not nil, so the goroutine can still unblock its
// waiter (send the result the waiter counts, say).
//
// After Rethrow has run nobody is waiting, and a panic has nowhere to go:
// Catch panics again with the same value, which ends the process as a
// goroutine's panic always has. A panic is never dropped.
func (r *Relay) Catch(then func()) {
	value := recover()
	if value == nil {
		return
	}
	handed := handedOver(value)
	r.mu.Lock()
	closed := r.closed
	if !closed && r.first == nil {
		r.first = handed
	}
	r.mu.Unlock()
	if closed {
		panic(value)
	}
	if then != nil {
		then()
	}
}

// Rethrow is called, or deferred, by the goroutine that waits: it panics
// with the first panic a goroutine handed over, if there is one, and stops
// the relay from accepting more (see Catch).
func (r *Relay) Rethrow() {
	r.mu.Lock()
	first := r.first
	r.closed = true
	r.mu.Unlock()
	if first != nil {
		panic(first)
	}
}

// handedOver wraps a recovered value with the stack of the goroutine that
// recovered it. It is called from a deferred function while the panicking
// frames are still on the stack, so the stack shows where the panic began.
func handedOver(value any) *Panic {
	if relayed, ok := value.(*Panic); ok {
		return relayed // a worker of a worker: keep the innermost stack
	}
	return &Panic{Value: value, Stack: fromPanic(debug.Stack())}
}

// fromPanic drops the frames above the panic from a stack taken in a
// deferred function: they are the recovery's own (debug.Stack, this
// package, the deferred function), not the compiler's. What is left reads
// as the Go runtime prints an unrecovered panic: the goroutine's header,
// then the call to panic and the frames under it.
func fromPanic(stack []byte) []byte {
	header, frames, found := bytes.Cut(stack, []byte("\n"))
	if !found {
		return stack
	}
	at := bytes.Index(frames, []byte("\npanic("))
	if at < 0 {
		return stack
	}
	trimmed := make([]byte, 0, len(header)+len(frames)-at)
	trimmed = append(trimmed, header...)
	return append(trimmed, frames[at:]...)
}

// BacktraceEnv is the environment variable that asks for the Go stack of
// an internal error: any value but the empty string and "0"
// (docs/spec/115-tooling.md section 3).
const BacktraceEnv = "OAK_BACKTRACE"

// ReportURL is where a report asks for the bug to be filed.
const ReportURL = "https://github.com/SCKelemen/oak/issues"

// Backtrace reports whether BacktraceEnv asks for the Go stack.
func Backtrace() bool {
	value := os.Getenv(BacktraceEnv)
	return value != "" && value != "0"
}

// Version is the compiler's version as `oak version` reports it: the main
// module's version in the binary's build information, or "dev" when it has
// none (a test binary, a build outside a checkout).
func Version() string {
	if info, ok := debug.ReadBuildInfo(); ok && info.Main.Version != "" && info.Main.Version != "(devel)" {
		return info.Main.Version
	}
	return "dev"
}

// Report is one internal compiler error: the phase that was running, what
// the compiler panicked with, and the Go stack of the goroutine that
// panicked.
type Report struct {
	Phase Phase
	Value any
	Stack []byte
}

// Recovered describes the panic a boundary has just recovered; value is
// what recover returned and is not nil. It must be called from the
// boundary's deferred function, while the panicking frames are still on
// the stack, and before the boundary resumes its own phase.
func Recovered(value any) *Report {
	handed := handedOver(value)
	return &Report{Phase: Current(), Value: handed.Value, Stack: handed.Stack}
}

// summaryValueLimit bounds the panic value in a report's one line.
const summaryValueLimit = 400

// Summary is the report as one line of text without a diagnostic code
// (docs/spec/15-diagnostics.md §13.1): the phase, what failed, the compiler
// version and host platform, and the request to report it. A command
// prints it as the title of an OAK-I0001 diagnostic.
func (r *Report) Summary(version string) string {
	return fmt.Sprintf("internal compiler error in %s: %s (oak %s, %s/%s); this is a bug in the compiler, not in your program: please report it at %s with the command and the source that produced it (%s=1 prints the Go stack)",
		r.Phase, oneLine(fmt.Sprint(r.Value)), version, runtime.GOOS, runtime.GOARCH, ReportURL, BacktraceEnv)
}

// WriteBacktrace writes the Go stack after the report's line when
// BacktraceEnv asks for it, and nothing otherwise.
func (r *Report) WriteBacktrace(w io.Writer) {
	if !Backtrace() {
		return
	}
	fmt.Fprintf(w, "\n%s\n", strings.TrimRight(string(r.Stack), "\n"))
}

// oneLine keeps a panic value on the report's line: runs of white space,
// line breaks included, become one space, and a long value is cut.
func oneLine(text string) string {
	text = strings.Join(strings.Fields(text), " ")
	if runes := []rune(text); len(runes) > summaryValueLimit {
		text = string(runes[:summaryValueLimit]) + "…"
	}
	if text == "" {
		return "panic with an empty value"
	}
	return text
}
