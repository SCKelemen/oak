package ice

import (
	"errors"
	"fmt"
	"runtime"
	"strings"
	"sync"
	"testing"
)

// phaseScope restores the phase a test changes.
func phaseScope(t *testing.T) {
	t.Helper()
	outer := Current()
	t.Cleanup(func() { Resume(outer) })
}

// Every phase has a name of its own, and Driver is the zero phase a
// process starts in.
func TestPhaseNames(t *testing.T) {
	seen := map[string]Phase{}
	for _, p := range Phases() {
		name := p.String()
		if name == "" || strings.HasPrefix(name, "phase ") {
			t.Errorf("phase %d has no name", uint32(p))
		}
		if other, taken := seen[name]; taken {
			t.Errorf("phases %d and %d are both named %q", uint32(other), uint32(p), name)
		}
		seen[name] = p
	}
	if len(Phases()) == 0 || Phases()[0] != Driver || Phase(0) != Driver {
		t.Errorf("Driver must be the first and the zero phase, got %v", Phases())
	}
	if got := Phase(phaseCount + 3).String(); got != fmt.Sprintf("phase %d", uint32(phaseCount+3)) {
		t.Errorf("an unknown phase prints as %q", got)
	}
}

// Enter replaces the running phase and returns it; Resume puts it back; a
// panic between the two leaves the inner phase for the report.
func TestEnterAndResume(t *testing.T) {
	phaseScope(t)
	Resume(Driver)
	if outer := Enter(ModuleLoad); outer != Driver || Current() != ModuleLoad {
		t.Fatalf("Enter(ModuleLoad) returned %v with %v running", outer, Current())
	}
	outer := Enter(Parse)
	if outer != ModuleLoad || Current() != Parse {
		t.Fatalf("Enter(Parse) returned %v with %v running", outer, Current())
	}
	Resume(outer)
	if Current() != ModuleLoad {
		t.Fatalf("Resume left %v running, want %v", Current(), ModuleLoad)
	}

	var report *Report
	func() {
		defer func() { report = Recovered(recover()) }()
		outer := Enter(TypeCheck)
		explode("checker invariant")
		Resume(outer) // skipped by the panic
	}()
	if report.Phase != TypeCheck || report.Value != "checker invariant" {
		t.Fatalf("report = %v %v, want the type checking phase and the panic value", report.Phase, report.Value)
	}
}

// The hook runs inside Enter, after the phase is recorded, and not once it
// is removed. Resume and Current never call it.
func TestOnEnter(t *testing.T) {
	phaseScope(t)
	var entered []Phase
	remove := OnEnter(func(p Phase) {
		if Current() != p {
			t.Errorf("hook for %v ran with %v recorded", p, Current())
		}
		entered = append(entered, p)
	})
	outer := Enter(Lower)
	Enter(Codegen)
	Resume(outer)
	_ = Current()
	remove()
	Enter(Link)
	if len(entered) != 2 || entered[0] != Lower || entered[1] != Codegen {
		t.Fatalf("hook saw %v, want lowering then code generation", entered)
	}
	remove() // removing twice is harmless
	other := OnEnter(func(Phase) {})
	remove() // and does not remove a hook installed since
	if onEnter.Load() == nil {
		t.Fatal("removing an old hook removed the current one")
	}
	other()
	if onEnter.Load() != nil {
		t.Fatal("the hook is still installed")
	}
}

// explode panics from a function whose name the tests look for in a stack.
//
//go:noinline
func explode(value any) {
	panic(value)
}

// A panic on a worker continues on the goroutine that waits, with the
// worker's value and the worker's stack.
func TestRelayHandsThePanicToTheWaiter(t *testing.T) {
	var relay Relay
	var wait sync.WaitGroup
	finished := 0
	var mu sync.Mutex
	for worker := 0; worker < 4; worker++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			defer relay.Catch(nil)
			if worker == 2 {
				explode(errors.New("worker invariant"))
			}
			mu.Lock()
			finished++
			mu.Unlock()
		}()
	}
	wait.Wait()
	if finished != 3 {
		t.Fatalf("%d workers finished, want the 3 that did not panic", finished)
	}
	var recovered any
	func() {
		defer func() { recovered = recover() }()
		relay.Rethrow()
	}()
	handed, ok := recovered.(*Panic)
	if !ok {
		t.Fatalf("Rethrow panicked with %T (%v), want *Panic", recovered, recovered)
	}
	if err, isErr := handed.Value.(error); !isErr || err.Error() != "worker invariant" {
		t.Errorf("value = %v, want the worker's error", handed.Value)
	}
	if !strings.Contains(string(handed.Stack), "ice.explode") {
		t.Errorf("the stack is not the worker's:\n%s", handed.Stack)
	}
	if !strings.Contains(handed.Error(), "worker invariant") || !strings.Contains(handed.Error(), "ice.explode") {
		t.Errorf("Error() must carry the value and the worker's stack, got:\n%s", handed.Error())
	}
	if errors.Unwrap(handed) == nil || errors.Unwrap(handed).Error() != "worker invariant" {
		t.Errorf("Unwrap = %v, want the worker's error", errors.Unwrap(handed))
	}

	// A boundary reads the worker's value and stack back out.
	report := func() (report *Report) {
		defer func() { report = Recovered(recover()) }()
		panic(handed)
	}()
	if err, isErr := report.Value.(error); !isErr || err.Error() != "worker invariant" || !strings.Contains(string(report.Stack), "ice.explode") {
		t.Errorf("report = %v with stack:\n%s", report.Value, report.Stack)
	}
}

// Without a panic the relay does nothing, and the callback is not called.
func TestRelayWithoutPanic(t *testing.T) {
	var relay Relay
	called := false
	func() {
		defer relay.Catch(func() { called = true })
	}()
	relay.Rethrow()
	if called {
		t.Fatal("the callback ran without a panic")
	}
}

// The callback runs after the panic is kept, so a waiter that is unblocked
// by it finds the panic; only the first panic is kept.
func TestRelayCallbackAndFirstPanic(t *testing.T) {
	var relay Relay
	answers := make(chan string, 2)
	for _, name := range []string{"first", "second"} {
		func() {
			defer relay.Catch(func() {
				relay.mu.Lock()
				kept := relay.first != nil
				relay.mu.Unlock()
				if !kept {
					t.Errorf("%s: the callback ran before the panic was kept", name)
				}
				answers <- name
			})
			explode(name)
		}()
	}
	if got := []string{<-answers, <-answers}; got[0] != "first" || got[1] != "second" {
		t.Fatalf("callbacks = %v", got)
	}
	defer func() {
		handed, ok := recover().(*Panic)
		if !ok || handed.Value != "first" {
			t.Fatalf("Rethrow panicked with %v, want the first panic", handed)
		}
	}()
	relay.Rethrow()
}

// Once the waiter has gone a panic is not dropped: Catch panics again with
// the same value, as a goroutine without a relay would have.
func TestRelayAfterRethrowPanicsAgain(t *testing.T) {
	var relay Relay
	relay.Rethrow() // nothing handed over: the waiter leaves
	called := false
	var recovered any
	func() {
		defer func() { recovered = recover() }()
		func() {
			defer relay.Catch(func() { called = true })
			explode("late")
		}()
	}()
	if recovered != "late" {
		t.Fatalf("recovered %v, want the late panic itself", recovered)
	}
	if called {
		t.Fatal("the callback ran although nobody waits")
	}
}

// Recovered takes the stack while the panicking frames are still there.
func TestRecoveredStack(t *testing.T) {
	phaseScope(t)
	Resume(BorrowCheck)
	report := func() (report *Report) {
		defer func() { report = Recovered(recover()) }()
		explode(fmt.Errorf("index %d out of range", 7))
		return nil
	}()
	if report.Phase != BorrowCheck {
		t.Errorf("phase = %v, want borrow checking", report.Phase)
	}
	if !strings.Contains(string(report.Stack), "ice.explode") || !strings.Contains(string(report.Stack), "goroutine ") {
		t.Errorf("the stack does not show where the panic began:\n%s", report.Stack)
	}
}

// The stack starts at the panic, as the Go runtime prints one: the frames
// of the recovery itself are not the compiler's.
func TestRecoveredStackStartsAtThePanic(t *testing.T) {
	report := func() (report *Report) {
		defer func() { report = Recovered(recover()) }()
		explode("boom")
		return nil
	}()
	lines := strings.Split(string(report.Stack), "\n")
	if len(lines) < 4 || !strings.HasPrefix(lines[0], "goroutine ") || !strings.HasPrefix(lines[1], "panic(") {
		t.Fatalf("the stack must be the goroutine header, then the panic:\n%s", report.Stack)
	}
	for _, own := range []string{"runtime/debug.Stack", "ice.handedOver", "ice.Recovered"} {
		if strings.Contains(string(report.Stack), own) {
			t.Errorf("the stack shows the recovery's own frame %s:\n%s", own, report.Stack)
		}
	}
	if !strings.Contains(string(report.Stack), "ice.explode") {
		t.Errorf("the stack lost the frame that panicked:\n%s", report.Stack)
	}
	// A stack without a panic frame, or without frames, is kept whole.
	for _, whole := range []string{"", "goroutine 1 [running]:", "goroutine 1 [running]:\nmain.main()\n\t/x.go:1\n"} {
		if got := string(fromPanic([]byte(whole))); got != whole {
			t.Errorf("fromPanic(%q) = %q", whole, got)
		}
	}
}

// The summary is one line that names the phase, the value, the version
// and the host platform, asks for a report, and names the variable that
// prints the stack.
func TestSummary(t *testing.T) {
	report := &Report{Phase: Inline, Value: errors.New("interface conversion:\n\tast.Statement is *ast.AssignmentStatement,\r\n   not *ast.ExpressionStatement")}
	got := report.Summary("v1.2.3")
	want := "internal compiler error in inlining: interface conversion: ast.Statement is *ast.AssignmentStatement, not *ast.ExpressionStatement (oak v1.2.3, " + runtime.GOOS + "/" + runtime.GOARCH + "); this is a bug in the compiler, not in your program: please report it at https://github.com/SCKelemen/oak/issues with the command and the source that produced it (OAK_BACKTRACE=1 prints the Go stack)"
	if got != want {
		t.Errorf("summary:\n got %s\nwant %s", got, want)
	}
	if strings.ContainsAny(got, "\n\r\t") {
		t.Errorf("the summary is not one line: %q", got)
	}

	long := (&Report{Phase: Codegen, Value: strings.Repeat("é", 2*summaryValueLimit)}).Summary("dev")
	if !strings.Contains(long, strings.Repeat("é", summaryValueLimit)+"… (oak dev, ") {
		t.Errorf("a long value must be cut at %d characters: %s", summaryValueLimit, long)
	}
	if empty := (&Report{Phase: Parse, Value: ""}).Summary("dev"); !strings.Contains(empty, "internal compiler error in parsing: panic with an empty value (oak dev, ") {
		t.Errorf("an empty value: %s", empty)
	}
}

// The Go stack is written only when OAK_BACKTRACE asks for it.
func TestWriteBacktrace(t *testing.T) {
	report := &Report{Phase: Lower, Value: "x", Stack: []byte("goroutine 1 [running]:\nmain.main()\n\n")}
	for value, want := range map[string]string{
		"":     "",
		"0":    "",
		"1":    "\ngoroutine 1 [running]:\nmain.main()\n",
		"full": "\ngoroutine 1 [running]:\nmain.main()\n",
	} {
		t.Setenv(BacktraceEnv, value)
		var out strings.Builder
		report.WriteBacktrace(&out)
		if out.String() != want {
			t.Errorf("%s=%q wrote %q, want %q", BacktraceEnv, value, out.String(), want)
		}
		if Backtrace() != (want != "") {
			t.Errorf("%s=%q: Backtrace() = %v", BacktraceEnv, value, Backtrace())
		}
	}
}

// A test binary has no module version, so the version is the one `oak
// version` shows for such a build.
func TestVersion(t *testing.T) {
	if got := Version(); got == "" || got == "(devel)" {
		t.Errorf("Version() = %q", got)
	}
}
