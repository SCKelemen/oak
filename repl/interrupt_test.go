package repl

import (
	"bytes"
	"errors"
	"io"
	"os"
	"strings"
	"syscall"
	"testing"
	"time"
)

// spin is a function whose loop has no end, and forever one whose tail
// recursion has none.
const (
	spin    = "spin: (): i32 { i: u32 = 0\n  while i < 10 { i = 0 }\n  0 }"
	forever = "forever: (n: u32): u32 = forever(n + 1)"
)

// evaluation runs submit on a goroutine of its own and returns what it
// gave, or fails the test when it has not returned in time.
func evaluation(t *testing.T, submit func() (Outcome, error)) (Outcome, error) {
	t.Helper()
	type result struct {
		outcome Outcome
		err     error
	}
	done := make(chan result, 1)
	go func() {
		outcome, err := submit()
		done <- result{outcome, err}
	}()
	select {
	case r := <-done:
		return r.outcome, r.err
	case <-time.After(time.Minute):
		t.Fatal("the evaluation did not stop")
		return Outcome{}, nil
	}
}

// An evaluation that does not end can be stopped, and the session goes on
// (docs/spec/115-tooling.md section 1, "The session"). The review's loop
// ignored the first interrupt, and the second killed the session (cli-dx
// finding 7).
func TestInterruptStopsAnEvaluation(t *testing.T) {
	session := NewSession(t.TempDir())
	for _, declaration := range []string{spin, forever} {
		if _, err := session.Submit(declaration); err != nil {
			t.Fatal(err)
		}
	}
	// A loop, a tail recursion, which takes no stack and so ends no other
	// way, and an enumeration.
	for _, expression := range []string{"spin()", "forever(0)", "forall (a: u16) { forall (b: u16) { forall (c: u16) { a + b + c == c + b + a } } }"} {
		go func() {
			time.Sleep(50 * time.Millisecond)
			session.Interrupt()
		}()
		if _, err := evaluation(t, func() (Outcome, error) { return session.Submit(expression) }); !errors.Is(err, ErrInterrupted) {
			t.Fatalf("%s: %v, want %v", expression, err, ErrInterrupted)
		}
		// The interrupt was for that input: the next is evaluated.
		if outcome, err := session.Submit("40 + 2"); err != nil || outcome.Text != "42" {
			t.Fatalf("after the interrupt: %+v %v, want 42", outcome, err)
		}
	}
}

// A tail recursion of any length runs in a session: a call in tail
// position takes no frame of the interpreter's stack and is not among the
// calls in progress that a session bounds (docs/spec/115-tooling.md section
// 1, "The session"; docs/spec/85-discipline.md section 2). Made as calls,
// a hundred thousand of them ended the session with Go's `fatal error:
// stack overflow`.
//
// A recursion outside tail position is what the bound is for, and a session
// cannot hold one: the discipline gate refuses it when it is declared. The
// bound itself is tested where a program runs without that gate
// (evaluator/control_test.go).
func TestTailRecursionOfAnyLengthRuns(t *testing.T) {
	session := NewSession(t.TempDir())
	for _, declaration := range []string{
		"count: (n: u32, acc: u32): u32 = n == 0 ? acc | count(n - 1, acc + 1)",
		"is_even: (n: u32): Bool = n == 0 ? true | is_odd(n - 1)\n\nis_odd: (m: u32): Bool = m == 0 ? false | is_even(m - 1)",
	} {
		if _, err := session.Submit(declaration); err != nil {
			t.Fatal(err)
		}
	}
	for _, tc := range []struct{ expression, want string }{
		{"count(1000000, 0)", "1000000"},
		{"is_even(3000000)", "true"},
		{"is_even(3000001)", "false"},
	} {
		outcome, err := evaluation(t, func() (Outcome, error) { return session.Submit(tc.expression) })
		if err != nil || outcome.Text != tc.want {
			t.Errorf("%s: %+v %v, want %s", tc.expression, outcome, err, tc.want)
		}
	}
	_, err := session.Submit("sum: (n: u32): u32 = n == 0 ? 0 | n + sum(n - 1)")
	if err == nil || !strings.Contains(err.Error(), "OAK-D0101") {
		t.Errorf("a recursion outside tail position: %v, want it refused by the discipline gate", err)
	}
	if outcome, err := session.Submit("count(9000, 0)"); err != nil || outcome.Text != "9000" {
		t.Errorf("after the refusal: %+v %v, want 9000", outcome, err)
	}
}

// scripted is a line source that a test dictates: each step is a line, or
// the interrupt key.
type scripted struct {
	steps []any
	// before runs ahead of each step with its index.
	before func(step int)
	next   int
}

func (s *scripted) readLine(string) (string, error) {
	if s.next == len(s.steps) {
		return "", io.EOF
	}
	if s.before != nil {
		s.before(s.next)
	}
	step := s.steps[s.next]
	s.next++
	if err, isError := step.(error); isError {
		return "", err
	}
	return step.(string), nil
}

// interactiveConsole is a console as an interactive session has it, reading
// what the test dictates.
func interactiveConsole(t *testing.T, source lineSource) (c *console, out, errOut *bytes.Buffer, exits *[]int) {
	t.Helper()
	out, errOut, exits = new(bytes.Buffer), new(bytes.Buffer), new([]int)
	c = &console{session: NewSession(t.TempDir()), out: out, err: errOut, source: source, interactive: true}
	c.exit = func(status int) { *exits = append(*exits, status) }
	return c, out, errOut, exits
}

// The interrupt key at a prompt drops the input typed so far, a
// continuation included, and the session asks again. The review's session
// stayed in the continuation, where every later line was swallowed.
func TestInterruptKeyDropsThePendingInput(t *testing.T) {
	c, out, errOut, exits := interactiveConsole(t, &scripted{steps: []any{
		"x: i32 = (1 + 2",
		errInterrupted,
		"7 * 6",
		errInterrupted,
		"undefined_thing",
	}})
	if status := c.run(); status != 0 {
		t.Errorf("an interactive session ended with %d, want 0", status)
	}
	if !strings.HasPrefix(out.String(), "42\n") {
		t.Errorf("want 42 from the input after the interrupt, got:\n%s", out)
	}
	if text := errOut.String(); strings.Contains(text, "syntax failed") || !strings.Contains(text, "undefined variable: undefined_thing") {
		t.Errorf("want the dropped input unreported and the last one reported:\n%s", text)
	}
	if len(*exits) != 0 {
		t.Errorf("the session ended the process: %v", *exits)
	}
}

// What a signal does to a session: a session that is not interactive ends
// as every command does; an interactive one is stopped in what it
// evaluates by the first interrupt and ended by a second that comes before
// the first has stopped anything; SIGTERM and SIGHUP end it with the
// terminal put back.
func TestSignals(t *testing.T) {
	t.Run("not interactive", func(t *testing.T) {
		for sig, status := range map[os.Signal]int{os.Interrupt: 130, syscall.SIGTERM: 143, syscall.SIGHUP: 129} {
			c, _, _, exits := interactiveConsole(t, &scripted{})
			c.interactive = false
			c.setBusy(true)
			c.signaled(sig)
			if len(*exits) != 1 || (*exits)[0] != status {
				t.Errorf("%v: exits %v, want %d", sig, *exits, status)
			}
		}
	})
	t.Run("interrupt during an evaluation", func(t *testing.T) {
		c, _, _, exits := interactiveConsole(t, &scripted{})
		c.setBusy(true)
		c.signaled(os.Interrupt)
		if !c.session.control.Interrupted() || len(*exits) != 0 {
			t.Fatalf("the first interrupt: asked to stop %v, exits %v", c.session.control.Interrupted(), *exits)
		}
		c.signaled(os.Interrupt)
		if len(*exits) != 1 || (*exits)[0] != 130 {
			t.Errorf("the second interrupt: exits %v, want 130", *exits)
		}
	})
	t.Run("interrupt at a prompt", func(t *testing.T) {
		c, _, _, exits := interactiveConsole(t, &scripted{})
		c.signaled(os.Interrupt)
		c.signaled(os.Interrupt)
		if c.session.control.Interrupted() || len(*exits) != 0 {
			t.Errorf("asked to stop %v, exits %v; want neither", c.session.control.Interrupted(), *exits)
		}
	})
	t.Run("an interrupt is for the input that was running", func(t *testing.T) {
		c, _, _, exits := interactiveConsole(t, &scripted{})
		c.setBusy(true)
		c.signaled(os.Interrupt)
		c.setBusy(false)
		c.setBusy(true)
		if c.session.control.Interrupted() {
			t.Error("the next input starts interrupted")
		}
		c.signaled(os.Interrupt)
		if len(*exits) != 0 {
			t.Errorf("the first interrupt of the next input ended the session: %v", *exits)
		}
	})
	t.Run("termination puts the terminal back", func(t *testing.T) {
		for sig, status := range map[os.Signal]int{syscall.SIGTERM: 143, syscall.SIGHUP: 129} {
			c, _, _, exits := interactiveConsole(t, &scripted{})
			restored := 0
			c.terminalRaw(func() { restored++ })
			c.signaled(sig)
			if restored != 1 || len(*exits) != 1 || (*exits)[0] != status {
				t.Errorf("%v: restored %d times, exits %v; want once and %d", sig, restored, *exits, status)
			}
		}
	})
}

// The whole of it, through the session's loop: the interrupt comes while
// `spin()` runs, the session says so, and the next input is evaluated.
func TestInterruptedEvaluationLeavesTheSessionRunning(t *testing.T) {
	var c *console
	source := &scripted{steps: []any{spin, "spin()", "40 + 2"}}
	source.before = func(step int) {
		if step == 1 {
			// The signal arrives once the evaluation is under way.
			go func() {
				for {
					c.mu.Lock()
					busy := c.busy
					c.mu.Unlock()
					if busy {
						break
					}
					time.Sleep(time.Millisecond)
				}
				time.Sleep(20 * time.Millisecond)
				c.signaled(os.Interrupt)
			}()
		}
	}
	c, out, errOut, exits := interactiveConsole(t, source)
	done := make(chan int, 1)
	go func() { done <- c.run() }()
	select {
	case status := <-done:
		if status != 0 {
			t.Errorf("exit status %d, want 0", status)
		}
	case <-time.After(time.Minute):
		t.Fatal("the session did not get past the loop")
	}
	if !strings.Contains(errOut.String(), "interrupted\n") {
		t.Errorf("the session did not say it was interrupted:\n%s", errOut)
	}
	if !strings.Contains(out.String(), "42\n") {
		t.Errorf("the input after the interrupt was not evaluated:\n%s", out)
	}
	if len(*exits) != 0 {
		t.Errorf("the session ended the process: %v", *exits)
	}
}
