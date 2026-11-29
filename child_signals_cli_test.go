//go:build darwin || linux

package main

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
)

// The oak command and the programs it starts, under signals
// (docs/spec/115-tooling.md section 1, "Signals"; internal/childproc).
//
// The command under test is this test binary run as `oak` (TestMain): a
// process of its own, in a process group of its own, so that a signal sent
// to it reaches nothing else, neither its children nor the test. Two kinds
// of deadline apply. Waiting for something to start is given minutes, since
// the machine may be busy and the wait says nothing about the command.
// Waiting for a child to be gone after the signal is given one second,
// which is the promise under test.

// waitingProgram prints "ready" and then reads standard input to its end,
// which the test never sends: a program that runs until something stops it
// and uses no processor meanwhile.
const waitingProgram = `import("buffer")
import("host")
import("streamnative")

main: (): i32 {
  ready: [6]u8 = [6]u8{ u8(114), u8(101), u8(97), u8(100), u8(121), u8(10) }
  _ = host.host_write_all(host.host_stdout(), view(&ready))
  cursor: [1]buffer.Cursor
  input: [*]buffer.Cursor = span(&cursor)
  store: [8]u8
  done: Bool = false
  while !done {
    buffer.reset(input)
    got: i64 = streamnative.streamnative_fill(input, span(&store), streamnative.streamnative_stdin())
    done = got <= i64(0)
  }
  i32(0)
}
`

// trappingProgram divides by zero: the check the backend emits traps.
const trappingProgram = `main: (): i32 {
  a: i32 = 10
  b: i32 = 0
  a / b
}
`

// hardTheorems keeps the solver busy for far longer than a test runs:
// each theorem nests three quantifiers over a byte under a 32-bit
// parameter, which no rung decides quickly, and a solver process works
// through all of them.
const hardTheorems = `sum: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { (u32(a) + u32(b) + u32(c)) & u32(255) == (y & u32(255)) } } } }
difference: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { (u32(a) - u32(b) + u32(c)) & u32(255) == (y & u32(255)) } } } }
mixed: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { ((u32(a) ^ u32(b)) + u32(c)) & u32(255) == (y & u32(255)) } } } }
`

const (
	// startLimit bounds every wait for something to start.
	startLimit = 5 * time.Minute
	// endLimit is the promise: how long a child may outlive the signal.
	endLimit = time.Second
)

// An oakProcess is the oak command running as a process of its own.
type oakProcess struct {
	t      *testing.T
	cmd    *exec.Cmd
	stdin  *os.File
	lines  chan string // its standard output, and its children's
	stderr bytes.Buffer
	exited chan struct{} // closed when it has ended
	// printed is every line of standard output so far, for a failure that
	// has to say what the command did instead of what the test waited for;
	// drained is closed when standard output has ended.
	mu      sync.Mutex
	printed []string
	drained chan struct{}
	// tmp is its temporary directory, which nothing else uses; before is
	// what the directory held when the command started.
	tmp    string
	before map[string]bool
	// seen is every process found below the command, for the cleanup and
	// for the check that nothing is left running.
	seen map[int]string
}

// startOak runs `oak args...` with env added to the environment.
func startOak(t *testing.T, tmp string, env []string, args ...string) *oakProcess {
	t.Helper()
	executable, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	p := &oakProcess{t: t, tmp: tmp, before: map[string]bool{}, seen: map[int]string{}, lines: make(chan string, 256), exited: make(chan struct{}), drained: make(chan struct{})}
	for _, name := range p.entries() {
		p.before[name] = true
	}
	p.cmd = exec.Command(executable, args...)
	p.cmd.Env = append(append(os.Environ(), "TMPDIR="+tmp), env...)
	p.cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	p.cmd.Stderr = &p.stderr
	// Pipes of the test's own: Wait then closes nothing a reader still
	// needs, and standard input stays open for as long as the test holds it.
	stdin, stdinWrite, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	stdoutRead, stdout, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	p.cmd.Stdin, p.cmd.Stdout, p.stdin = stdin, stdout, stdinWrite
	if err := p.cmd.Start(); err != nil {
		t.Fatal(err)
	}
	_ = stdin.Close()
	_ = stdout.Close()
	go func() {
		scanner := bufio.NewScanner(stdoutRead)
		for scanner.Scan() {
			p.mu.Lock()
			p.printed = append(p.printed, scanner.Text())
			p.mu.Unlock()
			p.lines <- scanner.Text()
		}
		close(p.lines)
		close(p.drained)
		_ = stdoutRead.Close()
	}()
	go func() {
		_ = p.cmd.Wait()
		close(p.exited)
	}()
	t.Cleanup(func() {
		// Whatever is still running goes, by process id.
		_ = p.cmd.Process.Kill()
		for pid := range p.seen {
			_ = syscall.Kill(pid, syscall.SIGKILL)
		}
		_ = p.stdin.Close()
		<-p.exited
	})
	return p
}

// entries lists the command's temporary directory.
func (p *oakProcess) entries() []string {
	p.t.Helper()
	list, err := os.ReadDir(p.tmp)
	if err != nil {
		p.t.Fatal(err)
	}
	var names []string
	for _, entry := range list {
		names = append(names, entry.Name())
	}
	return names
}

// leftBehind lists what the command added to its temporary directory and
// did not remove.
func (p *oakProcess) leftBehind() []string {
	p.t.Helper()
	var left []string
	for _, name := range p.entries() {
		if !p.before[name] {
			left = append(left, name)
		}
	}
	return left
}

// outcome describes how the command ended, with everything it printed. A
// test that waited for the command to get somewhere, and saw it end
// instead, says with this which way the command went: the rows of `oak
// prove` name the rung that decided each theorem.
func (p *oakProcess) outcome() string {
	<-p.exited
	select {
	case <-p.drained:
	case <-time.After(5 * time.Second):
	}
	p.mu.Lock()
	printed := strings.Join(p.printed, "\n")
	p.mu.Unlock()
	return fmt.Sprintf("it ended with exit status %d\nstandard output:\n%s\nstandard error:\n%s", p.cmd.ProcessState.ExitCode(), printed, p.stderr.String())
}

// descendants finds every process below the command, with its command
// line, and remembers it.
func (p *oakProcess) descendants() map[int]string {
	p.t.Helper()
	out, err := exec.Command("ps", "-A", "-o", "pid=", "-o", "ppid=", "-o", "command=").Output()
	if err != nil {
		p.t.Fatalf("ps: %v", err)
	}
	children := map[int][]int{}
	commands := map[int]string{}
	for _, line := range strings.Split(string(out), "\n") {
		fields := strings.Fields(line)
		if len(fields) < 3 {
			continue
		}
		pid, err1 := strconv.Atoi(fields[0])
		parent, err2 := strconv.Atoi(fields[1])
		if err1 != nil || err2 != nil {
			continue
		}
		children[parent] = append(children[parent], pid)
		commands[pid] = strings.Join(fields[2:], " ")
	}
	found := map[int]string{}
	for queue := []int{p.cmd.Process.Pid}; len(queue) > 0; queue = queue[1:] {
		for _, pid := range children[queue[0]] {
			if _, again := found[pid]; !again {
				found[pid] = commands[pid]
				p.seen[pid] = commands[pid]
				queue = append(queue, pid)
			}
		}
	}
	return found
}

// awaitLine waits for the command, or the program it runs, to print line.
func (p *oakProcess) awaitLine(line string) {
	p.t.Helper()
	timeout := time.After(startLimit)
	for {
		select {
		case text, open := <-p.lines:
			if !open {
				p.t.Fatalf("the command ended before printing %q: %s", line, p.outcome())
			}
			if text == line {
				return
			}
		case <-timeout:
			p.t.Fatalf("the command did not print %q within %s", line, startLimit)
		}
	}
}

// awaitChild waits until a process below the command has a command line
// that match accepts, and returns it.
func (p *oakProcess) awaitChild(what string, match func(command string) bool) int {
	p.t.Helper()
	deadline := time.Now().Add(startLimit)
	for {
		for pid, command := range p.descendants() {
			if match(command) {
				return pid
			}
		}
		select {
		case <-p.exited:
			p.t.Fatalf("the command ended before it started %s: %s", what, p.outcome())
		case <-time.After(100 * time.Millisecond):
		}
		if time.Now().After(deadline) {
			p.t.Fatalf("the command did not start %s within %s", what, startLimit)
		}
	}
}

// signal sends sig to the command alone and returns when.
func (p *oakProcess) signal(sig syscall.Signal) time.Time {
	p.t.Helper()
	sent := time.Now()
	if err := syscall.Kill(p.cmd.Process.Pid, sig); err != nil {
		p.t.Fatal(err)
	}
	return sent
}

// status waits for the command to end and returns its exit status, or -1
// when a signal killed it.
func (p *oakProcess) status() int {
	p.t.Helper()
	select {
	case <-p.exited:
		return p.cmd.ProcessState.ExitCode()
	case <-time.After(30 * time.Second):
		p.t.Fatal("the command is still running 30 s after it was told to end")
		return 0
	}
}

// nothingLeft checks that no process found below the command still runs,
// the watchdog included, and that its temporary directory holds what it
// held before. The watchdog leaves when it reads the end of its pipe, which
// a watchdog that was still starting does only once it has started.
func (p *oakProcess) nothingLeft() {
	p.t.Helper()
	deadline := time.Now().Add(30 * time.Second)
	for {
		var running []string
		for pid, command := range p.seen {
			if processAlive(pid) {
				running = append(running, fmt.Sprintf("%d %s", pid, command))
			}
		}
		if len(running) == 0 {
			break
		}
		if time.Now().After(deadline) {
			p.t.Errorf("still running after the command ended:\n%s", strings.Join(running, "\n"))
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	if left := p.leftBehind(); len(left) != 0 {
		p.t.Errorf("left in the temporary directory: %v", left)
	}
}

// processAlive reports whether a process is running. A zombie is not: it
// has ended, whoever has yet to collect it (Linux shows that state; on
// Darwin a process that ended is collected at once by the command that
// waits for it or by launchd).
func processAlive(pid int) bool {
	if err := syscall.Kill(pid, 0); err != nil && !errors.Is(err, syscall.EPERM) {
		return false
	}
	if runtime.GOOS != "linux" {
		return true
	}
	stat, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		return false
	}
	state := bytes.LastIndexByte(stat, ')') + 2
	return state >= len(stat) || stat[state] != 'Z'
}

// endedWithin fails the test unless every process has ended within the
// limit, counted from since.
func endedWithin(t *testing.T, since time.Time, limit time.Duration, pids ...int) {
	t.Helper()
	for {
		running := 0
		for _, pid := range pids {
			if processAlive(pid) {
				running++
			}
		}
		if running == 0 {
			t.Logf("%d child processes ended %s after the signal", len(pids), time.Since(since).Round(time.Millisecond))
			return
		}
		if time.Since(since) > limit {
			t.Fatalf("%d of %d child processes still run %s after the signal", running, len(pids), limit)
		}
		time.Sleep(5 * time.Millisecond)
	}
}

// interruptions are the signals a user or a supervisor sends, with the
// status a shell reports for a command each one killed.
var interruptions = []struct {
	sig    syscall.Signal
	status int
}{
	{syscall.SIGTERM, 143},
	{syscall.SIGINT, 130},
}

func isProgramOfRun(command string) bool { return strings.Contains(command, "oak-run-") }

func isWatchdog(command string) bool { return strings.Contains(command, "--ends-children-of") }

// One SIGTERM or SIGINT to `oak run` alone ends the program within a
// second, oak exits with the signal's status, and no oak-run-* or
// oak-build-* directory is left (review report cli-dx, finding 6).
func TestRunForwardsSignalsAndCleansUp(t *testing.T) {
	app := writeApp(t, "wait", waitingProgram)
	for _, c := range interruptions {
		t.Run(c.sig.String(), func(t *testing.T) {
			command := startOak(t, t.TempDir(), nil, "run", app)
			command.awaitLine("ready")
			program := command.awaitChild("the program", isProgramOfRun)
			sent := command.signal(c.sig)
			endedWithin(t, sent, endLimit, program)
			if status := command.status(); status != c.status {
				t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
			}
			command.nothingLeft()
			// oak was interrupted: the program's death is not reported
			// as the program's own.
			if text := command.stderr.String(); strings.Contains(text, "terminated by") {
				t.Errorf("standard error reports the program's death:\n%s", text)
			}
		})
	}
}

// slowCompiler writes a C compiler that does not finish, as a driver with
// a subprocess of its own: a shell that waits for a sleep. Nothing ends
// the sleep but a signal to the shell's whole process group, or its two
// minutes.
func slowCompiler(t *testing.T) string {
	t.Helper()
	compiler := filepath.Join(t.TempDir(), "cc")
	if err := os.WriteFile(compiler, []byte("#!/bin/sh\nsleep 120\nexit 1\n"), 0o700); err != nil {
		t.Fatal(err)
	}
	return compiler
}

// startSlowBuild runs `oak build` with the slow compiler and returns the
// command once the compiler and its subprocess run, with their process
// ids.
func startSlowBuild(t *testing.T) (*oakProcess, []int) {
	t.Helper()
	app := writeApp(t, "wait", waitingProgram)
	compiler := slowCompiler(t)
	output := filepath.Join(t.TempDir(), "out")
	build := startOak(t, t.TempDir(), []string{"OAK_CC=" + compiler, "OAKCACHE=off"}, "build", "-o", output, app)
	driver := build.awaitChild("the C compiler", func(command string) bool { return strings.Contains(command, compiler) })
	subprocess := build.awaitChild("the C compiler's subprocess", func(command string) bool { return command == "sleep 120" })
	return build, []int{driver, subprocess}
}

// The same for `oak build` while the C compiler runs: the compiler and
// what it started end, and no oak-build-* directory is left.
func TestBuildEndsTheCompilerOnASignal(t *testing.T) {
	for _, c := range interruptions {
		t.Run(c.sig.String(), func(t *testing.T) {
			command, compiler := startSlowBuild(t)
			sent := command.signal(c.sig)
			endedWithin(t, sent, endLimit, compiler...)
			if status := command.status(); status != c.status {
				t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
			}
			command.nothingLeft()
		})
	}
}

// solverCacheIn makes the compiled solver of this binary available under
// tmp, the temporary directory of a command about to run, so that the
// command neither compiles the solver again nor shares its temporary
// directory with anything else. The solver's directory is linked, not
// copied; where the solver is kept outside the temporary directory the
// link is simply unused.
func solverCacheIn(t *testing.T, tmp string) {
	t.Helper()
	solver, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	dir := filepath.Dir(solver)
	if err := os.Symlink(dir, filepath.Join(tmp, filepath.Base(dir))); err != nil {
		t.Fatal(err)
	}
}

func isSolver(command string) bool {
	return strings.HasPrefix(filepath.Base(strings.Fields(command + " -")[0]), "solver-")
}

// startHardProof runs `oak prove`, with args before the file, on theorems
// the solver cannot finish.
func startHardProof(t *testing.T, args ...string) *oakProcess {
	t.Helper()
	file := filepath.Join(t.TempDir(), "hard.oak")
	if err := os.WriteFile(file, []byte(hardTheorems), 0o644); err != nil {
		t.Fatal(err)
	}
	tmp := t.TempDir()
	solverCacheIn(t, tmp)
	return startOak(t, tmp, nil, append(append([]string{"prove"}, args...), file)...)
}

// One SIGTERM or SIGINT to `oak prove` ends it with the signal's status,
// and no solver process and no scratch file remains (review report
// prover-performance, finding 4).
func TestProveEndsTheSolverOnASignal(t *testing.T) {
	for _, c := range interruptions {
		t.Run(c.sig.String(), func(t *testing.T) {
			command := startHardProof(t)
			command.awaitChild("the solver", isSolver)
			var solvers []int
			for pid, command := range command.descendants() {
				if isSolver(command) {
					solvers = append(solvers, pid)
				}
			}
			sent := command.signal(c.sig)
			endedWithin(t, sent, endLimit, solvers...)
			if status := command.status(); status != c.status {
				t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
			}
			command.nothingLeft()
		})
	}
}

// --timeout ends `oak prove` as a signal does, with a status of its own
// and no row for what it had not decided.
func TestProveTimeout(t *testing.T) {
	command := startHardProof(t, "--timeout", "3s")
	// Watch for the solver until the limit ends the command.
	started := time.Now()
	for running := true; running; {
		command.descendants()
		select {
		case <-command.exited:
			running = false
		case <-time.After(100 * time.Millisecond):
		}
		if time.Since(started) > startLimit {
			t.Fatalf("the command still runs %s after it started with a limit of 3s", startLimit)
		}
	}
	if status := command.status(); status != proveTimeoutStatus {
		t.Errorf("the command did not run into the limit (want exit status %d): %s", proveTimeoutStatus, command.outcome())
	}
	if text := command.stderr.String(); strings.Count(text, "oak prove: no verdict within 3s (--timeout)\n") != 1 {
		t.Errorf("standard error does not say once that the limit expired:\n%s", text)
	}
	for drained := false; !drained; {
		select {
		case line, open := <-command.lines:
			if open {
				t.Errorf("a line was printed for theorems left undecided: %s", line)
			}
			drained = !open
		case <-time.After(10 * time.Second):
			t.Error("standard output is still open 10 s after the command ended")
			drained = true
		}
	}
	command.nothingLeft()

	if code, out := oak(t, "prove", "--timeout=-1s", "nothing.oak"); code != 2 || !strings.Contains(out, "invalid --timeout value") {
		t.Errorf("a negative limit: exit %d, want a usage error\n%s", code, out)
	}
	for _, topic := range []string{"prove", "exit-codes"} {
		if code, out := oak(t, "help", topic); code != 0 || !strings.Contains(out, "--timeout") || !strings.Contains(out, strconv.Itoa(proveTimeoutStatus)) {
			t.Errorf("oak help %s does not document --timeout and its status %d:\n%s", topic, proveTimeoutStatus, out)
		}
	}
}

// A process that is killed outright cannot end what it started: the
// watchdog does, for the program of `oak run` and for the C compiler's
// whole process group.
func TestChildrenEndWhenOakIsKilled(t *testing.T) {
	// The watchdog acts when it reads the end of its pipe, which it can
	// only do once it has started; on a busy machine it may still be
	// starting when the command is killed.
	const watchdogLimit = 30 * time.Second
	t.Run("run", func(t *testing.T) {
		command := startOak(t, t.TempDir(), nil, "run", writeApp(t, "wait", waitingProgram))
		command.awaitLine("ready")
		program := command.awaitChild("the program", isProgramOfRun)
		watchdog := command.awaitChild("the watchdog", isWatchdog)
		sent := command.signal(syscall.SIGKILL)
		endedWithin(t, sent, watchdogLimit, program, watchdog)
		if status := command.status(); status != -1 {
			t.Errorf("exit status %d, want a death by signal", status)
		}
	})
	t.Run("build", func(t *testing.T) {
		command, compiler := startSlowBuild(t)
		watchdog := command.awaitChild("the watchdog", isWatchdog)
		sent := command.signal(syscall.SIGKILL)
		endedWithin(t, sent, watchdogLimit, append(compiler, watchdog)...)
		if status := command.status(); status != -1 {
			t.Errorf("exit status %d, want a death by signal", status)
		}
	})
}

// A program that a signal ended gives `oak run` the status a shell reports,
// 128 plus the signal's number, and one line that names the signal; the
// compiled program run directly says which signal that is on this machine
// (SIGTRAP on arm64, SIGILL on x86-64).
func TestRunReportsTheSignalThatEndedTheProgram(t *testing.T) {
	app := writeApp(t, "trap", trappingProgram)
	binary := filepath.Join(t.TempDir(), "trap")
	if code, log := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, log)
	}
	err := exec.Command(binary).Run()
	var exit *exec.ExitError
	if !errors.As(err, &exit) {
		t.Fatalf("the program run directly: %v, want a death by signal", err)
	}
	state, ok := exit.Sys().(syscall.WaitStatus)
	if !ok || !state.Signaled() {
		t.Fatalf("the program run directly: %v, want a death by signal", err)
	}
	want := 128 + int(state.Signal())
	code, log := oak(t, "run", app)
	if code != want {
		t.Errorf("oak run: exit status %d, want %d (128 + signal %d)\n%s", code, want, int(state.Signal()), log)
	}
	line := fmt.Sprintf("oak run: the program was terminated by SIG%s (%s): exit status %d\n", map[syscall.Signal]string{syscall.SIGTRAP: "TRAP", syscall.SIGILL: "ILL", syscall.SIGABRT: "ABRT"}[state.Signal()], state.Signal(), want)
	if strings.Count(log, "oak run:") != 1 || !strings.Contains(log, line) {
		t.Errorf("oak run: want the one line %q, got:\n%s", line, log)
	}
}

// awaitScratch waits until what the command has added to its temporary
// directory satisfies ready.
func (p *oakProcess) awaitScratch(what string, ready func(added []string) bool) {
	p.t.Helper()
	deadline := time.Now().Add(startLimit)
	for !ready(p.leftBehind()) {
		select {
		case <-p.exited:
			p.t.Fatalf("the command ended before %s: %s", what, p.outcome())
		case <-time.After(10 * time.Millisecond):
		}
		if time.Now().After(deadline) {
			p.t.Fatalf("the command did not get to where %s within %s", what, startLimit)
		}
	}
}

// quickCompiler writes a C compiler that finishes at once: it writes a few
// bytes where -o says, which is all that a staged build asks of the
// compiler before it delivers the output (docs/spec/115-tooling.md §3.1).
func quickCompiler(t *testing.T) string {
	t.Helper()
	compiler := filepath.Join(t.TempDir(), "cc")
	script := "#!/bin/sh\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"-o\" ]; then out=$2; fi\n  shift\ndone\nprintf 'compiled' > \"$out\"\n"
	if err := os.WriteFile(compiler, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	return compiler
}

// A signal can find a build in its own code while the staging directory
// of the C compiler's output exists: after the compile, while the output
// is delivered. Here the output is a FIFO that nobody reads, which holds
// the command at that point for as long as the test likes. No function of
// the command returns from there to remove the directory; it goes all the
// same, and the command exits with the signal's status.
func TestBuildRemovesItsStagingDirectoryOnASignal(t *testing.T) {
	app := writeApp(t, "wait", waitingProgram)
	compiler := quickCompiler(t)
	for _, c := range interruptions {
		t.Run(c.sig.String(), func(t *testing.T) {
			output := filepath.Join(t.TempDir(), "out")
			if err := syscall.Mkfifo(output, 0o600); err != nil {
				t.Fatal(err)
			}
			command := startOak(t, t.TempDir(), []string{"OAK_CC=" + compiler, "OAKCACHE=off"}, "build", "-o", output, app)
			// The compile is over when its own work directory is gone and
			// the staging directory, alone, holds what the compiler wrote.
			command.awaitScratch("the output was staged", func(added []string) bool {
				if len(added) != 1 || !strings.HasPrefix(added[0], "oak-build-") {
					return false
				}
				staged, err := os.Stat(filepath.Join(command.tmp, added[0], "out"))
				return err == nil && staged.Size() > 0
			})
			command.signal(c.sig)
			if status := command.status(); status != c.status {
				t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
			}
			command.nothingLeft()
		})
	}
}

// isPrivateSolver reports whether the command has made the directory in
// which it builds a solver for this run alone.
func isPrivateSolver(added []string) bool {
	for _, name := range added {
		if strings.HasPrefix(name, "oak-solver-") {
			return true
		}
	}
	return false
}

// solverLaw is any law file. Which rung could decide its theorem does not
// matter to the tests that use it.
const solverLaw = "add_commutes: theorem (x: u32, y: u32) { x + y == y + x }\n"

// startPrivateSolverBuild runs `oak prove --solver self`, with args before
// the law file, where the command has to build a solver for this run alone
// and cannot finish building it. --solver self hands the file to the
// prover written in Oak, which is the solver executable, so the command
// asks for the solver whatever its own rungs could have decided; the
// proof caches are off, so it builds one in a directory of its own; and
// the C compiler is one that does not finish. The command makes its
// oak-solver-* directory, spends seconds compiling the solver's Oak
// sources in its own code, and then waits for the C compiler until
// something ends it.
func startPrivateSolverBuild(t *testing.T, args ...string) *oakProcess {
	t.Helper()
	file := filepath.Join(t.TempDir(), "law.oak")
	if err := os.WriteFile(file, []byte(solverLaw), 0o644); err != nil {
		t.Fatal(err)
	}
	env := []string{"OAKPROOFCACHE=off", "OAK_CC=" + slowCompiler(t)}
	return startOak(t, t.TempDir(), env, append(append([]string{"prove", "--solver", "self"}, args...), file)...)
}

// A signal that finds `oak prove` compiling a solver of its own, in its
// own code, removes the directory the solver is built in. The signal is
// sent as soon as the directory exists.
func TestProveRemovesItsPrivateSolverOnASignal(t *testing.T) {
	for _, c := range interruptions {
		t.Run(c.sig.String(), func(t *testing.T) {
			command := startPrivateSolverBuild(t)
			command.awaitScratch("it began to build a solver of its own", isPrivateSolver)
			command.signal(c.sig)
			if status := command.status(); status != c.status {
				t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
			}
			command.nothingLeft()
		})
	}
}

// The same when --timeout ends the command instead of a signal. The limit
// has to expire while the directory exists, and tells the most while the
// command is still compiling in its own code, which lasts seconds from
// the moment the directory is made. So the limit starts short; one that
// expired before the command had made the directory, as it can on a slow
// machine, is tried again doubled.
func TestProveRemovesItsPrivateSolverAtTheTimeLimit(t *testing.T) {
	limits := []time.Duration{3 * time.Second, 6 * time.Second, 12 * time.Second, 24 * time.Second}
	for _, limit := range limits {
		command := startPrivateSolverBuild(t, "--timeout", limit.String())
		built, started := false, time.Now()
		for running := true; running; {
			built = built || isPrivateSolver(command.leftBehind())
			command.descendants()
			select {
			case <-command.exited:
				running = false
			case <-time.After(100 * time.Millisecond):
			}
			if time.Since(started) > startLimit {
				t.Fatalf("the command still runs %s after it started with a limit of %s", startLimit, limit)
			}
		}
		if status := command.status(); status != proveTimeoutStatus {
			t.Fatalf("with --timeout %s the command did not run into the limit (want exit status %d): %s", limit, proveTimeoutStatus, command.outcome())
		}
		command.nothingLeft()
		if built {
			return
		}
		t.Logf("--timeout %s expired before the command had made its solver's directory; trying a longer limit", limit)
	}
	t.Fatalf("the command did not get as far as building its solver within a limit of %s", limits[len(limits)-1])
}
