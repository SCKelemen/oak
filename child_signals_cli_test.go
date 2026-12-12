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

	"github.com/SCKelemen/oak/internal/childproc"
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
//
// What a signal or a limit has to find running is held there by something
// that does not finish by itself, never by work that merely takes long: a
// program that reads input nobody sends, a FIFO nobody reads, a C compiler
// or a solver that is a script asleep. Work that is slow today is fast
// after the next change to the compiler or the prover, and the command
// has then ended before the signal comes.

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

// solverTheorems are theorems that `oak prove` hands to its solver. The
// first three quantify over bytes under a 32-bit parameter, a domain the
// ladder does not enumerate, and no normal form decides them; the fourth
// has a domain small enough for the solver's own exhaustive rung, which the
// ladder leaves to the solver whatever the claim is. None of them has to
// be hard: the solver of these tests is a stand-in that never answers
// (silentSolver).
const solverTheorems = `sum: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { (u32(a) + u32(b) + u32(c)) & u32(255) == (y & u32(255)) } } } }
difference: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { (u32(a) - u32(b) + u32(c)) & u32(255) == (y & u32(255)) } } } }
mixed: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { ((u32(a) ^ u32(b)) + u32(c)) & u32(255) == (y & u32(255)) } } } }
small: theorem (a: u8) { (a ^ a) == u8(0) }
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

// An oakStart says how a command is started where a test needs more than
// startOak gives it.
type oakStart struct {
	// signals names the signals the command is started ignoring and those
	// it is started with at their default, for the command alone
	// (startSignalsEnv). Empty, the command has what the test process has.
	signals string
	// errors, when set, is the command's standard error, which the test
	// then does not read.
	errors *os.File
}

// startOak runs `oak args...` with env added to the environment.
func startOak(t *testing.T, tmp string, env []string, args ...string) *oakProcess {
	t.Helper()
	return startOakAs(t, oakStart{}, tmp, env, args...)
}

// startOakAs runs `oak args...` as how says, with env added to the
// environment. The process is the oak command whatever its command line
// is (standsInEnv).
func startOakAs(t *testing.T, how oakStart, tmp string, env []string, args ...string) *oakProcess {
	t.Helper()
	executable, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	p := &oakProcess{t: t, tmp: tmp, before: map[string]bool{}, seen: map[int]string{}, lines: make(chan string, 256), exited: make(chan struct{}), drained: make(chan struct{})}
	for _, name := range p.entries() {
		p.before[name] = true
	}
	if how.signals == "" {
		// A command of a test is started with SIGINT and SIGHUP at their
		// default whatever the test process was started with. Under
		// nohup, or in the background of a shell, the command would be
		// started ignoring one of them and would be right not to end on
		// it (docs/spec/115-tooling.md section 1, "A signal the command
		// was started ignoring"); the rows that end a command by that
		// signal run there all the same.
		var defaults []string
		for _, sig := range []syscall.Signal{syscall.SIGINT, syscall.SIGHUP} {
			if childproc.StartedIgnoring(sig) {
				defaults = append(defaults, strconv.Itoa(int(sig)))
				t.Logf("this process was started ignoring %s: the command is started with it at its default", sig)
			}
		}
		if len(defaults) != 0 {
			how.signals = "default=" + strings.Join(defaults, ",")
		}
	}
	p.cmd = exec.Command(executable, args...)
	p.cmd.Env = append(append(os.Environ(), "TMPDIR="+tmp, standsInEnv+"=1"), env...)
	if how.signals != "" {
		p.cmd.Env = append(p.cmd.Env, startSignalsEnv+"="+how.signals)
	}
	p.cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	p.cmd.Stderr = &p.stderr
	if how.errors != nil {
		p.cmd.Stderr = how.errors
	}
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

// signal sends sig to the command alone and returns the time at which it
// had been sent.
func (p *oakProcess) signal(sig syscall.Signal) time.Time {
	p.t.Helper()
	if err := syscall.Kill(p.cmd.Process.Pid, sig); err != nil {
		p.t.Fatal(err)
	}
	return time.Now()
}

// status waits for the command to end and returns its exit status, or -1
// when a signal killed it.
func (p *oakProcess) status() int {
	p.t.Helper()
	return p.statusWithin(30 * time.Second)
}

// statusWithin is status for a command ended by its own timer rather than
// by a signal: limit covers the end it was given and the grace after it.
func (p *oakProcess) statusWithin(limit time.Duration) int {
	p.t.Helper()
	select {
	case <-p.exited:
		return p.cmd.ProcessState.ExitCode()
	case <-time.After(limit):
		p.t.Fatalf("the command is still running %s after it was told to end", limit)
		return 0
	}
}

// nothingLeft checks that no process found below the command still runs,
// the watchdog included, and that its temporary directory holds what it
// held before. The watchdog leaves when it reads the end of its pipe, which
// a watchdog that was still starting does only once it has started. How
// long a process takes to start is the machine's affair, so a watchdog
// gets as long as anything that starts; whatever else the command left
// gets half a minute.
func (p *oakProcess) nothingLeft() {
	p.t.Helper()
	began, limit := time.Now(), 30*time.Second
	for {
		var pids []int
		var running []string
		for pid, command := range p.seen {
			if processAlive(pid) {
				pids = append(pids, pid)
				running = append(running, fmt.Sprintf("%d %s", pid, command))
			}
		}
		if len(running) == 0 {
			break
		}
		if time.Since(began) > limit {
			if limit < startLimit && onlyWatchdogs(pids) {
				limit = startLimit
				continue
			}
			p.t.Errorf("still running %s after the command ended:\n%s", limit, strings.Join(running, "\n"))
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	if left := p.leftBehind(); len(left) != 0 {
		p.t.Errorf("left in the temporary directory: %v", left)
	}
}

// onlyWatchdogs reports whether each of the processes that still runs is a
// watchdog, by the command line it has now: the one it was found with may
// be that of the command it was forked from.
func onlyWatchdogs(pids []int) bool {
	for _, pid := range pids {
		// ps fails for a process that is gone.
		if out, err := exec.Command("ps", "-o", "command=", "-p", strconv.Itoa(pid)).Output(); err == nil && !isWatchdog(string(out)) {
			return false
		}
	}
	return true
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
// limit, counted from since. It fails for a process it found running later
// than that and for nothing else: the clock is read before the processes
// are looked at, so the time for which the test itself was kept from
// running, on a busy machine, is not counted against them.
func endedWithin(t *testing.T, since time.Time, limit time.Duration, pids ...int) {
	t.Helper()
	for {
		looked := time.Now()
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
		if after := looked.Sub(since); after > limit {
			t.Fatalf("%d of %d child processes still run %s after the signal; the limit is %s", running, len(pids), after.Round(time.Millisecond), limit)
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

// silentSolverStarted names, in the environment of a command, the
// directory in which the stand-in solver leaves a file when it starts.
// Nothing but the stand-in reads it: a script that this file writes.
const silentSolverStarted = "OAK_TEST_SOLVER_STAND_IN_STARTED"

// silentSolverAsleep is the command line of a stand-in solver once it has
// started: it sleeps for longer than any limit these tests set, and not
// forever, so that a test that fails cannot leave one behind for good.
const silentSolverAsleep = "sleep 600"

// A silentSolver is a solver for `oak prove` that never answers.
//
// The tests of a proof under a signal and under --timeout need a solver
// that is still at work when the signal or the limit comes. No theorem
// keeps the real one at work: every rung of the prover has a budget, and a
// theorem that exhausts them all is open within a second or two. So the
// commands of these tests get another solver, through what a command
// reads anyway. A command builds its solver with the C compiler that
// OAK_CC names and keeps it in the proof cache that OAKPROOFCACHE names
// (oakSolverBinary). Here the C compiler is a script whose output,
// whatever it is given to compile, is the stand-in, and the proof cache is
// the test's own. A command compiles the solver's Oak sources, gets the
// stand-in for an executable, publishes it under the key of its solver,
// and from then on starts it, signals it and collects it as it does a
// solver, in the solver's place in its process tree. Nothing in the
// command knows of the stand-in.
//
// The stand-in leaves a file named by its process id in the directory that
// silentSolverStarted names and then becomes a sleep, which reads nothing
// and writes nothing. The file is how a test knows that the command has
// reached its solver, and which processes the solver is.
type silentSolver struct {
	// env makes a command build, keep and run the stand-in.
	env []string
	// laws is the law file the proofs are of.
	laws string
}

// newSilentSolver writes the stand-in's compiler and the law file for the
// commands of one test, and has a first command build the stand-in. That
// takes as long as the solver's Oak sources take to compile, which is the
// machine's affair; the commands after it find the stand-in in the cache,
// and get to it at once.
func newSilentSolver(t *testing.T) *silentSolver {
	t.Helper()
	dir := t.TempDir()
	solver := fmt.Sprintf("#!/bin/sh\n[ -n \"$%[1]s\" ] && : > \"$%[1]s/$$\"\nexec %[2]s\n", silentSolverStarted, silentSolverAsleep)
	compiler := filepath.Join(dir, "cc")
	script := "#!/bin/sh\n# A C compiler whose output is a solver that never answers\n# (child_signals_cli_test.go).\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"-o\" ]; then out=$2; fi\n  shift\ndone\ncat > \"$out\" <<'SOLVER'\n" + solver + "SOLVER\nchmod 700 \"$out\"\n"
	if err := os.WriteFile(compiler, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	cache := filepath.Join(dir, "proofs")
	if err := os.Mkdir(cache, 0o700); err != nil {
		t.Fatal(err)
	}
	laws := filepath.Join(dir, "laws.oak")
	if err := os.WriteFile(laws, []byte(solverTheorems), 0o644); err != nil {
		t.Fatal(err)
	}
	s := &silentSolver{env: []string{"OAK_CC=" + compiler, "OAKPROOFCACHE=" + cache, "OAK_SOLVER_CACHE="}, laws: laws}
	// --solver self asks for the solver whatever the theorems are.
	first := s.prove(t, "--solver", "self")
	first.awaitSolver()
	first.signal(syscall.SIGTERM)
	first.status()
	if kept, err := os.ReadDir(cache); err != nil || len(kept) == 0 {
		t.Fatalf("the command that built the stand-in solver kept nothing in the proof cache %s for the commands after it (%v)", cache, err)
	}
	return s
}

// A silentProof is `oak prove` running on the law file with the stand-in
// for its solver.
type silentProof struct {
	*oakProcess
	// started is the directory in which this command's stand-ins leave
	// their files.
	started string
}

// prove runs `oak prove`, with args before the law file.
func (s *silentSolver) prove(t *testing.T, args ...string) *silentProof {
	t.Helper()
	started := t.TempDir()
	env := append([]string{silentSolverStarted + "=" + started}, s.env...)
	command := startOak(t, t.TempDir(), env, append(append([]string{"prove"}, args...), s.laws)...)
	return &silentProof{oakProcess: command, started: started}
}

// solvers lists the stand-in processes this command has started, and
// remembers them for the cleanup and for the check that nothing is left.
func (p *silentProof) solvers() []int {
	p.t.Helper()
	entries, err := os.ReadDir(p.started)
	if err != nil {
		p.t.Fatal(err)
	}
	var pids []int
	for _, entry := range entries {
		pid, err := strconv.Atoi(entry.Name())
		if err != nil {
			p.t.Fatalf("the stand-in solver left a file named %q, not a process id", entry.Name())
		}
		pids = append(pids, pid)
		p.seen[pid] = "the stand-in solver"
	}
	return pids
}

// awaitSolver waits until the command runs its solver, and returns the
// solver's processes: those that have left their file, once the process
// table shows each of them below the command, where the command's solver
// runs, and asleep. A stand-in that is still starting is not one to time a
// signal against: how long a process takes to start is the machine's
// affair, and nothing ends it before it has started.
func (p *silentProof) awaitSolver() []int {
	p.t.Helper()
	deadline := time.Now().Add(startLimit)
	for {
		started, asleep := p.solvers(), 0
		if len(started) != 0 {
			below := p.descendants()
			for _, pid := range started {
				if below[pid] == silentSolverAsleep {
					asleep++
				}
			}
			if asleep == len(started) {
				return started
			}
		}
		select {
		case <-p.exited:
			p.t.Fatalf("the command ended before its solver ran: %s", p.outcome())
		case <-time.After(20 * time.Millisecond):
		}
		if time.Now().After(deadline) {
			p.t.Fatalf("the command did not get its solver running within %s: %d stand-ins have started, and %d of them are processes below the command that sleep", startLimit, len(started), asleep)
		}
	}
}

// nothingLeft is the check of every command (oakProcess.nothingLeft), with
// the stand-ins that started after the test last looked among the
// processes that have to be gone.
func (p *silentProof) nothingLeft() {
	p.t.Helper()
	p.solvers()
	p.oakProcess.nothingLeft()
}

// One SIGTERM or SIGINT to `oak prove` while its solver runs ends the
// solver within a second and the command with the signal's status, and no
// solver process and no scratch file remains (review report
// prover-performance, finding 4). The solver is asked both ways the command
// asks it: as the pool of processes that race a theorem's orders, which the
// command starts and collects when they answer, and as the one process of
// --solver self, which it runs and waits for. --solver self runs the
// solver whatever the theorems are; the pool is started for theorems the
// ladder leaves pending, which solverTheorems are.
func TestProveEndsTheSolverOnASignal(t *testing.T) {
	standIn := newSilentSolver(t)
	for _, mode := range []struct {
		name string
		args []string
	}{
		{"pool", nil},
		{"self", []string{"--solver", "self"}},
	} {
		for _, c := range interruptions {
			t.Run(mode.name+"/"+c.sig.String(), func(t *testing.T) {
				command := standIn.prove(t, mode.args...)
				solvers := command.awaitSolver()
				sent := command.signal(c.sig)
				endedWithin(t, sent, endLimit, solvers...)
				if status := command.status(); status != c.status {
					t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
				}
				command.nothingLeft()
			})
		}
	}
}

// proveLimits are the limits a test of --timeout tries in turn. The state a
// test is about has to be reached before the limit expires, and how long
// that takes is the machine's affair: the first is short, for the machine
// that reaches it at once, and each is tried only when the one before it
// expired too early.
var proveLimits = []time.Duration{3 * time.Second, 6 * time.Second, 12 * time.Second, 24 * time.Second, 48 * time.Second, 96 * time.Second}

// --timeout ends `oak prove` as a signal does, with a status of its own
// and no row for what it had not decided. The limit has to expire while
// the solver runs. It starts short, and one that expired before the command
// had started its solver, as it can on a slow machine, is tried again
// doubled: such a run ends with the limit's status all the same.
func TestProveTimeout(t *testing.T) {
	standIn := newSilentSolver(t)
	limits := proveLimits
	reached := false
	for _, limit := range limits {
		command := standIn.prove(t, "--timeout", limit.String())
		// Watch for the solver until the limit ends the command.
		started, looked := time.Now(), time.Time{}
		for running := true; running; {
			if len(command.solvers()) != 0 && time.Since(looked) > time.Second {
				// For the check that nothing is left: the watchdog as well.
				command.descendants()
				looked = time.Now()
			}
			select {
			case <-command.exited:
				running = false
			case <-time.After(20 * time.Millisecond):
			}
			if time.Since(started) > limit+startLimit {
				t.Fatalf("the command still runs %s after its limit of %s expired", startLimit, limit)
			}
		}
		if status := command.status(); status != proveTimeoutStatus {
			t.Fatalf("with --timeout %s the command did not run into the limit (want exit status %d): %s", limit, proveTimeoutStatus, command.outcome())
		}
		solvers := command.solvers()
		message := fmt.Sprintf("oak prove: no verdict within %s (--timeout)\n", limit)
		if text := command.stderr.String(); strings.Count(text, message) != 1 {
			t.Errorf("standard error does not say once that the limit of %s expired:\n%s", limit, text)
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
		if len(solvers) != 0 {
			reached = true
			break
		}
		t.Logf("--timeout %s expired before the command had started its solver; trying a longer limit", limit)
	}
	if !reached {
		t.Fatalf("the command did not get as far as its solver within a limit of %s", limits[len(limits)-1])
	}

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
	limits := proveLimits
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
