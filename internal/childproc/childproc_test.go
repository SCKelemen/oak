//go:build darwin || linux

package childproc

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

// The tests run this test binary in other roles, chosen by helperEnv: as a
// command that starts children through the package and is then signaled
// ("command:<scenario>"), and as the children themselves ("child:<kind>").
// A process cannot be shown to end itself from the inside.
const (
	helperEnv  = "OAK_CHILDPROC_TEST"
	scratchEnv = "OAK_CHILDPROC_TEST_SCRATCH"
	markerEnv  = "OAK_CHILDPROC_TEST_MARKER"
	// A child that nothing ends leaves on its own after childLife, so a
	// failed test cannot leave one behind for long.
	childLife = time.Minute
)

func TestMain(m *testing.M) {
	if role := os.Getenv(helperEnv); role != "" {
		kind, argument, _ := strings.Cut(role, ":")
		switch kind {
		case "command":
			os.Exit(commandRole(argument))
		case "child":
			os.Exit(childRole(argument))
		}
		fmt.Fprintf(os.Stderr, "unknown role %q\n", role)
		os.Exit(2)
	}
	os.Exit(m.Run())
}

// self is this test binary in another role.
func self(role string) *exec.Cmd {
	executable, err := os.Executable()
	if err != nil {
		panic(err)
	}
	cmd := exec.Command(executable)
	cmd.Env = append(os.Environ(), helperEnv+"="+role)
	cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
	return cmd
}

// childRole is a program a command starts. The kinds "plain", "stubborn"
// and "parent" report "child <pid> <process group> <session>" and stay.
func childRole(kind string) int {
	switch kind {
	case "stubborn":
		signal.Ignore(syscall.SIGINT, syscall.SIGTERM, syscall.SIGHUP)
	case "parent":
		// What a compiler driver or a wrapper script does: a process of
		// its own, in the same group.
		grandchild := self("child:plain")
		if err := grandchild.Start(); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
	case "exit3":
		return 3
	case "print":
		fmt.Println("printed")
		return 0
	case "sigkill":
		_ = syscall.Kill(os.Getpid(), syscall.SIGKILL)
		time.Sleep(childLife)
		return 2
	case "forker", "stubbornforker":
		// A process that is always forking, which is what a test worker is
		// while it runs a campaign: it reports "forking <pid>", then starts
		// one process after another, each of which would stay for a minute
		// and is killed and collected at once.
		if kind == "stubbornforker" {
			// Only a kill ends this one. A process the kernel kills dies
			// at the end of the system call it is in, with its fork done.
			// The Go runtime catches SIGTERM and ends the process itself,
			// and in 56 rounds of the test below no child of a forker
			// that SIGTERM ended was missed; one that is killed is.
			signal.Ignore(syscall.SIGINT, syscall.SIGTERM, syscall.SIGHUP)
		}
		sleep, err := exec.LookPath("sleep")
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		// An address space in many pieces, each written to between two
		// forks, makes every fork long, as a sanitizer's makes a worker's:
		// a signal is then likely to find one in flight.
		var written [][]byte
		for i := 0; i < 1024; i++ {
			protection := syscall.PROT_READ
			if i%2 == 0 {
				protection |= syscall.PROT_WRITE
			}
			region, err := syscall.Mmap(-1, 0, 1<<16, protection, syscall.MAP_ANON|syscall.MAP_PRIVATE)
			if err != nil {
				break
			}
			if i%2 == 0 {
				written = append(written, region)
			}
		}
		fmt.Printf("forking %d\n", os.Getpid())
		for started := time.Now(); time.Since(started) < childLife; {
			for _, region := range written {
				region[0]++
			}
			child := exec.Command(sleep, "60")
			if err := child.Start(); err != nil {
				fmt.Fprintln(os.Stderr, err)
				return 2
			}
			_ = child.Process.Kill()
			_ = child.Wait()
		}
		return 0
	}
	// getsid(0): package syscall has it as a function on Darwin only.
	session, _, _ := syscall.RawSyscall(syscall.SYS_GETSID, 0, 0, 0)
	fmt.Printf("child %d %d %d\n", os.Getpid(), syscall.Getpgrp(), int(session))
	time.Sleep(childLife)
	return 0
}

// commandRole stands in for an oak command: it records a scratch
// directory, makes a marker file that only a deferred function of its own
// removes, starts children as the scenario says, and waits for them.
// Nothing but a signal or Exit ends it early, so reaching the end is
// reported as "returned". A scenario that waits for neither a child nor
// the test goes on for childLife and no longer, like a child: the test may
// be gone.
func commandRole(scenario string) int {
	switch scenario {
	case "hurry":
		// Only a second signal can cut this grace period short.
		killDelay = time.Hour
	case "nohup":
		signal.Ignore(syscall.SIGHUP)
	}
	switch scenario {
	case "group", "foreground", "stubborn", "hurry", "nohup", "pool", "busy", "checkpoint", "unwaited":
		// Deferred first, as a command does, so that it runs last.
		defer HandleSignals()()
	}
	if scratch := os.Getenv(scratchEnv); scratch != "" {
		if err := os.MkdirAll(filepath.Join(scratch, "nested"), 0o700); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		defer Scratch(scratch)()
	}
	if marker := os.Getenv(markerEnv); marker != "" {
		if err := os.WriteFile(marker, nil, 0o600); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		// Not recorded with Scratch: it goes only if this function is
		// unwound.
		defer os.Remove(marker)
	}
	var err error
	switch scenario {
	case "group":
		err = Run(self("child:parent"))
	case "foreground":
		err = RunForeground(self("child:plain"))
	case "stubborn", "hurry":
		err = Run(self("child:stubborn"))
	case "nohup":
		err = Run(self("child:plain"))
	case "pool":
		// As the prover runs its solver: children started together, their
		// output read here, and collected by a deferred function.
		first, second := self("child:plain"), self("child:plain")
		first.Stdout = nil
		output, pipeErr := first.StdoutPipe()
		if pipeErr != nil {
			fmt.Fprintln(os.Stderr, pipeErr)
			return 2
		}
		for _, cmd := range []*exec.Cmd{first, second} {
			if err := Start(cmd); err != nil {
				fmt.Fprintln(os.Stderr, err)
				return 2
			}
		}
		defer func() {
			_ = Wait(first)
			_ = Wait(second)
		}()
		_, err = io.Copy(os.Stdout, output)
	case "busy":
		// A command in its own code: it makes no call to be unwound from.
		fmt.Println("busy")
		for started := time.Now(); time.Since(started) < childLife; {
			time.Sleep(time.Millisecond)
		}
	case "checkpoint":
		// A command in its own code that passes a checkpoint between its
		// steps: it is unwound there.
		fmt.Println("busy")
		for started := time.Now(); time.Since(started) < childLife; {
			time.Sleep(time.Millisecond)
			Checkpoint()
		}
	case "unwaited":
		// As `oak test` keeps a worker: started, and not waited for while
		// the command goes on with its own work.
		if err := Start(self("child:stubbornforker")); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		for started := time.Now(); time.Since(started) < childLife; {
			time.Sleep(time.Millisecond)
			Checkpoint()
		}
	case "abandon":
		// The process gives its watchdog up, as it does after a write to
		// it that did not complete, and lives on with its child.
		if err := Start(self("child:plain")); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		watchdog := awaitWatchdog(time.Minute)
		super.mu.Lock()
		if super.watch.pipe != nil {
			_ = super.watch.pipe.Close()
			super.watch.pipe, super.watch.failed = nil, true
		}
		super.mu.Unlock()
		fmt.Printf("watchdog %d\n", watchdog)
		_, _ = bufio.NewReader(os.Stdin).ReadString('\n')
		Exit(0)
	case "killedforker":
		// Killed outright while a child of its own is forking.
		forker := self("child:forker")
		if err := Start(forker); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		fmt.Printf("watchdog %d\n", awaitWatchdog(time.Minute))
		err = Wait(forker)
	case "exit":
		// Exit when the test says so, with children running.
		child := self("child:parent")
		if err := Start(child); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		_, _ = bufio.NewReader(os.Stdin).ReadString('\n')
		Exit(7)
	case "killed":
		// No handler: the process is killed outright, and the watchdog is
		// what ends a group and a foreground program.
		group := self("child:parent")
		if err := Start(group); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		go func() { _ = RunForeground(self("child:plain")) }()
		fmt.Printf("watchdog %d\n", awaitWatchdog(time.Minute))
		err = Wait(group)
	case "quick":
		// The watchdog's start falls due here, by hand: with no child
		// running, and then with one.
		watchdogDelay = time.Hour
		if err := Run(self("child:print")); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		super.watch.due(super)
		without := awaitWatchdog(0)
		if err := Start(self("child:plain")); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 2
		}
		super.watch.due(super)
		fmt.Printf("watchdog %d %d\n", without, awaitWatchdog(0))
		_, _ = bufio.NewReader(os.Stdin).ReadString('\n')
		Exit(0)
	default:
		fmt.Fprintf(os.Stderr, "unknown scenario %q\n", scenario)
		return 2
	}
	fmt.Printf("returned %v\n", err)
	return 0
}

// awaitWatchdog returns the watchdog's process once it runs, or 0 after
// the limit.
func awaitWatchdog(limit time.Duration) int {
	deadline := time.Now().Add(limit)
	for {
		super.mu.Lock()
		pid := super.watch.pid
		super.mu.Unlock()
		if pid != 0 || time.Now().After(deadline) {
			return pid
		}
		time.Sleep(10 * time.Millisecond)
	}
}

// A running is a command role under test.
type running struct {
	t       *testing.T
	cmd     *exec.Cmd
	stdin   io.WriteCloser
	lines   chan string
	skipped [][]string // lines read while looking for another
	// scratch is the directory the command records with Scratch; marker is
	// the file only its own deferred function removes.
	scratch, marker string
	// started holds every process the command reported, for the cleanup.
	started []int
}

// startCommand runs this binary as a command in a process group of its
// own, so that a signal sent to it reaches nothing else, with a scratch
// directory for it to record.
func startCommand(t *testing.T, scenario string) *running {
	t.Helper()
	dir := t.TempDir()
	r := &running{t: t, scratch: filepath.Join(dir, "scratch"), marker: filepath.Join(dir, "marker"), lines: make(chan string, 64)}
	r.cmd = self("command:" + scenario)
	r.cmd.Env = append(r.cmd.Env, scratchEnv+"="+r.scratch, markerEnv+"="+r.marker)
	r.cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	r.cmd.Stdout = nil
	stdout, err := r.cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if r.stdin, err = r.cmd.StdinPipe(); err != nil {
		t.Fatal(err)
	}
	if err := r.cmd.Start(); err != nil {
		t.Fatal(err)
	}
	go func() {
		scanner := bufio.NewScanner(stdout)
		for scanner.Scan() {
			r.lines <- scanner.Text()
		}
		close(r.lines)
	}()
	t.Cleanup(func() {
		// Whatever the test left running goes, by process id.
		_ = r.cmd.Process.Kill()
		for _, pid := range r.started {
			_ = syscall.Kill(pid, syscall.SIGKILL)
		}
		_ = r.stdin.Close()
		_, _ = r.cmd.Process.Wait()
	})
	return r
}

// line returns the fields of the command's first unread output line that
// starts with word; the lines before it stay unread, since the command and
// its children report in no fixed order. The limit is generous: the machine
// may be busy, and nothing has been signaled yet.
func (r *running) line(word string) []string {
	r.t.Helper()
	for i, fields := range r.skipped {
		if fields[0] == word {
			r.skipped = append(r.skipped[:i], r.skipped[i+1:]...)
			return fields
		}
	}
	timeout := time.After(2 * time.Minute)
	for {
		select {
		case text, ok := <-r.lines:
			if !ok {
				r.t.Fatalf("the command ended before reporting %q", word)
			}
			fields := strings.Fields(text)
			switch {
			case len(fields) == 0:
			case fields[0] == word:
				return fields
			case fields[0] == "returned":
				r.t.Fatalf("the command's children ended before it was signaled: %s", text)
			default:
				r.skipped = append(r.skipped, fields)
			}
		case <-timeout:
			r.t.Fatalf("no %q line from the command", word)
		}
	}
}

// child reads one child's report and returns its process, process group
// and session.
func (r *running) child() (pid, group, session int) {
	r.t.Helper()
	fields := r.line("child")
	if len(fields) != 4 {
		r.t.Fatalf("unreadable child report %q", fields)
	}
	var numbers [3]int
	for i, field := range fields[1:] {
		n, err := strconv.Atoi(field)
		if err != nil {
			r.t.Fatalf("unreadable child report %q", fields)
		}
		numbers[i] = n
	}
	r.started = append(r.started, numbers[0])
	return numbers[0], numbers[1], numbers[2]
}

// exit waits for the command to end and returns its exit status, or -1
// when a signal killed it.
func (r *running) exit() int {
	r.t.Helper()
	done := make(chan error, 1)
	go func() { done <- r.cmd.Wait() }()
	select {
	case err := <-done:
		var exit *exec.ExitError
		if err != nil && !errors.As(err, &exit) {
			r.t.Fatal(err)
		}
		return r.cmd.ProcessState.ExitCode()
	case <-time.After(30 * time.Second):
		r.t.Fatal("the command is still running 30 s after it was told to end")
		return 0
	}
}

// alive reports whether a process is running. A zombie is not: it has
// ended, whoever has yet to collect it. Linux shows that state, which
// lasts for as long as the parent does not ask (a container without an
// init process never asks); on Darwin a process that has ended is
// collected at once by the command that waits for it or by launchd.
func alive(pid int) bool {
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

// endWithin fails the test unless every process has ended within the
// limit, counted from since.
func endWithin(t *testing.T, since time.Time, limit time.Duration, pids ...int) {
	t.Helper()
	for {
		running := 0
		for _, pid := range pids {
			if alive(pid) {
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

func scratchGone(t *testing.T, r *running) {
	t.Helper()
	if _, err := os.Stat(r.scratch); !errors.Is(err, os.ErrNotExist) {
		t.Errorf("the scratch directory is still there (stat: %v)", err)
	}
}

// unwound checks that the command's own deferred function ran: the command
// was ended from a call into the package, not cut off.
func unwound(t *testing.T, r *running) {
	t.Helper()
	if _, err := os.Stat(r.marker); !errors.Is(err, os.ErrNotExist) {
		t.Errorf("the command's deferred function did not run: its marker file is still there (stat: %v)", err)
	}
}

// One signal to the command alone ends a child and what the child
// started, removes the scratch directory, and gives the status a shell
// reports for that signal.
func TestSignalEndsTheChildren(t *testing.T) {
	for _, c := range []struct {
		sig    syscall.Signal
		status int
	}{
		{syscall.SIGTERM, 143},
		{syscall.SIGINT, 130},
		{syscall.SIGHUP, 129},
	} {
		t.Run(c.sig.String(), func(t *testing.T) {
			r := startCommand(t, "group")
			// The child and the process it started report in either order.
			first, firstGroup, firstSession := r.child()
			second, secondGroup, secondSession := r.child()
			child := first
			if second == secondGroup {
				child = second
			}
			for _, id := range []int{firstGroup, firstSession, secondGroup, secondSession} {
				if id != child {
					t.Fatalf("the child %d and what it started are not alone in one process group and session: groups %d and %d, sessions %d and %d",
						child, firstGroup, secondGroup, firstSession, secondSession)
				}
			}
			own := r.cmd.Process.Pid
			sent := time.Now()
			if err := syscall.Kill(own, c.sig); err != nil {
				t.Fatal(err)
			}
			endWithin(t, sent, time.Second, first, second)
			if status := r.exit(); status != c.status {
				t.Errorf("exit status %d, want %d", status, c.status)
			}
			scratchGone(t, r)
			unwound(t, r)
		})
	}
}

// The user's program stays in the command's process group and gets the
// command's signal itself.
func TestSignalIsPassedToTheForegroundProgram(t *testing.T) {
	r := startCommand(t, "foreground")
	program, group, _ := r.child()
	if own := r.cmd.Process.Pid; group != own {
		t.Fatalf("the program is in process group %d, not the command's %d", group, own)
	}
	sent := time.Now()
	if err := syscall.Kill(r.cmd.Process.Pid, syscall.SIGTERM); err != nil {
		t.Fatal(err)
	}
	endWithin(t, sent, time.Second, program)
	if status := r.exit(); status != 143 {
		t.Errorf("exit status %d, want 143", status)
	}
	scratchGone(t, r)
	unwound(t, r)
}

// A command that collects several children in a deferred function, as the
// prover collects its solver processes, is unwound through that function
// and the ones deferred before it.
func TestSignalUnwindsThroughDeferredWaits(t *testing.T) {
	r := startCommand(t, "pool")
	first, _, _ := r.child()
	second, _, _ := r.child()
	sent := time.Now()
	if err := syscall.Kill(r.cmd.Process.Pid, syscall.SIGTERM); err != nil {
		t.Fatal(err)
	}
	endWithin(t, sent, time.Second, first, second)
	if status := r.exit(); status != 143 {
		t.Errorf("exit status %d, want 143", status)
	}
	scratchGone(t, r)
	unwound(t, r)
}

// A command that is busy in its own code is not waited for beyond
// unwindDelay: the process ends, and what was recorded with Scratch is
// removed although no deferred function of the command ran.
func TestSignalEndsABusyCommand(t *testing.T) {
	r := startCommand(t, "busy")
	r.line("busy")
	if err := syscall.Kill(r.cmd.Process.Pid, syscall.SIGTERM); err != nil {
		t.Fatal(err)
	}
	if status := r.exit(); status != 143 {
		t.Errorf("exit status %d, want 143", status)
	}
	scratchGone(t, r)
}

// A child that ignores the signal is killed when the grace period ends.
func TestStubbornChildIsKilled(t *testing.T) {
	r := startCommand(t, "stubborn")
	child, _, _ := r.child()
	sent := time.Now()
	if err := syscall.Kill(r.cmd.Process.Pid, syscall.SIGTERM); err != nil {
		t.Fatal(err)
	}
	endWithin(t, sent, killDelay+time.Second, child)
	if elapsed := time.Since(sent); elapsed < killDelay {
		t.Errorf("the child was killed after %s, before the grace period of %s", elapsed, killDelay)
	}
	if status := r.exit(); status != 143 {
		t.Errorf("exit status %d, want 143", status)
	}
	scratchGone(t, r)
}

// A second signal ends the grace period: the command of this scenario
// would otherwise wait an hour for its child.
func TestSecondSignalSkipsTheGrace(t *testing.T) {
	r := startCommand(t, "hurry")
	child, _, _ := r.child()
	// Two signals of one kind sent close together may be delivered as
	// one, so the signal is repeated until the command has ended.
	done := make(chan int, 1)
	go func() { done <- r.exit() }()
	status, ended := 0, false
	for !ended {
		_ = syscall.Kill(r.cmd.Process.Pid, syscall.SIGINT)
		select {
		case status = <-done:
			ended = true
		case <-time.After(200 * time.Millisecond):
		}
	}
	if status != 130 {
		t.Errorf("exit status %d, want 130", status)
	}
	endWithin(t, time.Now(), time.Second, child)
	scratchGone(t, r)
}

// A signal the process was told to ignore (nohup) stays ignored.
func TestIgnoredSignalStaysIgnored(t *testing.T) {
	r := startCommand(t, "nohup")
	child, _, _ := r.child()
	if err := syscall.Kill(r.cmd.Process.Pid, syscall.SIGHUP); err != nil {
		t.Fatal(err)
	}
	time.Sleep(300 * time.Millisecond)
	if !alive(r.cmd.Process.Pid) || !alive(child) {
		t.Fatal("an ignored SIGHUP ended the command or its child")
	}
	sent := time.Now()
	if err := syscall.Kill(r.cmd.Process.Pid, syscall.SIGTERM); err != nil {
		t.Fatal(err)
	}
	endWithin(t, sent, time.Second, child)
	if status := r.exit(); status != 143 {
		t.Errorf("exit status %d, want 143", status)
	}
}

// Exit ends the children and removes the scratch directory, with the
// caller's status.
func TestExitEndsTheChildren(t *testing.T) {
	r := startCommand(t, "exit")
	child, _, _ := r.child()
	grandchild, _, _ := r.child()
	asked := time.Now()
	if _, err := io.WriteString(r.stdin, "now\n"); err != nil {
		t.Fatal(err)
	}
	endWithin(t, asked, time.Second, child, grandchild)
	if status := r.exit(); status != 7 {
		t.Errorf("exit status %d, want 7", status)
	}
	scratchGone(t, r)
}

// A command that is killed outright cannot end anything: the watchdog
// does, for a child's whole group and for the foreground program.
func TestWatchdogEndsTheChildrenOfAKilledProcess(t *testing.T) {
	r := startCommand(t, "killed")
	pids := make([]int, 3)
	for i := range pids {
		pids[i], _, _ = r.child()
	}
	fields := r.line("watchdog")
	watchdog, err := strconv.Atoi(fields[1])
	if err != nil || watchdog == 0 {
		t.Fatalf("the watchdog did not start: %q", fields)
	}
	r.started = append(r.started, watchdog)
	sent := time.Now()
	if err := r.cmd.Process.Kill(); err != nil {
		t.Fatal(err)
	}
	// The watchdog acts when it reads the end of its pipe, which it can
	// only do once it has started; on a busy machine it may still be
	// starting. The limit is what tells its kill from the children's own
	// end after childLife.
	endWithin(t, sent, childLife/3, pids...)
	endWithin(t, sent, childLife/3+time.Second, watchdog)
	if status := r.exit(); status != -1 {
		t.Errorf("exit status %d, want a death by signal", status)
	}
}

// The watchdog is for children that run on: when its start falls due and
// the child has already ended, none is started.
func TestWatchdogWaitsForALongRunningChild(t *testing.T) {
	r := startCommand(t, "quick")
	fields := r.line("watchdog")
	if len(fields) != 3 || fields[1] != "0" {
		t.Errorf("a watchdog was started with no child running: %q", fields)
	}
	if len(fields) != 3 || fields[2] == "0" {
		t.Errorf("no watchdog was started with a child running: %q", fields)
	}
	child, _, _ := r.child()
	if _, err := io.WriteString(r.stdin, "now\n"); err != nil {
		t.Fatal(err)
	}
	if status := r.exit(); status != 0 {
		t.Errorf("exit status %d, want 0", status)
	}
	endWithin(t, time.Now(), time.Second, child)
}

// Without a signal the functions are their os/exec namesakes.
func TestRunReportsTheChildsOwnEnd(t *testing.T) {
	quiet := func(role string) *exec.Cmd {
		cmd := self(role)
		cmd.Stdout, cmd.Stderr = nil, nil
		return cmd
	}
	err := Run(quiet("child:exit3"))
	var exit *exec.ExitError
	if !errors.As(err, &exit) || exit.ExitCode() != 3 {
		t.Errorf("Run: %v, want exit status 3", err)
	}
	if _, signaled := Signaled(err); signaled {
		t.Errorf("Signaled reports a signal for %v", err)
	}
	out, err := Output(quiet("child:print"))
	if err != nil || string(out) != "printed\n" {
		t.Errorf("Output: %q, %v", out, err)
	}
	if _, err := Output(self("child:print")); err == nil {
		t.Error("Output accepted a command whose Stdout was set")
	}
	if err := Run(exec.Command(filepath.Join(t.TempDir(), "missing"))); err == nil {
		t.Error("Run started a program that does not exist")
	}
	got, signaled := Signaled(RunForeground(quiet("child:sigkill")))
	if want := (Termination{Signal: int(syscall.SIGKILL), Name: "SIGKILL (" + syscall.SIGKILL.String() + ")"}); !signaled || got != want {
		t.Errorf("Signaled = %+v, %v; want %+v", got, signaled, want)
	}
	super.mu.Lock()
	left := len(super.children)
	super.mu.Unlock()
	if left != 0 {
		t.Errorf("%d children are still recorded after they were collected", left)
	}
}

// The function Scratch returns removes the path and forgets it.
func TestScratchRemovesWhatItRecorded(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "work")
	if err := os.MkdirAll(filepath.Join(dir, "nested"), 0o700); err != nil {
		t.Fatal(err)
	}
	remove := Scratch(dir)
	super.mu.Lock()
	recorded := super.scratch[dir]
	super.mu.Unlock()
	if recorded != 1 {
		t.Fatalf("recorded %d times, want once", recorded)
	}
	remove()
	if _, err := os.Stat(dir); !errors.Is(err, os.ErrNotExist) {
		t.Errorf("the directory is still there (stat: %v)", err)
	}
	super.mu.Lock()
	_, recordedStill := super.scratch[dir]
	super.mu.Unlock()
	if recordedStill {
		t.Error("the directory is still recorded after it was removed")
	}
}

// A signal is named as POSIX names it, with the system's description, and
// the two that end a command on its user's request are marked.
func TestTerminationNamesTheSignal(t *testing.T) {
	for _, c := range []struct {
		sig       syscall.Signal
		name      string
		requested bool
	}{
		{syscall.SIGTRAP, "SIGTRAP", false},
		{syscall.SIGSEGV, "SIGSEGV", false},
		{syscall.SIGTERM, "SIGTERM", false},
		{syscall.SIGINT, "SIGINT", true},
		{syscall.SIGPIPE, "SIGPIPE", true},
		{syscall.Signal(63), "signal 63", false},
	} {
		got := termination(c.sig)
		want := Termination{Signal: int(c.sig), Name: c.name + " (" + c.sig.String() + ")", Requested: c.requested}
		if got != want {
			t.Errorf("termination(%d) = %+v, want %+v", int(c.sig), got, want)
		}
	}
	if status := signalStatus(syscall.SIGTERM); status != 143 {
		t.Errorf("signalStatus(SIGTERM) = %d, want 143", status)
	}
}

// groupAlive reports whether a process of the group is running.
func groupAlive(group int) bool {
	if runtime.GOOS != "linux" {
		// Darwin's kill finds nothing to signal in a group that is gone or
		// that holds only processes that have ended.
		return syscall.Kill(-group, 0) == nil
	}
	// Linux counts a process that has ended and was not collected: read
	// the states.
	entries, err := os.ReadDir("/proc")
	if err != nil {
		return false
	}
	for _, entry := range entries {
		if _, err := strconv.Atoi(entry.Name()); err != nil {
			continue
		}
		stat, err := os.ReadFile("/proc/" + entry.Name() + "/stat")
		if err != nil {
			continue
		}
		// After the command's name: the state, the parent, the group.
		fields := strings.Fields(string(stat[bytes.LastIndexByte(stat, ')')+1:]))
		if len(fields) < 3 || fields[0] == "Z" {
			continue
		}
		if member, err := strconv.Atoi(fields[2]); err == nil && member == group {
			return true
		}
	}
	return false
}

// groupOutlives reports whether a process of the group runs on after the
// group was killed and its leader collected. A process the kill reached
// takes a moment to be gone, and is given it; one the kill missed is still
// there afterwards.
func groupOutlives(group int) bool {
	for deadline := time.Now().Add(2 * time.Second); groupAlive(group); time.Sleep(5 * time.Millisecond) {
		if time.Now().After(deadline) {
			return true
		}
	}
	return false
}

// endGroup kills what is left of a group whose leader is gone. It signals
// only a group in which something is alive: its number is then its own.
func endGroup(group int) {
	for i := 0; i < 400 && groupAlive(group); i++ {
		_ = syscall.Kill(-group, syscall.SIGKILL)
		time.Sleep(5 * time.Millisecond)
	}
}

// moment is a short wait that differs from round to round, so that what
// follows finds a forking process at a different point of its loop.
func moment(round int) {
	time.Sleep(time.Duration(3+4*(round%7)) * time.Millisecond)
}

// startForker starts, through the package, a child that forks without
// pause, and returns it once it has begun and gone on for a moment.
func startForker(t *testing.T, round int) *exec.Cmd {
	t.Helper()
	cmd := self("child:forker")
	cmd.Stdout = nil
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := Start(cmd); err != nil {
		t.Fatal(err)
	}
	line, err := bufio.NewReader(stdout).ReadString('\n')
	if err != nil || !strings.HasPrefix(line, "forking ") {
		_ = Kill(cmd)
		t.Fatalf("the forking child did not begin: %q, %v", line, err)
	}
	moment(round)
	return cmd
}

// Kill leaves nothing of a child's process group alive, though the child
// was forking when it was killed. One signal to the group does not ensure
// that where a fork in flight escapes it, and the test first counts, by
// hand, how often one does not: its claim about Kill is then about a state
// that is known to have occurred, or known not to have.
func TestKillEndsAGroupThatForks(t *testing.T) {
	const rounds = 16
	escaped := 0
	for round := 0; round < rounds; round++ {
		cmd := startForker(t, round)
		group := cmd.Process.Pid
		_ = syscall.Kill(-group, syscall.SIGKILL)
		_ = Wait(cmd)
		if groupOutlives(group) {
			escaped++
			endGroup(group)
		}
	}
	t.Logf("one SIGKILL to the group of a forking child left a process alive in %d of %d rounds", escaped, rounds)
	if escaped != 0 && !forkEscapes {
		t.Errorf("a fork escaped a signal to its group in %d of %d rounds, on a system where the package expects none (forkEscapes)", escaped, rounds)
	}
	left := 0
	var last *exec.Cmd
	for round := 0; round < rounds; round++ {
		cmd := startForker(t, round)
		group := cmd.Process.Pid
		if err := Kill(cmd); err == nil {
			t.Error("Kill reports that the child ended on its own")
		}
		if groupOutlives(group) {
			left++
			endGroup(group)
		}
		last = cmd
	}
	if left != 0 {
		t.Errorf("Kill left a process of the group alive in %d of %d rounds", left, rounds)
	}
	if err := Kill(last); !errors.Is(err, errNotRunning) {
		t.Errorf("Kill of a child that was collected: %v, want %v", err, errNotRunning)
	}
	if err := Kill(exec.Command("true")); !errors.Is(err, errNotRunning) {
		t.Errorf("Kill of a command that was never started: %v, want %v", err, errNotRunning)
	}
	super.mu.Lock()
	recorded := len(super.children)
	super.mu.Unlock()
	if recorded != 0 {
		t.Errorf("%d children are still recorded after they were killed", recorded)
	}
}

// number reads the process id a role reported after word. The process is
// not put on the cleanup's list: these tests run many rounds, and a process
// id noted in the first is not this test's to signal after the last. What
// a round leaves is ended in the round, by its group, or leaves on its own
// after childLife.
func (r *running) number(word string) int {
	r.t.Helper()
	fields := r.line(word)
	if len(fields) != 2 {
		r.t.Fatalf("unreadable report %q", fields)
	}
	pid, err := strconv.Atoi(fields[1])
	if err != nil || pid <= 1 {
		r.t.Fatalf("unreadable report %q", fields)
	}
	return pid
}

// A signal to a command ends a child that it started and did not wait
// for, as `oak test` keeps its workers, with everything in the child's
// group, though the child was forking when it was ended. The child here
// ignores the signal, so it is the kill at the end of the grace period
// that finds it forking. The command is in its own code meanwhile, and is
// unwound at its next checkpoint.
func TestSignalEndsAnUnwaitedGroupThatForks(t *testing.T) {
	const rounds = 8
	left := 0
	for round := 0; round < rounds; round++ {
		r := startCommand(t, "unwaited")
		group := r.number("forking")
		moment(round)
		if err := syscall.Kill(r.cmd.Process.Pid, syscall.SIGTERM); err != nil {
			t.Fatal(err)
		}
		if status := r.exit(); status != 143 {
			t.Errorf("round %d: exit status %d, want 143", round, status)
		}
		if groupOutlives(group) {
			left++
			endGroup(group)
		}
		scratchGone(t, r)
		unwound(t, r)
	}
	if left != 0 {
		t.Errorf("a process of the child's group outlived the command in %d of %d rounds", left, rounds)
	}
}

// Checkpoint returns while nothing ends the process, and ends a command
// that a signal found in its own code: the command's deferred functions
// run, which they do not for a command that passes none (the busy one
// above).
func TestCheckpointUnwindsTheCommand(t *testing.T) {
	Checkpoint()
	r := startCommand(t, "checkpoint")
	r.line("busy")
	if err := syscall.Kill(r.cmd.Process.Pid, syscall.SIGINT); err != nil {
		t.Fatal(err)
	}
	if status := r.exit(); status != 130 {
		t.Errorf("exit status %d, want 130", status)
	}
	scratchGone(t, r)
	unwound(t, r)
}

// awaitEnd waits for a process to be gone.
func awaitEnd(t *testing.T, what string, pid int, limit time.Duration) {
	t.Helper()
	for deadline := time.Now().Add(limit); alive(pid); time.Sleep(20 * time.Millisecond) {
		if time.Now().After(deadline) {
			t.Fatalf("%s is still running after %s", what, limit)
		}
	}
}

// A process that gives its watchdog up is alive, and its children are its
// own: the watchdog, which reads the end of its pipe as it would for a
// process that was killed, leaves without killing them.
func TestWatchdogLeavesTheChildrenOfALivingProcess(t *testing.T) {
	r := startCommand(t, "abandon")
	child, _, _ := r.child()
	watchdog := r.number("watchdog")
	awaitEnd(t, "the watchdog", watchdog, watchdogOrphaned+childLife/3)
	if !alive(child) {
		t.Fatal("the watchdog killed the child of a process that is alive")
	}
	if _, err := io.WriteString(r.stdin, "now\n"); err != nil {
		t.Fatal(err)
	}
	if status := r.exit(); status != 0 {
		t.Errorf("exit status %d, want 0", status)
	}
	endWithin(t, time.Now(), time.Second, child)
}

// The watchdog of a killed process leaves nothing of a child's group
// alive, though the child was forking when the watchdog killed it.
func TestWatchdogEndsAGroupThatForks(t *testing.T) {
	const rounds = 6
	left := 0
	for round := 0; round < rounds; round++ {
		r := startCommand(t, "killedforker")
		group := r.number("forking")
		watchdog := r.number("watchdog")
		moment(round)
		if err := r.cmd.Process.Kill(); err != nil {
			t.Fatal(err)
		}
		if status := r.exit(); status != -1 {
			t.Errorf("round %d: exit status %d, want a death by signal", round, status)
		}
		// The watchdog leaves when it has killed what was recorded.
		awaitEnd(t, "the watchdog", watchdog, childLife/3)
		if groupOutlives(group) {
			left++
			endGroup(group)
		}
	}
	if left != 0 {
		t.Errorf("a process of the child's group outlived the watchdog in %d of %d rounds", left, rounds)
	}
}
