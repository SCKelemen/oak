//go:build unix

package childproc

import (
	"bufio"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"time"
)

// endSignals are the signals HandleSignals takes over: the interrupt key,
// the request to terminate, and the loss of the terminal. A child in its
// own session gets none of them from the terminal, so SIGHUP is handled
// here for it, not left to its default.
var endSignals = []os.Signal{syscall.SIGINT, syscall.SIGTERM, syscall.SIGHUP}

// endSignal is what Exit sends the children first.
var endSignal os.Signal = syscall.SIGTERM

// signalStatus is the exit status for a process a signal ended, as a shell
// reports it: 128 plus the signal's number, 130 for SIGINT and 143 for
// SIGTERM.
func signalStatus(sig os.Signal) int {
	if number, ok := sig.(syscall.Signal); ok {
		return 128 + int(number)
	}
	return 1
}

// ownGroup arranges for cmd to start in a session of its own and reports
// whether it will lead a process group. A new session is a new process
// group that has no controlling terminal: the terminal's signals and job
// control (a stop on output under `stty tostop`) do not reach it, yet the
// descriptors it inherits are still the terminal's, so a compiler keeps
// its colors. Attributes the caller set are left as they are.
func ownGroup(cmd *exec.Cmd) bool {
	if cmd.SysProcAttr == nil {
		cmd.SysProcAttr = &syscall.SysProcAttr{Setsid: true}
		return true
	}
	return cmd.SysProcAttr.Setsid || (cmd.SysProcAttr.Setpgid && cmd.SysProcAttr.Pgid == 0)
}

// signal sends sig to the child: to its whole process group when it leads
// one, else to the process alone.
func (c *child) signal(sig os.Signal) {
	if number, ok := sig.(syscall.Signal); ok && c.group && c.pid > 1 {
		// The group outlives its leader while a member runs, so this
		// reaches what the child started even after the child is gone.
		_ = syscall.Kill(-c.pid, number)
		return
	}
	// Process.Signal knows when the process was already collected.
	_ = c.cmd.Process.Signal(sig)
}

// endedBy reports the signal that ended the command whose Wait returned
// err.
func endedBy(err error) (syscall.Signal, bool) {
	var exit *exec.ExitError
	if errors.As(err, &exit) {
		if status, ok := exit.Sys().(syscall.WaitStatus); ok && status.Signaled() {
			return status.Signal(), true
		}
	}
	return 0, false
}

// signalNames spells the signals POSIX names on every system, for the
// line `oak run` prints; the standard library has their descriptions
// only.
var signalNames = map[syscall.Signal]string{
	syscall.SIGABRT: "SIGABRT",
	syscall.SIGALRM: "SIGALRM",
	syscall.SIGBUS:  "SIGBUS",
	syscall.SIGFPE:  "SIGFPE",
	syscall.SIGHUP:  "SIGHUP",
	syscall.SIGILL:  "SIGILL",
	syscall.SIGINT:  "SIGINT",
	syscall.SIGKILL: "SIGKILL",
	syscall.SIGPIPE: "SIGPIPE",
	syscall.SIGQUIT: "SIGQUIT",
	syscall.SIGSEGV: "SIGSEGV",
	syscall.SIGTERM: "SIGTERM",
	syscall.SIGTRAP: "SIGTRAP",
	syscall.SIGUSR1: "SIGUSR1",
	syscall.SIGUSR2: "SIGUSR2",
}

// termination describes sig for Signaled.
func termination(sig syscall.Signal) Termination {
	name, known := signalNames[sig]
	if !known {
		name = fmt.Sprintf("signal %d", int(sig))
	}
	return Termination{
		Signal:    int(sig),
		Name:      fmt.Sprintf("%s (%s)", name, sig),
		Requested: sig == syscall.SIGINT || sig == syscall.SIGPIPE,
	}
}

// The watchdog.
//
// A process cannot act on its own SIGKILL, and Darwin has no way to ask
// the kernel to signal a child when its parent dies (Linux has
// PR_SET_PDEATHSIG, for direct children only). So the children are handed
// to a second process that outlives this one: a copy of this executable,
// started with watchdogArg, in a session of its own, with no standard
// streams and the read end of a pipe as descriptor 3. Only this process
// holds the write end. It writes one line per event,
//
//	+ <pid> <process group>   a child started
//	- <pid>                   a child was collected
//
// and when it is gone, however it went, the pipe ends and the watchdog
// kills the children still recorded: the process group of a child that
// leads one, else the process alone, and that only while it is still in
// the group it was started in. Then the watchdog exits. On a normal exit
// nothing is recorded and it kills nothing.
//
// The watchdog costs a second start of this executable, so it is started
// only once a child has run for watchdogDelay: a compiler that hits the
// build cache or a program that prints and returns never pays for it.

// watchdogArg is the first argument of a watchdog process; the second is
// the process it serves, for whoever reads a process listing.
const watchdogArg = "--ends-children-of"

var (
	// watchdogDelay is how long a child runs before the watchdog starts.
	watchdogDelay = 250 * time.Millisecond
	// watchdogWrite bounds one write to the pipe, in case the watchdog
	// was stopped and the pipe has filled.
	watchdogWrite = time.Second
)

type watchdog struct {
	pipe   *os.File    // the write end; nil until the watchdog runs
	pid    int         // the watchdog process, once it runs
	timer  *time.Timer // set while a start is pending
	failed bool        // the watchdog could not be started, or died
}

// started tells the watchdog about a new child, or schedules its start.
// The caller holds s.mu.
func (w *watchdog) started(s *supervisor, c *child) {
	if w.pipe != nil {
		w.write(c.record())
		return
	}
	if w.failed || w.timer != nil {
		return
	}
	w.timer = time.AfterFunc(watchdogDelay, func() { w.due(s) })
}

// due starts the watchdog if a child is running watchdogDelay after one
// started, and hands it the children that are.
func (w *watchdog) due(s *supervisor) {
	s.mu.Lock()
	defer s.mu.Unlock()
	w.timer = nil
	if w.pipe != nil || len(s.children) == 0 || s.isEnding() {
		return
	}
	w.launch()
	for _, running := range s.children {
		w.write(running.record())
	}
}

// collected tells the watchdog a child is gone. The caller holds s.mu.
func (w *watchdog) collected(c *child) {
	w.write(fmt.Sprintf("- %d\n", c.pid))
}

// record is the line that hands the child to the watchdog.
func (c *child) record() string {
	group := c.pid
	if !c.group {
		group = syscall.Getpgrp()
	}
	return fmt.Sprintf("+ %d %d\n", c.pid, group)
}

func (w *watchdog) write(line string) {
	if w.pipe == nil {
		return
	}
	_ = w.pipe.SetWriteDeadline(time.Now().Add(watchdogWrite))
	if _, err := w.pipe.WriteString(line); err != nil {
		// The watchdog is gone or stuck: carry on without one.
		_ = w.pipe.Close()
		w.pipe, w.failed = nil, true
	}
}

// launch starts the watchdog process. A failure is not reported: the
// command works without a watchdog, and only loses the guarantee for a
// death it cannot act on.
func (w *watchdog) launch() {
	w.failed = true
	executable, err := os.Executable()
	if err != nil {
		return
	}
	read, write, err := os.Pipe()
	if err != nil {
		return
	}
	defer read.Close()
	cmd := exec.Command(executable, watchdogArg, strconv.Itoa(os.Getpid()))
	if runtime.GOOS == "linux" {
		// The running image, even if the file was replaced since.
		if _, err := os.Stat("/proc/self/exe"); err == nil {
			cmd.Path = "/proc/self/exe"
		}
	}
	cmd.Dir = "/"
	cmd.ExtraFiles = []*os.File{read}
	cmd.SysProcAttr = &syscall.SysProcAttr{Setsid: true}
	if err := cmd.Start(); err != nil {
		_ = write.Close()
		return
	}
	go func() { _ = cmd.Wait() }()
	w.pipe, w.pid, w.failed = write, cmd.Process.Pid, false
}

// init turns a process started with watchdogArg into the watchdog, before
// any command line is read. It lives here, not in a main function, so that
// every executable that can start a child through this package can also be
// its watchdog: the oak command, and the test binaries of the packages
// that call it.
func init() {
	if len(os.Args) == 3 && os.Args[1] == watchdogArg {
		watch()
	}
}

// watch is the watchdog's whole life. It returns only when descriptor 3
// is not a pipe, which means the process was not started by launch and
// its arguments are someone's to reject.
func watch() {
	// Asked of the descriptor itself: a File made for a descriptor that
	// turned out to be someone else's would close it when collected.
	var status syscall.Stat_t
	if err := syscall.Fstat(3, &status); err != nil || status.Mode&syscall.S_IFMT != syscall.S_IFIFO {
		return
	}
	pipe := os.NewFile(3, "children")
	recorded := map[int]int{} // process to the process group it started in
	lines := bufio.NewScanner(pipe)
	for lines.Scan() {
		fields := strings.Fields(lines.Text())
		if len(fields) < 2 {
			continue
		}
		pid, err := strconv.Atoi(fields[1])
		if err != nil || pid <= 1 {
			continue
		}
		switch {
		case fields[0] == "+" && len(fields) == 3:
			if group, err := strconv.Atoi(fields[2]); err == nil && group > 1 {
				recorded[pid] = group
			}
		case fields[0] == "-":
			delete(recorded, pid)
		}
	}
	if lines.Err() != nil {
		// Not the end of the pipe: the process may be alive, and its
		// children are not this one's to kill on a guess.
		os.Exit(1)
	}
	for pid, group := range recorded {
		if group == pid {
			_ = syscall.Kill(-pid, syscall.SIGKILL)
		} else if current, err := syscall.Getpgid(pid); err == nil && current == group {
			_ = syscall.Kill(pid, syscall.SIGKILL)
		}
	}
	os.Exit(0)
}
