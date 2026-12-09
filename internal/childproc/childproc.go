// Package childproc starts the programs the oak command runs for a user
// (the C compiler, the program of `oak run`, the prover's solver, the test
// program of `oak test` and its workers) so that none of them outlives the
// command, and holds the rule for how the command ends when it is signaled
// (docs/spec/115-tooling.md section 1, "Signals"):
//
//   - A command that calls HandleSignals ends on SIGINT, SIGTERM or SIGHUP,
//     whatever it is doing. Every child started through this package is
//     sent the signal, then killed if it is still there after a short
//     grace period (a second signal skips it). The command's goroutine is
//     unwound from its next call into this package, so its deferred
//     functions run. The scratch files the package recorded are removed.
//     The process exits with 128 plus the signal's number, the status a
//     shell reports for a command the signal killed.
//   - A signal the process was started ignoring stays ignored
//     (StartedIgnoring): a shell without job control starts a command of
//     the background ignoring SIGINT, and nohup starts its command ignoring
//     SIGHUP. Such a signal is not among the ones HandleSignals takes.
//   - Exit ends the process the same way with a status of the caller's
//     choosing, for a time limit.
//   - Children also end when the process dies in a way it cannot act on
//     (SIGKILL, a crash): a watchdog process holds one end of a pipe, and
//     the end of that pipe is its order to kill what is still recorded
//     (childproc_unix.go).
//
// A command that is busy in its own code when the signal comes makes no
// call into this package to be unwound from, and the process does not wait
// for it beyond unwindDelay. What such a command would have removed in a
// deferred function is removed only if the package recorded it; anything
// a command creates and must not leave behind is therefore made by the
// package, which records it in the same step (MkdirScratch, CreateScratch,
// MakeScratch), and the deferred call is the returned function. Such a
// command runs on while the process ends, so the package makes nothing
// once the end has begun: a path made then would be recorded behind the
// sweep, or not at all, and would stay.
//
// Run, Output, Start and Wait are for the programs oak runs on its own
// behalf. Each gets a session of its own, so that a signal to the group
// reaches whatever the program started in turn (a compiler driver's
// subprocesses, a wrapper script's commands), and so that it shares neither
// the terminal's signals nor its job control with oak. RunForeground is for
// the user's program: it stays in oak's process group and keeps the
// terminal, and only the program itself is signaled.
//
// A child that is started and left running while the command does other
// work (a test worker, which is handed one case after another) is not
// waited for until the command is done with it, and then it is ended with
// Kill. Such a child is the package's to collect when the process ends;
// where a signal to a process group can miss a process that is being
// forked, it is collected only once nothing of its group is alive (settle,
// childproc_unix.go). The goroutines that worked with it are ended from
// their next call into this package without a result, so a command that
// takes up what other goroutines did for it passes a Checkpoint first.
//
// The package keeps its state for the process, not for a command: a
// command line has one set of children, and the code that starts them
// (compileC, the solver) is reached without a context.
package childproc

import (
	"bytes"
	"errors"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"runtime"
	"sync"
	"time"
)

// The delays are variables for the tests' sake.
var (
	// killDelay is how long the children have to end once they have been
	// signaled, before they are killed. It keeps the whole exit under a
	// second while giving a C compiler time to remove its own temporary
	// files.
	killDelay = 500 * time.Millisecond
	// reapDelay bounds the wait for killed children to be collected. It
	// is only reached when a child's output is held open by something
	// that escaped the kill.
	reapDelay = time.Second
	// unwindDelay is how long the process waits, once the children are
	// gone, for the command to return or be unwound, so that its deferred
	// functions have run before the exit. A command that is busy in its
	// own code does neither, and the exit does not wait for it longer.
	unwindDelay = 250 * time.Millisecond
	// settleDelay is how long RunForeground waits, after the program died
	// of a signal this process handles too, for that signal to arrive
	// here: a signal to the whole foreground process group (Ctrl-C)
	// reaches both, in either order.
	settleDelay = 100 * time.Millisecond
	// settleLimit bounds the wait for a process group to be empty before
	// its leader is collected (settle). It is only reached by a process
	// that a kill does not end.
	settleLimit = 2 * time.Second
	// removeAll removes a scratch path.
	removeAll = os.RemoveAll
)

// sweepPasses is how many times the sweep removes a path whose removal
// fails. A command that is busy in its own code runs on while the process
// ends, and may write a file by name into a recorded directory while the
// directory is removed: a write that lands after the directory's entries
// were removed, and before the directory is, makes that removal fail on a
// directory that is not empty. The next pass removes what was written. The
// number bounds a path that cannot be removed at all, and a command that
// keeps writing.
const sweepPasses = 4

// ignoredAtStart holds the signals of endSignals that the process was
// started ignoring. It is read here, while the package is initialized,
// and nowhere else: os/signal reports a signal as ignored only until
// something notes it, since Notify installs a handler and the signal is
// then taken, and the command-line library notes SIGINT and SIGTERM for
// every command before the command runs.
//
// The runtime leaves two signals ignored that a program was started
// ignoring, SIGHUP and SIGINT, and those are the two this can hold. It
// takes SIGTERM whatever the process was started with, and nothing tells
// a program that it was to ignore that one.
var ignoredAtStart = func() map[os.Signal]bool {
	ignored := map[os.Signal]bool{}
	// The runtime gives js/wasm and wasip1 an empty signal table
	// (_NSIG = 0), so os/signal.Ignored panics there. Neither target has
	// inherited signal dispositions to preserve.
	if runtime.GOOS == "js" || runtime.GOOS == "wasip1" {
		return ignored
	}
	for _, sig := range endSignals {
		if signal.Ignored(sig) {
			ignored[sig] = true
		}
	}
	return ignored
}()

// StartedIgnoring reports whether the process was started ignoring sig,
// one of the signals a command ends on (docs/spec/115-tooling.md section
// 1, "A signal the command was started ignoring"). Such a signal stays
// ignored for the life of the process:
// nothing of oak notes it, so nothing acts on it, the programs the
// process starts are started ignoring it as well, and none is sent it.
// HandleSignals and the session ask here which signals to take, and the
// command's entry point asks before it hands the process to the
// command-line library, whose own entry point would note SIGINT.
func StartedIgnoring(sig os.Signal) bool {
	return ignoredAtStart[sig]
}

// child is one running program.
type child struct {
	cmd *exec.Cmd
	pid int
	// group is set when the child leads a process group of its own, which
	// is then signaled as a whole.
	group bool
	// waiting is set once a goroutine is in cmd.Wait for the child: the
	// caller's, or end's for a child nobody was waiting for.
	waiting bool
}

// supervisor is the process's record of its children, its scratch files,
// and the commands that asked for signals to end them.
type supervisor struct {
	mu       sync.Mutex
	children map[*exec.Cmd]*child
	scratch  map[string]int // path to the number of times it was recorded
	commands int            // HandleSignals calls whose command has not returned
	// ending is closed, under mu, when the process starts to end: from
	// then on no child starts, a caller of this package is unwound, and
	// the process exits from end.
	ending chan struct{}
	// collected receives after a child was collected, returned after a
	// command returned while the process was ending.
	collected chan struct{}
	returned  chan struct{}
	// hurry is closed by a second signal.
	hurry     chan struct{}
	hurryOnce sync.Once
	// killing is closed when end starts to kill the children its signal
	// did not end.
	killing chan struct{}
	handle  sync.Once
	handled []os.Signal
	watch   watchdog
}

var super = &supervisor{
	children:  map[*exec.Cmd]*child{},
	scratch:   map[string]int{},
	ending:    make(chan struct{}),
	collected: make(chan struct{}, 1),
	returned:  make(chan struct{}, 1),
	hurry:     make(chan struct{}),
	killing:   make(chan struct{}),
}

// lock takes mu for a call into the package from a command, or for a
// child that was collected. The process's own end takes mu without it.
func (s *supervisor) lock() {
	testPoint(PointLocking, "")
	s.mu.Lock()
}

// isEnding reports whether the process has started to end. The caller
// holds mu.
func (s *supervisor) isEnding() bool {
	select {
	case <-s.ending:
		return true
	default:
		return false
	}
}

// unwind ends the calling goroutine once the process is ending: its
// deferred functions run, which is the cleanup its callers arranged, and
// nothing after the call does, which would be a report of the death that
// end caused or the start of the next child. The process exits from end.
func unwind() {
	runtime.Goexit()
}

// start starts cmd and records it. A foreground child stays in this
// process's group; any other gets its own (ownGroup).
func (s *supervisor) start(cmd *exec.Cmd, foreground bool) error {
	s.lock()
	if s.isEnding() {
		s.mu.Unlock()
		unwind()
	}
	defer s.mu.Unlock()
	group := !foreground && ownGroup(cmd)
	if err := cmd.Start(); err != nil {
		return err
	}
	c := &child{cmd: cmd, pid: cmd.Process.Pid, group: group}
	s.children[cmd] = c
	s.watch.started(s, c)
	return nil
}

// wait collects cmd for its caller, as cmd.Wait does. Once the process is
// ending it does not return; the caller is unwound.
func (s *supervisor) wait(cmd *exec.Cmd, foreground bool) error {
	s.lock()
	if c := s.children[cmd]; c != nil {
		if c.waiting && s.isEnding() {
			// end is collecting this child itself.
			s.mu.Unlock()
			unwind()
		}
		c.waiting = true
	}
	s.mu.Unlock()
	err := cmd.Wait()
	if sig, ok := endedBy(err); ok && foreground && s.handles(sig) {
		// The program died of a signal this process handles. If the signal
		// went to the whole process group it is on its way here too, and
		// then the process ends as interrupted instead of reporting the
		// program's death as the program's own.
		timer := time.NewTimer(settleDelay)
		select {
		case <-s.ending:
		case <-timer.C:
		}
		timer.Stop()
	}
	if s.forget(cmd) {
		unwind()
	}
	return err
}

// kill ends cmd at once, with its process group when it leads one, and
// collects it in wait's place. Once the process is ending it does not
// return; the caller is unwound.
func (s *supervisor) kill(cmd *exec.Cmd) error {
	s.lock()
	c := s.children[cmd]
	if c == nil || c.waiting {
		// Collected, or being collected: by end, which is ending the
		// process, or by a caller of Wait, whose child it then is.
		ending := s.isEnding()
		s.mu.Unlock()
		if ending {
			unwind()
		}
		return errNotRunning
	}
	c.waiting = true
	s.mu.Unlock()
	// The child is collected below and nowhere else, so its process id,
	// which is its group's number, is still its own.
	c.signal(os.Kill)
	c.settle(killed, settleLimit)
	err := cmd.Wait()
	if s.forget(cmd) {
		unwind()
	}
	return err
}

// errNotRunning is Kill's answer for a child that is waited for elsewhere
// or was collected.
var errNotRunning = errors.New("childproc: the child is waited for or was collected")

// killed is a closed channel: for settle, the grace period is over.
var killed = func() chan struct{} {
	c := make(chan struct{})
	close(c)
	return c
}()

// forget drops the record of cmd once it has been collected, and reports
// whether the process is ending.
func (s *supervisor) forget(cmd *exec.Cmd) (ending bool) {
	s.lock()
	if c, ok := s.children[cmd]; ok {
		delete(s.children, cmd)
		s.watch.collected(c)
	}
	ending = s.isEnding()
	s.mu.Unlock()
	select {
	case s.collected <- struct{}{}:
	default:
	}
	return ending
}

// end ends the process: the children are sent sig, and killed if they are
// still there after killDelay or as soon as a second signal arrives; the
// commands get unwindDelay to return or be unwound; the scratch files are
// removed; the process exits with code. It does not return, and only the
// first call acts. From the moment ending is closed no scratch path is
// made (makeScratch).
func (s *supervisor) end(sig os.Signal, code int) {
	s.mu.Lock()
	if s.isEnding() {
		s.mu.Unlock()
		select {}
	}
	close(s.ending)
	for _, c := range s.children {
		c.signal(sig)
		if !c.waiting {
			// Its caller is busy elsewhere (reading its output, say, or
			// handing it work), and would not see it end: collect it here,
			// once nothing of its process group is left.
			c.waiting = true
			go func(c *child) {
				c.settle(s.killing, settleLimit)
				_ = c.cmd.Wait()
				s.forget(c.cmd)
			}(c)
		}
	}
	s.mu.Unlock()
	gone := func() int { return len(s.children) }
	if !s.await(gone, s.collected, killDelay, s.hurry) {
		close(s.killing)
		s.mu.Lock()
		for _, c := range s.children {
			c.signal(os.Kill)
		}
		s.mu.Unlock()
		s.await(gone, s.collected, reapDelay, nil)
	}
	s.await(func() int { return s.commands }, s.returned, unwindDelay, nil)
	// mu stays held to the exit, so nothing is made or recorded behind the
	// sweep.
	s.mu.Lock()
	for path := range s.scratch {
		for pass := 0; pass < sweepPasses; pass++ {
			if removeAll(path) == nil {
				break
			}
		}
	}
	testPoint(PointSwept, "")
	os.Exit(code)
}

// await waits until left, read under mu, is zero, looking again whenever
// changed receives. It reports whether that happened within the limit and
// before hurry was closed.
func (s *supervisor) await(left func() int, changed <-chan struct{}, limit time.Duration, hurry <-chan struct{}) bool {
	timer := time.NewTimer(limit)
	defer timer.Stop()
	for {
		s.mu.Lock()
		n := left()
		s.mu.Unlock()
		if n <= 0 {
			return true
		}
		select {
		case <-changed:
		case <-hurry:
			return false
		case <-timer.C:
			return false
		}
	}
}

// HandleSignals makes SIGINT, SIGTERM and SIGHUP end the process as the
// package comment describes, from the moment it is called and whatever
// the caller goes on to do. A command calls it before its work when it
// starts programs and can be abandoned at any point (`oak build`, `oak
// run`, `oak install` and `oak prove` do) and defers the function it
// returns, which tells the package that the command has returned or been
// unwound:
//
//	defer childproc.HandleSignals()()
//
// That is the command's first deferred call, so that it runs last: while
// the process is ending the function does not return, and nothing deferred
// before it would run.
//
// A signal the process was started ignoring (SIGINT in the background of
// a shell, SIGHUP under nohup) stays ignored: it is not among the ones
// this takes (StartedIgnoring).
func HandleSignals() (returned func()) {
	s := super
	s.handle.Do(func() {
		var handled []os.Signal
		for _, sig := range endSignals {
			if !StartedIgnoring(sig) {
				handled = append(handled, sig)
			}
		}
		if len(handled) == 0 {
			return
		}
		s.mu.Lock()
		s.handled = handled
		s.mu.Unlock()
		received := make(chan os.Signal, 4)
		signal.Notify(received, handled...)
		go func() {
			sig := <-received
			go s.end(sig, signalStatus(sig))
			for range received {
				s.hurryOnce.Do(func() { close(s.hurry) })
			}
		}()
	})
	s.mu.Lock()
	s.commands++
	s.mu.Unlock()
	var once sync.Once
	return func() { once.Do(s.commandReturned) }
}

// commandReturned records that a command has returned or been unwound.
// While the process is ending it does not return either: the command's
// deferred functions have run, and the exit is end's.
func (s *supervisor) commandReturned() {
	s.lock()
	s.commands--
	ending := s.isEnding()
	s.mu.Unlock()
	if !ending {
		return
	}
	select {
	case s.returned <- struct{}{}:
	default:
	}
	select {}
}

// handles reports whether HandleSignals took over sig.
func (s *supervisor) handles(sig os.Signal) bool {
	s.lock()
	defer s.mu.Unlock()
	for _, handled := range s.handled {
		if handled == sig {
			return true
		}
	}
	return false
}

// Exit ends the process with status code as a signal would: the children
// are asked to end and then killed, the command is unwound, the scratch
// files are removed. It does not return.
func Exit(code int) {
	super.end(endSignal, code)
}

// MkdirScratch makes a new directory for this process's own use, as
// os.MkdirTemp(dir, pattern) does, records it, and returns its path with
// the function that removes it, for the caller to defer:
//
//	work, remove, err := childproc.MkdirScratch("", "oak-build-")
//	...
//	defer remove()
//
// A path still recorded when the process ends on a signal or through Exit
// is removed then, whether or not the deferred call got to run. The
// making and the record are one step: no signal and no limit ends the
// process between the two. Once the process is ending nothing is made:
// MkdirScratch, CreateScratch and MakeScratch do not return, and the
// calling goroutine is ended as it is in Start, after its deferred
// functions have run.
func MkdirScratch(dir, pattern string) (path string, remove func(), err error) {
	return super.makeScratch(pattern, func() (string, error) { return os.MkdirTemp(dir, pattern) })
}

// CompilerEnv returns the environment for a C compiler whose temporary
// files belong to dir, a directory the caller recorded as scratch: TMPDIR
// names a private subdirectory of it, made here. A compiler leaves
// temporary files when it is killed — GCC's linker-plugin resolution files
// among them — and can leave them after a normal exit; they go with dir
// rather than stay in the command's temporary directory. TMPDIR is not
// part of a compiler's cache identity (toolchain/environment.go), so this
// changes nothing a build reuses.
func CompilerEnv(dir string) ([]string, error) {
	tmp := filepath.Join(dir, "tmp")
	if err := os.Mkdir(tmp, 0o700); err != nil {
		return nil, err
	}
	return append(os.Environ(), "TMPDIR="+tmp), nil
}

// CreateScratch makes a new file for this process's own use, as
// os.CreateTemp(dir, pattern) does, records it as MkdirScratch records a
// directory, and returns the open file with the function that removes it.
// Closing the file is the caller's.
func CreateScratch(dir, pattern string) (file *os.File, remove func(), err error) {
	_, remove, err = super.makeScratch(pattern, func() (string, error) {
		created, err := os.CreateTemp(dir, pattern)
		if err != nil {
			return "", err
		}
		file = created
		return created.Name(), nil
	})
	if err != nil {
		return nil, nil, err
	}
	return file, remove, nil
}

// MakeScratch is for a file or a directory that neither os.MkdirTemp nor
// os.CreateTemp makes as the caller needs it: create makes it and returns
// its path, which is recorded as MkdirScratch records a directory. pattern
// says how create names what it makes, as the pattern of MkdirScratch
// does. create runs with the supervisor's lock held: it makes the path and
// calls nothing of this package.
func MakeScratch(pattern string, create func() (path string, err error)) (path string, remove func(), err error) {
	return super.makeScratch(pattern, create)
}

// makeScratch makes a path with create and records it, as one step: mu is
// held from before the path is made until it is recorded, and end takes mu
// to begin and holds it from its sweep to the exit. So a path is made
// either before the process began to end, and is then recorded and goes
// with the sweep, or not at all: the caller is unwound where the process
// has begun to end, as it is in Start, and waits for mu, which is not
// given up again, where the sweep has begun.
func (s *supervisor) makeScratch(pattern string, create func() (string, error)) (string, func(), error) {
	testPoint(PointMaking, pattern)
	s.lock()
	if s.isEnding() {
		s.mu.Unlock()
		unwind()
	}
	path, err := create()
	if err != nil {
		s.mu.Unlock()
		testPoint(PointUnmade, pattern)
		return "", nil, err
	}
	s.scratch[path]++
	s.mu.Unlock()
	testPoint(PointMade, path)
	return path, s.remover(path), nil
}

// remover is the function that removes a recorded path and forgets it.
// The path is removed first and forgotten after: while the removal is
// under way the path is still recorded, so a sweep that begins meanwhile
// removes it as well, and what the two removals leave each other they
// take. Once the sweep has begun the function does not return.
func (s *supervisor) remover(path string) func() {
	return func() {
		_ = removeAll(path)
		s.lock()
		if s.scratch[path]--; s.scratch[path] <= 0 {
			delete(s.scratch, path)
		}
		s.mu.Unlock()
	}
}

// The points of TestPoint.
const (
	// PointMaking is where a scratch path is about to be made; it comes
	// with the pattern of the path's name.
	PointMaking = "making"
	// PointMade is where a scratch path has been made; it comes with the
	// path.
	PointMade = "made"
	// PointUnmade is where a scratch path could not be made; it comes
	// with the pattern.
	PointUnmade = "unmade"
	// PointLocking is where a command's call into this package is about
	// to take the supervisor's lock.
	PointLocking = "locking"
	// PointSwept is where the process, ending, has removed the scratch
	// paths it had recorded and is about to exit.
	PointSwept = "swept"
)

// TestPoint is nil in the oak command: no file of the tree but a test
// sets it (the root package's TestNoCommandSetsATestPoint). The tests of
// the commands set it in the test binary that stands in for oak, before
// the command runs, and are then told when the command or the process
// reaches one of the points above: a test holds a command there, where
// nothing outside the process could (the root package's
// scratch_window_cli_test.go). It is called without the supervisor's
// lock, but at PointSwept, where the lock is held to the exit.
var TestPoint func(point, path string)

// testPoint tells a test that set TestPoint where the process is.
func testPoint(point, path string) {
	if TestPoint != nil {
		TestPoint(point, path)
	}
}

// Scratch records path, a file or a directory tree that exists and that
// this process made for its own use, and returns the function that removes
// it, for the caller to defer. A path still recorded when the process ends
// on a signal or through Exit is removed then, whether or not the deferred
// call got to run.
//
// A path that is yet to be made is not made and then recorded with
// Scratch: between the two steps the process can end, and the path stays.
// MkdirScratch, CreateScratch and MakeScratch make it and record it at
// once. A path recorded more than once stays recorded until each record's
// function has run, and goes with the sweep whatever the count.
func Scratch(path string) (remove func()) {
	s := super
	// The caller made the path, and it is not recorded yet.
	testPoint(PointMade, path)
	s.lock()
	s.scratch[path]++
	s.mu.Unlock()
	return s.remover(path)
}

// Start starts cmd, as cmd.Start does, in a session of its own, and
// records it as a child of this process. The caller collects it with
// Wait or Kill, not cmd.Wait, which would leave the record behind.
//
// A cmd whose SysProcAttr the caller set is started as it is; it is
// signaled as a group only if those attributes make it the leader of one.
//
// Start, Wait, Kill, Run, Output, RunForeground and Checkpoint do not
// return once the process is ending: the calling goroutine is ended there,
// after its deferred functions have run.
func Start(cmd *exec.Cmd) error {
	return super.start(cmd, false)
}

// Wait waits for a cmd started with Start, as cmd.Wait does.
func Wait(cmd *exec.Cmd) error {
	return super.wait(cmd, false)
}

// Kill ends a child started with Start at once, together with whatever is
// in its process group when it leads one, and collects it: the caller calls
// Kill in Wait's place when it is done with a child that would run on. The
// result is cmd.Wait's. A child that another goroutine waits for, or one
// that was collected, is left alone, and Kill reports an error.
//
// Where a signal to a process group can miss a process that is being
// forked (settle), the group is killed until no process of it is alive,
// before its leader is collected.
func Kill(cmd *exec.Cmd) error {
	return super.kill(cmd)
}

// Checkpoint returns while the process runs on. Once the process is ending
// it does not return: the calling goroutine is ended as it is in Start,
// after its deferred functions have run.
//
// A command passes a checkpoint where it takes up the work of goroutines
// that called into this package for it: they were ended there without a
// result, and what they left behind is not one.
func Checkpoint() {
	s := super
	s.lock()
	ending := s.isEnding()
	s.mu.Unlock()
	if ending {
		unwind()
	}
}

// Run starts cmd with Start and waits for it, as cmd.Run does.
func Run(cmd *exec.Cmd) error {
	if err := Start(cmd); err != nil {
		return err
	}
	return Wait(cmd)
}

// Output runs cmd with Run and returns its standard output, as cmd.Output
// does. Unlike cmd.Output it does not keep standard error for the caller:
// a cmd with no Stderr discards it.
func Output(cmd *exec.Cmd) ([]byte, error) {
	if cmd.Stdout != nil {
		return nil, errors.New("childproc: Stdout already set")
	}
	var stdout bytes.Buffer
	cmd.Stdout = &stdout
	err := Run(cmd)
	return stdout.Bytes(), err
}

// CombinedOutput runs cmd with Run and returns its standard output and its
// standard error together, as cmd.CombinedOutput does.
func CombinedOutput(cmd *exec.Cmd) ([]byte, error) {
	if cmd.Stdout != nil {
		return nil, errors.New("childproc: Stdout already set")
	}
	if cmd.Stderr != nil {
		return nil, errors.New("childproc: Stderr already set")
	}
	var output bytes.Buffer
	cmd.Stdout, cmd.Stderr = &output, &output
	err := Run(cmd)
	return output.Bytes(), err
}

// RunForeground runs the user's program: cmd is started in this process's
// own process group, so that it keeps the terminal oak was given and a
// Ctrl-C or Ctrl-Z there reaches it as it reaches oak, and it is waited
// for. When the process ends on a signal, that signal is passed on to the
// program alone; what the program started is the program's to end.
func RunForeground(cmd *exec.Cmd) error {
	if err := super.start(cmd, true); err != nil {
		return err
	}
	return super.wait(cmd, true)
}

// A Termination describes the signal that ended a command.
type Termination struct {
	// Signal is the signal's number: a shell reports the command's status
	// as 128 plus it.
	Signal int
	// Name is the signal's name with the system's description, as in
	// "SIGTRAP (trace/BPT trap)".
	Name string
	// Requested is set for SIGINT and SIGPIPE, which end a command on its
	// user's own request (Ctrl-C, a pipeline's reader that went away): a
	// shell reports every death by signal but these two.
	Requested bool
}

// Signaled reports whether a signal ended the command whose Run, Wait or
// RunForeground returned err, and which.
func Signaled(err error) (Termination, bool) {
	sig, ok := endedBy(err)
	if !ok {
		return Termination{}, false
	}
	return termination(sig), true
}
