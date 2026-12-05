//go:build darwin || linux

package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/internal/stats"
)

// A SIGINT or a SIGHUP the command was started ignoring stays ignored
// (docs/spec/115-tooling.md section 1, "A signal the command was started
// ignoring").
//
// Found on 2026-12-04 beside the rows of the programs a command starts: a
// command that was started ignoring SIGINT ended on SIGINT. A shell
// without job control starts a command of the background that way, so
// that the interrupt key of the terminal ends what is in the foreground
// and nothing else; an `oak build` that a script had put in the
// background was ended by that key. The command-line library notes SIGINT
// and SIGTERM for every command before the command runs, and a signal
// that is noted is no longer ignored. What the process was started
// ignoring is now read before anything notes a signal
// (childproc.StartedIgnoring), and a process that was started ignoring
// SIGINT does not enter through the library's entry point (main.go).
//
// The table is every command of oak that can be held, started with each of
// SIGINT, SIGTERM, SIGHUP and SIGQUIT ignored and with each at its
// default, for the command alone (signal_dispositions_test.go), and sent
// that signal while it waits: for a program it started, which is a
// stand-in that waits until the row lets it go; for what it has printed to
// be read; or for its input. A row waits for no moment. A command that is
// to end on the signal is waited for; one that is to go on is looked at
// when the stand-in's life after the signal is over, and then let go, and
// its exit status is the one it has without the signal.
//
// Every cell says what the command did. A cell the chapter speaks of
// fails when the command did something else. The chapter does not name
// SIGQUIT: the runtime ends a process on it with a stack dump whatever
// the process was started with, and those cells say what happened and
// hold nothing.

// startSignals are the signals of the table: the three a command ends on,
// and SIGQUIT, which a shell without job control has a command of the
// background ignore as it does SIGINT.
var startSignals = []syscall.Signal{syscall.SIGINT, syscall.SIGTERM, syscall.SIGHUP, syscall.SIGQUIT}

// startedWith names the dispositions of a cell: the cell's signal ignored
// or at its default, and the other three at their default.
func startedWith(sig syscall.Signal, ignored bool) string {
	var defaults []string
	for _, other := range startSignals {
		if other != sig || !ignored {
			defaults = append(defaults, strconv.Itoa(int(other)))
		}
	}
	spec := "default=" + strings.Join(defaults, ",")
	if ignored {
		spec = "ignore=" + strconv.Itoa(int(sig)) + " " + spec
	}
	return spec
}

const (
	// besideEnv names the directory in which a program beside a command
	// leaves a file named by its process id when it starts to wait, and
	// the file "released" when it was let go. It waits until the file
	// "release" is there.
	besideEnv = "OAK_TEST_BESIDE"
	// besideAtEnv names the question a program that a command asks
	// several waits at: a part of its arguments.
	besideAtEnv = "OAK_TEST_BESIDE_AT"
	// besideLife is how long a row looks at a command that is to go on
	// after the signal before it lets the command's program go: the
	// stand-in's life after the signal.
	besideLife = time.Second
)

// besideWait is the wait of every stand-in: two minutes at most, so that
// a test that fails cannot leave one behind for good.
const besideWait = `wait_beside() {
  : > "$` + besideEnv + `/$$"
  n=0
  while [ ! -e "$` + besideEnv + `/release" ] && [ "$n" -lt 2400 ]; do
    sleep 0.05
    n=$((n + 1))
  done
  : > "$` + besideEnv + `/released"
}
`

// besideCompiler is a C compiler for a command of the rows. It names
// itself when it is asked to, as a compiler does that `oak test` asks, and
// what it does with a compile is then.
func besideCompiler(then string) string {
	return "#!/bin/sh\n# A C compiler of a test (signals_at_start_cli_test.go).\n" + besideWait + `out=
for argument in "$@"; do
  if [ "$argument" = "--version" ]; then echo 'stand-in cc 1'; exit 0; fi
done
while [ $# -gt 0 ]; do
  if [ "$1" = "-o" ]; then out=$2; fi
  shift
done
[ -n "$out" ] || exit 0
` + then
}

// What a stand-in compiler does with a compile: it waits and then leaves
// an output; or its output is a program that waits and then exits with a
// status, which `oak run` runs and `oak prove` takes for its solver
// (newSilentSolver has the way).
const compileAfterWait = "wait_beside\nprintf 'compiled' > \"$out\"\n"

func compileProgram(status int) string {
	return "cat > \"$out\" <<'PROGRAM'\n#!/bin/sh\n# A program of a test (signals_at_start_cli_test.go).\n" + besideWait + "wait_beside\nexit " + strconv.Itoa(status) + "\nPROGRAM\nchmod 700 \"$out\"\n"
}

// besideAsked is a program that a command asks several questions: it
// waits at the one besideAtEnv names and answers the others at once.
const besideAsked = "#!/bin/sh\n# A program a command starts, in a test (signals_at_start_cli_test.go).\n" + besideWait + `case "$*" in
*"$` + besideAtEnv + `"*) wait_beside ;;
esac
exit 0
`

// besideReader reads what a command writes to standard error, once it is
// let go.
const besideReader = "#!/bin/sh\n# The reader of a command's standard error, in a test\n# (signals_at_start_cli_test.go).\n" + besideWait + "wait_beside\nexec cat > \"$" + besideEnv + "/read\"\n"

// besideWriter writes the manifest a command reads, once it is let go.
// Opening the manifest for writing returns when the command has opened it
// for reading, so the file it then leaves says that the command is there.
const besideWriter = "#!/bin/sh\n# The writer of a command's manifest, in a test\n# (signals_at_start_cli_test.go).\n" + besideWait + "( sleep 120; kill $$ 2>/dev/null ) &\nexec 3> \"$1\"\nwait_beside\nprintf 'module example.com/app\\n' >&3\n"

// writeScript writes a stand-in as the program name of a new directory.
func writeScript(t *testing.T, name, script string) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), name)
	if err := os.WriteFile(path, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	return path
}

// A beside is the directory of one stand-in.
type beside struct {
	t   *testing.T
	dir string
}

func newBeside(t *testing.T) *beside { return &beside{t: t, dir: t.TempDir()} }

// env is what tells a stand-in where to leave its files.
func (b *beside) env() string { return besideEnv + "=" + b.dir }

// waiting returns the process of the stand-in once it waits, and 0 before.
func (b *beside) waiting() int {
	b.t.Helper()
	entries, err := os.ReadDir(b.dir)
	if err != nil {
		b.t.Fatal(err)
	}
	for _, entry := range entries {
		if pid, err := strconv.Atoi(entry.Name()); err == nil {
			return pid
		}
	}
	return 0
}

// letGo ends the stand-in's wait.
func (b *beside) letGo() {
	b.t.Helper()
	if err := os.WriteFile(filepath.Join(b.dir, "release"), nil, 0o644); err != nil {
		b.t.Fatal(err)
	}
}

// wasLetGo reports whether the stand-in waited until it was let go:
// nothing ended it before.
func (b *beside) wasLetGo() bool {
	_, err := os.Stat(filepath.Join(b.dir, "released"))
	return err == nil
}

// start starts a stand-in that is not the command's own program: the
// reader of what the command prints, the writer of what it reads. It is
// ended with the test, with whatever it started.
func (b *beside) start(script string, configure func(cmd *exec.Cmd), args ...string) {
	b.t.Helper()
	cmd := exec.Command("/bin/sh", append([]string{writeScript(b.t, "beside", script)}, args...)...)
	cmd.Env = append(os.Environ(), b.env())
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	if configure != nil {
		configure(cmd)
	}
	if err := cmd.Start(); err != nil {
		b.t.Fatal(err)
	}
	b.t.Cleanup(func() {
		_ = syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		_ = cmd.Wait()
	})
}

// A heldCommand is a command that waits: for the program it started, for
// what it printed to be read, or for its input.
type heldCommand struct {
	*oakProcess
	// program is the process the command started and waits for, and 0
	// for a command that started none.
	program int
	// letGo ends the wait, and wasLetGo reports whether the program
	// waited until then.
	letGo    func()
	wasLetGo func() bool
}

// holds returns the command once the stand-in waits. With own set the
// stand-in is the program the command started.
func (b *beside) holds(command *oakProcess, own bool) heldCommand {
	b.t.Helper()
	deadline := time.Now().Add(startLimit)
	for {
		if pid := b.waiting(); pid != 0 {
			held := heldCommand{oakProcess: command, letGo: b.letGo, wasLetGo: b.wasLetGo}
			if own {
				held.program = pid
				b.t.Cleanup(func() { _ = syscall.Kill(pid, syscall.SIGKILL) })
				// For the check of what is left running.
				command.descendants()
			}
			return held
		}
		select {
		case <-command.exited:
			b.t.Fatalf("the command ended before it waited: %s", command.outcome())
		case <-time.After(10 * time.Millisecond):
		}
		if time.Now().After(deadline) {
			b.t.Fatalf("the command did not get to where it waits within %s", startLimit)
		}
	}
}

// fullPipe returns the two ends of a pipe that holds all it can: the next
// write to it waits for a reader.
//
// Darwin gives a pipe more room when it is written to, up to 64 KiB, and
// may put that off while the system is short of memory for pipes: a pipe
// that was full with less could then take what the command writes. Such a
// pipe is not used; a row that gets none after a few tries skips itself.
func fullPipe(t *testing.T) (read, write *os.File) {
	t.Helper()
	const grown = 64 << 10
	for try := 0; ; try++ {
		var ends [2]int
		if err := syscall.Pipe(ends[:]); err != nil {
			t.Fatal(err)
		}
		syscall.CloseOnExec(ends[0])
		syscall.CloseOnExec(ends[1])
		if err := syscall.SetNonblock(ends[1], true); err != nil {
			t.Fatal(err)
		}
		// Lines of nothing, and then single bytes: a pipe refuses a write
		// that is longer than the room it has left.
		held := 0
		for _, filler := range [][]byte{[]byte(strings.Repeat("\n", 1024)), []byte("\n")} {
			for {
				n, err := syscall.Write(ends[1], filler)
				if err == syscall.EAGAIN {
					break
				}
				if err != nil && err != syscall.EINTR {
					t.Fatal(err)
				}
				if n > 0 {
					held += n
				}
			}
		}
		if runtime.GOOS == "darwin" && held < grown {
			_ = syscall.Close(ends[0])
			_ = syscall.Close(ends[1])
			if try == 4 {
				t.Skipf("the system gives a pipe %d bytes where it holds %d when it has grown: a command that writes to it might not wait", held, grown)
			}
			time.Sleep(100 * time.Millisecond)
			continue
		}
		if err := syscall.SetNonblock(ends[1], false); err != nil {
			t.Fatal(err)
		}
		return os.NewFile(uintptr(ends[0]), "the read end"), os.NewFile(uintptr(ends[1]), "the write end")
	}
}

// A startedPlace is one command of the table, with a command line that
// waits.
type startedPlace struct {
	// command is the command, as its words on the command line.
	command string
	// ends is set for a command that ends on a signal itself: the ones
	// the supervisor ends (app.go) and the session. Any other is the
	// command-line library's to end, which gives the signal's status once
	// the command has returned.
	ends bool
	// group is set where the row sends the signal to the command's
	// process group, as the terminal does.
	group bool
	// start starts the command as how says and returns it once it waits.
	start func(t *testing.T, how oakStart) heldCommand
}

// name names the rows of the place.
func (place startedPlace) name() string {
	name := strings.ReplaceAll(place.command, " ", "_")
	if name == "" {
		name = "single_file"
	}
	if place.group {
		name += "_to_its_group"
	}
	return name
}

// atCompiler starts a command that compiles, with a C compiler that
// waits before its first compile.
func atCompiler(arguments func(t *testing.T, compiler, source string) (env, args []string)) func(t *testing.T, how oakStart) heldCommand {
	return func(t *testing.T, how oakStart) heldCommand {
		b := newBeside(t)
		env, args := arguments(t, writeScript(t, "cc", besideCompiler(compileAfterWait)), writeApp(t, "app", waitingProgram))
		return b.holds(startOakAs(t, how, t.TempDir(), append(env, b.env(), "OAKCACHE=off"), args...), true)
	}
}

// startBesideRun runs `oak run` on a program that waits: what the C
// compiler of the command leaves as its output.
func startBesideRun(t *testing.T, how oakStart) heldCommand {
	b := newBeside(t)
	env := []string{b.env(), "OAK_CC=" + writeScript(t, "cc", besideCompiler(compileProgram(0))), "OAKCACHE=off"}
	return b.holds(startOakAs(t, how, t.TempDir(), env, "run", writeApp(t, "app", waitingProgram)), true)
}

// A besideSolverCache is what gives the commands of `oak prove` a solver
// that waits and then has no answer: the C compiler whose output is that
// solver, and a proof cache that holds it from the first command on
// (newSilentSolver).
type besideSolverCache struct {
	once sync.Once
	dir  string
	env  []string
	laws string
}

// besideSolver is the one of the table that is running.
var besideSolver *besideSolverCache

// build has a first command build the stand-in, which takes as long as
// the solver's Oak sources take to compile.
func (s *besideSolverCache) build(t *testing.T) {
	t.Helper()
	// The directory is not a row's own: the commands of every row of
	// `oak prove` read it, and the table removes it when they are done.
	dir, err := os.MkdirTemp("", "oak-test-beside-solver-")
	if err != nil {
		t.Fatal(err)
	}
	s.dir = dir
	compiler, cache, laws := filepath.Join(dir, "cc"), filepath.Join(dir, "proofs"), filepath.Join(dir, "laws.oak")
	if err := os.WriteFile(compiler, []byte(besideCompiler(compileProgram(1))), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(cache, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(laws, []byte(solverLaw), 0o644); err != nil {
		t.Fatal(err)
	}
	env := []string{"OAK_CC=" + compiler, "OAKPROOFCACHE=" + cache, "OAK_SOLVER_CACHE="}
	b := newBeside(t)
	first := b.holds(startOak(t, t.TempDir(), append([]string{b.env()}, env...), "prove", "--solver", "self", laws), true)
	first.signal(syscall.SIGTERM)
	first.status()
	if kept, err := os.ReadDir(cache); err != nil || len(kept) == 0 {
		t.Fatalf("the command that built the stand-in solver kept nothing in the proof cache %s for the commands after it (%v)", cache, err)
	}
	s.env, s.laws = env, laws
}

// remove removes what build made.
func (s *besideSolverCache) remove() {
	if s.dir != "" {
		_ = os.RemoveAll(s.dir)
	}
}

// startBesideProve runs `oak prove --solver self`, which asks its solver
// whatever the theorems are.
func startBesideProve(t *testing.T, how oakStart) heldCommand {
	besideSolver.once.Do(func() { besideSolver.build(t) })
	if besideSolver.laws == "" {
		t.Fatal("the stand-in solver was not built")
	}
	b := newBeside(t)
	return b.holds(startOakAs(t, how, t.TempDir(), append([]string{b.env()}, besideSolver.env...), "prove", "--solver", "self", besideSolver.laws), true)
}

// startBesideProtocol runs `oak protocol --conform` on a module that the
// command hands to TLC (startRefinement), with a Java that waits when it
// is asked for its version.
func startBesideProtocol(t *testing.T, how oakStart) heldCommand {
	b := newBeside(t)
	dir := t.TempDir()
	protocol, module, jar := filepath.Join(dir, "slots.oak"), filepath.Join(dir, "SlotsSets.tla"), filepath.Join(dir, "tla2tools.jar")
	for path, text := range map[string]string{protocol: slotsProtocol, module: slotsSets, jar: "a jar\n"} {
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	env := []string{b.env(), besideAtEnv + "=-version", "OAK_JAVA=" + writeScript(t, "java", besideAsked), "OAK_TLA2TOOLS_JAR=" + jar}
	return b.holds(startOakAs(t, how, t.TempDir(), env, "protocol", "--conform", "Slots", "--against", module, "--out-dir", filepath.Join(dir, "refinement"), protocol), true)
}

// startBesideSession runs a session that reads a pipe: one `:lean check`,
// for which it starts Lean, and the end of its input.
func startBesideSession(t *testing.T, how oakStart) heldCommand {
	b := newBeside(t)
	tools, lean := filepath.Dir(writeScript(t, "lake", besideAsked)), t.TempDir()
	if err := os.WriteFile(filepath.Join(lean, "lakefile.toml"), []byte("name = \"stand-in\"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	env := []string{b.env(), besideAtEnv + "=env lean", "PATH=" + tools + string(os.PathListSeparator) + os.Getenv("PATH"), "OAK_LEAN_DIR=" + lean}
	command := startOakAs(t, how, t.TempDir(), env, "repl")
	if _, err := fmt.Fprintf(command.stdin, ":lean check %s\n", filepath.Join(t.TempDir(), "obligations.lean")); err != nil {
		t.Fatal(err)
	}
	if err := command.stdin.Close(); err != nil {
		t.Fatal(err)
	}
	return b.holds(command, true)
}

// writeModule writes a module of one file, with lines after the first of
// its manifest.
func writeModule(t *testing.T, manifest ...string) string {
	t.Helper()
	dir := t.TempDir()
	for name, text := range map[string]string{
		"main.oak": "main: (): i32 { return i32(0) }\n",
		"oak.mod":  strings.Join(append([]string{"module example.com/app"}, manifest...), "\n") + "\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// writeSnapshot writes an API snapshot of the module the rows are run on,
// from before it had a package.
func writeSnapshot(t *testing.T) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), "api.json")
	if err := os.WriteFile(path, []byte(`{"module": "example.com/app", "version": "0.0.0", "packages": {}}`+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	return path
}

// afterItPrinted starts a command that starts no program and reads
// nothing that could hold it. Such a command is held after its work, at
// the line of counters it writes to standard error when its environment
// asks for one (docs/spec/115-tooling.md section 3.3): its standard error
// is a pipe that is full, and a reader that waits. The command has done
// its work when it has printed, and the row has read that: whatever the
// command does with a signal from then on, it has not exited.
func afterItPrinted(arguments func(t *testing.T, module string) []string, manifest ...string) func(t *testing.T, how oakStart) heldCommand {
	return func(t *testing.T, how oakStart) heldCommand {
		b := newBeside(t)
		read, write := fullPipe(t)
		b.start(besideReader, func(cmd *exec.Cmd) { cmd.Stdin = read })
		_ = read.Close()
		how.errors = write
		env := []string{stats.Env + "=1", "OAKCACHE=" + t.TempDir(), "OAKMODCACHE=" + t.TempDir()}
		command := startOakAs(t, how, t.TempDir(), env, arguments(t, writeModule(t, manifest...))...)
		_ = write.Close()
		select {
		case _, open := <-command.lines:
			if !open {
				t.Fatalf("the command ended before it printed anything: %s", command.outcome())
			}
		case <-time.After(startLimit):
			t.Fatalf("the command printed nothing within %s", startLimit)
		}
		go func() {
			for range command.lines {
			}
		}()
		return b.holds(command, false)
	}
}

// startBesideDownload runs `oak mod download`, which prints nothing where
// it has nothing to fetch, on a module whose manifest is a FIFO: the
// command waits for the writer of its manifest.
func startBesideDownload(t *testing.T, how oakStart) heldCommand {
	b := newBeside(t)
	module := t.TempDir()
	manifest := filepath.Join(module, "oak.mod")
	if err := syscall.Mkfifo(manifest, 0o600); err != nil {
		t.Fatal(err)
	}
	b.start(besideWriter, nil, manifest)
	return b.holds(startOakAs(t, how, t.TempDir(), []string{"OAKMODCACHE=" + t.TempDir()}, "mod", "download", module), false)
}

// startBesideServer runs the language server, which reads requests until
// its input ends. The row is its client: the server has read a request
// when it answers, and waits for the next until the row closes its input.
func startBesideServer(t *testing.T, how oakStart) heldCommand {
	command := startOakAs(t, how, t.TempDir(), nil, "lsp")
	request := `{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}`
	if _, err := fmt.Fprintf(command.stdin, "Content-Length: %d\r\n\r\n%s", len(request), request); err != nil {
		t.Fatal(err)
	}
	command.awaitOutput("its answer", func(line string) bool { return strings.HasPrefix(line, "Content-Length:") })
	return heldCommand{oakProcess: command, letGo: func() { _ = command.stdin.Close() }, wasLetGo: func() bool { return true }}
}

var startedPlaces = []startedPlace{
	// The commands the supervisor ends, each beside a program it started.
	{command: "build", ends: true, start: atCompiler(func(t *testing.T, compiler, source string) ([]string, []string) {
		return []string{"OAK_CC=" + compiler}, []string{"build", "-o", filepath.Join(t.TempDir(), "out"), source}
	})},
	{command: "install", ends: true, start: atCompiler(func(t *testing.T, compiler, source string) ([]string, []string) {
		return []string{"OAK_CC=" + compiler, "OAKBIN=" + t.TempDir()}, []string{"install", source}
	})},
	{command: "test", ends: true, start: atCompiler(func(t *testing.T, compiler, _ string) ([]string, []string) {
		return nil, []string{"test", "--build-timeout", "30m", "--cc", compiler, signalTestPackage(t, slowTestSource)}
	})},
	// The program of `oak run` is in the command's process group, where
	// the terminal's signal reaches it as well: the second row sends the
	// signal to the group.
	{command: "run", ends: true, start: startBesideRun},
	{command: "run", ends: true, group: true, start: startBesideRun},
	{command: "prove", ends: true, start: startBesideProve},
	{command: "protocol", ends: true, start: startBesideProtocol},
	// The session, which takes its signals itself. `oak` without an
	// argument is the same session.
	{command: "repl", ends: true, start: startBesideSession},
	// The commands that start no program.
	{command: "vet", start: afterItPrinted(func(_ *testing.T, module string) []string { return []string{"vet", module} })},
	{command: "list", start: afterItPrinted(func(_ *testing.T, module string) []string { return []string{"list", module} })},
	{command: "doc", start: afterItPrinted(func(_ *testing.T, module string) []string { return []string{"doc", module} })},
	{command: "fmt", start: afterItPrinted(func(_ *testing.T, module string) []string {
		return []string{"fmt", filepath.Join(module, "main.oak")}
	})},
	{command: "mod init", start: afterItPrinted(func(t *testing.T, _ string) []string {
		return []string{"mod", "init", "example.com/new", t.TempDir()}
	})},
	{command: "mod download", start: startBesideDownload},
	{command: "mod tidy", start: afterItPrinted(func(_ *testing.T, module string) []string { return []string{"mod", "tidy", module} })},
	{command: "mod edit", start: afterItPrinted(func(_ *testing.T, module string) []string {
		return []string{"mod", "edit", "--require", "example.com/other@v1.2.3", module}
	})},
	{command: "mod graph", start: afterItPrinted(func(_ *testing.T, module string) []string {
		return []string{"mod", "graph", module}
	}, "", "require example.com/dep v1.0.0")},
	{command: "mod why", start: afterItPrinted(func(_ *testing.T, module string) []string {
		return []string{"mod", "why", "example.com/none", module}
	})},
	{command: "mod vendor", start: afterItPrinted(func(_ *testing.T, module string) []string {
		return []string{"mod", "vendor", module}
	})},
	{command: "mod verify", start: afterItPrinted(func(_ *testing.T, module string) []string {
		return []string{"mod", "verify", module}
	})},
	{command: "mod api", start: afterItPrinted(func(_ *testing.T, module string) []string { return []string{"mod", "api", module} })},
	{command: "mod diff", start: afterItPrinted(func(t *testing.T, module string) []string {
		return []string{"mod", "diff", writeSnapshot(t), module}
	})},
	{command: "mod bump", start: afterItPrinted(func(t *testing.T, module string) []string {
		return []string{"mod", "bump", writeSnapshot(t), module}
	})},
	{command: "mod compat", start: afterItPrinted(func(t *testing.T, module string) []string {
		return []string{"mod", "compat", writeSnapshot(t), module}
	})},
	{command: "mod pack", start: afterItPrinted(func(t *testing.T, module string) []string {
		return []string{"mod", "pack", "-o", filepath.Join(t.TempDir(), "module.tar.gz"), module}
	}, "version 0.1.0")},
	{command: "mod upgrade", start: afterItPrinted(func(t *testing.T, module string) []string {
		return []string{"mod", "upgrade", "--dir", module, writeSnapshot(t)}
	})},
	{command: "mod try", start: afterItPrinted(func(t *testing.T, module string) []string {
		candidate := t.TempDir()
		for name, text := range map[string]string{"main.oak": "main: (): i32 { return i32(0) }\n", "oak.mod": "module example.com/dep\n"} {
			if err := os.WriteFile(filepath.Join(candidate, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		return []string{"mod", "try", "--dir", module, "example.com/dep", candidate}
	})},
	{command: "clean", start: afterItPrinted(func(_ *testing.T, _ string) []string { return []string{"clean", "--cache"} })},
	{command: "env", start: afterItPrinted(func(_ *testing.T, _ string) []string { return []string{"env"} })},
	// The single-file mode: `oak file.oak`.
	{command: "", start: afterItPrinted(func(_ *testing.T, module string) []string {
		return []string{filepath.Join(module, "main.oak")}
	})},
	{command: "lsp", start: startBesideServer},
}

// notHeld are the commands the table has no row for, each with the
// reason.
var notHeld = map[string]string{
	"help":         "the command-line library's own: it reads nothing, starts nothing and writes no line of counters, so nothing holds it while a signal is sent",
	"version":      "as help",
	"autocomplete": "as help",
	"__complete":   "as help: the command a completion script asks for candidates",
	"mod":          "prints the list of its commands, which are the rows",
}

// said is what the chapter says of a cell.
type said int

const (
	// saidNothing is a cell the chapter does not speak of.
	saidNothing said = iota
	// saidEnds: "On SIGINT, SIGTERM or SIGHUP the command stops whatever
	// it is doing", ends its programs, removes its scratch, and exits
	// with 128 plus the signal's number.
	saidEnds
	// saidStays: a SIGINT or a SIGHUP the command was started ignoring
	// stays ignored.
	saidStays
	// asTheLibrary is a command that starts no program, sent SIGINT or
	// SIGTERM at its default: the chapter gives the statuses (130, 143),
	// and the command-line library gives them once the command has
	// returned.
	asTheLibrary
	// asKilled is such a command sent SIGHUP at its default, which
	// nothing notes: the signal kills it, and a shell reports 129.
	asKilled
)

func (s said) String() string {
	return [...]string{
		"the chapter does not say",
		"the command ends on it, with 128 plus the signal's number",
		"the signal stays ignored",
		"the signal's status once the command has returned",
		"the signal kills the command",
	}[s]
}

// chapter is what the chapter says of the place's cell. What a command
// was started with is kept for SIGINT and SIGHUP. The language runtime
// takes SIGTERM whatever the process was started with, before a line of
// oak has run, so a command that was started ignoring SIGTERM does what
// it does with SIGTERM at its default, and the chapter says so.
func (place startedPlace) chapter(sig syscall.Signal, ignored bool) said {
	switch {
	case sig == syscall.SIGQUIT:
		return saidNothing
	case ignored && sig != syscall.SIGTERM:
		return saidStays
	case place.ends:
		return saidEnds
	case sig == syscall.SIGHUP:
		return asKilled
	}
	return asTheLibrary
}

// A cell is what a command did with a signal.
type cell struct {
	// onSignal is set when the command ended while what it waited for
	// still waited, and lived is how long after the signal it ended.
	onSignal bool
	lived    time.Duration
	// status is its exit status, and killedBy the signal that killed it
	// where one did.
	status   int
	killedBy syscall.Signal
	// program says what became of the program it started.
	program string
	// left is what it left in its temporary directory.
	left []string
}

func (c cell) String() string {
	how := "went on until it was let go"
	if c.onSignal {
		how = "ended on the signal"
	}
	status := fmt.Sprintf("exit status %d", c.status)
	if c.killedBy != 0 {
		status = fmt.Sprintf("killed by the signal %d", int(c.killedBy))
	}
	text := fmt.Sprintf("the command %s, %s after it, %s", how, c.lived.Round(time.Millisecond), status)
	if c.program != "" {
		text += "; its program " + c.program
	}
	if len(c.left) != 0 {
		text += fmt.Sprintf("; left in its temporary directory: %v", c.left)
	}
	return text
}

const (
	programEnded = "ended with the command"
	programLetGo = "waited until it was let go"
	programLeft  = "still ran a second after the command"
)

// run starts the place's command with sig ignored or at its default,
// sends it sig once it waits, and says what it did. A command that is to
// end on the signal is waited for; any other is looked at after
// besideLife and then let go.
//
// With after set the command is started ignoring that signal instead and
// is sent it first: sig is the second, different signal, and comes when
// the command has been seen to go on for besideLife.
func (place startedPlace) run(t *testing.T, sig syscall.Signal, ignored bool, expects said, after syscall.Signal) cell {
	t.Helper()
	dispositions := startedWith(sig, ignored)
	if after != 0 {
		dispositions = startedWith(after, true)
	}
	held := place.start(t, oakStart{signals: dispositions})
	if sig == syscall.SIGQUIT && held.program != 0 {
		// What becomes of a program whose command is gone without a word
		// is the watchdog's affair, which starts a quarter of a second
		// after the program.
		held.awaitChild("the watchdog", isWatchdog)
	}
	patience := besideLife
	if expects == saidEnds || expects == asKilled {
		patience = 30 * time.Second
	}
	send := held.signal
	if place.group {
		send = held.signalGroup
	}
	if after != 0 {
		send(after)
		select {
		case <-held.exited:
			t.Fatalf("the command was started ignoring %s and ended on it: %s", after, held.outcome())
		case <-time.After(besideLife):
		}
	}
	var c cell
	told := send(sig)
	select {
	case <-held.exited:
		c.onSignal, c.lived = true, time.Since(told)
		if held.program != 0 {
			c.program = programEnded
			for began := time.Now(); processAlive(held.program); time.Sleep(5 * time.Millisecond) {
				if time.Since(began) > endLimit {
					c.program = programLeft
					break
				}
			}
		}
	case <-time.After(patience):
	}
	held.letGo()
	select {
	case <-held.exited:
	case <-time.After(30 * time.Second):
		t.Fatalf("the command is still running 30 s after what it waited for was let go")
	}
	if !c.onSignal {
		c.lived = time.Since(told)
		if held.program != 0 {
			c.program = programLetGo
			if !held.wasLetGo() {
				c.program = programEnded
			}
		}
	}
	state := held.cmd.ProcessState
	c.status = state.ExitCode()
	if status, ok := state.Sys().(syscall.WaitStatus); ok && status.Signaled() {
		c.killedBy = status.Signal()
	}
	c.left = held.leftBehind()
	return c
}

// own is the exit status of the place's command when no signal is sent:
// the status a command that ignores a signal has.
func (place startedPlace) own(t *testing.T) int {
	t.Helper()
	ownStatuses.Lock()
	defer ownStatuses.Unlock()
	if status, known := ownStatuses.of[place.name()]; known {
		return status
	}
	held := place.start(t, oakStart{signals: startedWith(0, false)})
	held.letGo()
	status := held.status()
	ownStatuses.of[place.name()] = status
	return status
}

var ownStatuses = struct {
	sync.Mutex
	of map[string]int
}{of: map[string]int{}}

func TestSignalAtTheStartOfEveryCommand(t *testing.T) {
	// The rows run beside each other, and are done before the solver they
	// share is removed.
	besideSolver = new(besideSolverCache)
	t.Cleanup(besideSolver.remove)
	for _, place := range startedPlaces {
		for _, sig := range startSignals {
			for _, ignored := range []bool{false, true} {
				how := "default"
				if ignored {
					how = "ignored"
				}
				t.Run(fmt.Sprintf("%s/%s/%s", place.name(), sig, how), func(t *testing.T) {
					t.Parallel()
					place.cell(t, sig, how, place.chapter(sig, ignored), ignored, 0)
				})
			}
		}
		// A second, different signal: a command that goes on after the
		// SIGINT it was started ignoring does with SIGTERM what a command
		// does that was started with both at their default.
		t.Run(place.name()+"/terminated/after_an_interrupt_it_ignores", func(t *testing.T) {
			t.Parallel()
			place.cell(t, syscall.SIGTERM, "after an interrupt it ignores", place.chapter(syscall.SIGTERM, false), false, syscall.SIGINT)
		})
	}
}

// cell runs one cell of the place, says what the command did, and fails
// where the chapter says something else.
func (place startedPlace) cell(t *testing.T, sig syscall.Signal, how string, expects said, ignored bool, after syscall.Signal) {
	t.Helper()
	got := place.run(t, sig, ignored, expects, after)
	// One line for whoever counts the cells.
	verdict := "the chapter does not say"
	if expects != saidNothing {
		verdict = "as the chapter says"
	}
	defer func() {
		t.Logf("cell\t%s\t%s\t%s\t%s\t%s\t%s", place.name(), sig, how, expects, verdict, got)
	}()
	fail := func(format string, args ...any) {
		verdict = "not as the chapter says"
		t.Errorf(format, args...)
	}
	number := 128 + int(sig)
	switch expects {
	case saidEnds:
		if !got.onSignal || got.status != number {
			fail("the command is to end on %s with exit status %d", sig, number)
		}
		if got.program != "" && got.program != programEnded {
			fail("the program the command started is to end with it: it %s", got.program)
		}
	case saidStays:
		own := place.own(t)
		if got.onSignal || got.killedBy != 0 || got.status != own {
			fail("the command was started ignoring %s and is to go on, with the exit status it has without the signal, %d", sig, own)
		}
		if got.program != "" && got.program != programLetGo {
			fail("the program the command started is to go on as well: it %s", got.program)
		}
	case asTheLibrary:
		if got.onSignal || got.status != number {
			fail("the command is to return and then exit with status %d", number)
		}
	case asKilled:
		if !got.onSignal || got.killedBy != sig {
			fail("%s is to kill the command", sig)
		}
	}
	if expects != saidNothing && len(got.left) != 0 {
		fail("left in the temporary directory: %v", got.left)
	}
}

// Every command of oak has its rows, or is named with the reason it has
// none; and the commands the rows take to end on a signal are the ones
// that do.
func TestEveryCommandIsStartedWithEverySignal(t *testing.T) {
	rows, ends := map[string]bool{}, map[string]bool{}
	for _, place := range startedPlaces {
		rows[place.command] = true
		if place.ends {
			ends[place.command] = true
		}
	}
	commands := map[string]bool{}
	var walk func(cmd *clix.Command, words []string)
	walk = func(cmd *clix.Command, words []string) {
		name := strings.Join(words, " ")
		commands[name] = true
		if cmd.Run != nil || len(cmd.Children) == 0 {
			_, named := notHeld[name]
			if !rows[name] && !named {
				t.Errorf("the command %q has no row and no reason for having none", name)
			}
			if rows[name] && named {
				t.Errorf("the command %q has rows and a reason for having none", name)
			}
		}
		for _, child := range cmd.Children {
			walk(child, append(append([]string{}, words...), child.Name))
		}
	}
	walk(newApp().Root, nil)
	for name := range rows {
		if !commands[name] {
			t.Errorf("the rows of %q are of no command", name)
		}
	}
	for name := range notHeld {
		if !commands[name] {
			t.Errorf("%q has a reason for having no row and is no command", name)
		}
	}

	// The commands that end on a signal: the ones the supervisor is asked
	// to end, and the session.
	supervised := append(listOf(t, "app.go", regexp.MustCompile(`for _, name := range \[\]string\{([^}]*)\}`)), "repl")
	sort.Strings(supervised)
	var taken []string
	for command := range ends {
		taken = append(taken, command)
	}
	sort.Strings(taken)
	if strings.Join(supervised, " ") != strings.Join(taken, " ") {
		t.Errorf("the commands that end on a signal are %v and the rows take %v to", supervised, taken)
	}
}

// What the process was started ignoring is read in one place, and the
// places that note a signal are the three that ask it: each is named here
// with what it asks. os/signal reports a signal as ignored only until
// something has noted it, so a second reader, or a place that notes a
// signal without asking, is how a command comes to end on a signal it was
// started ignoring.
func TestSignalsAreNotedWhereTheRecordIsAsked(t *testing.T) {
	// The calls of os/signal each file makes, and what the file asks.
	notes := map[string]struct {
		calls []string
		asks  string
	}{
		"internal/childproc/childproc.go": {[]string{"Ignored", "Notify"}, "StartedIgnoring(sig)"},
		"internal/replcmd/replcmd.go":     {[]string{"Notify", "Reset", "Stop"}, "childproc.StartedIgnoring(sig)"},
		"main.go":                         {[]string{"Notify", "Stop"}, "childproc.StartedIgnoring(os.Interrupt)"},
	}
	call := regexp.MustCompile(`\bsignal\.(Notify|NotifyContext|Ignore|Ignored|Reset|Stop)\(`)
	for _, path := range linkedGoFiles(t) {
		text, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		found := map[string]bool{}
		var code []string
		for _, line := range strings.Split(string(text), "\n") {
			statement, _, _ := strings.Cut(line, "//")
			code = append(code, statement)
			for _, match := range call.FindAllStringSubmatch(statement, -1) {
				found[match[1]] = true
			}
		}
		var calls []string
		for name := range found {
			calls = append(calls, name)
		}
		sort.Strings(calls)
		path = filepath.ToSlash(path)
		note, named := notes[path]
		switch {
		case len(calls) == 0 && !named:
		case !named:
			t.Errorf("%s calls signal.%s and is not among the files that may: a signal the process was started ignoring is asked of childproc.StartedIgnoring, and a place that notes one is named here with what it asks", path, strings.Join(calls, ", signal."))
		case strings.Join(calls, " ") != strings.Join(note.calls, " "):
			t.Errorf("%s calls signal.%v and the table says %v", path, calls, note.calls)
		case !strings.Contains(strings.Join(code, "\n"), note.asks):
			t.Errorf("%s notes signals and does not ask %s", path, note.asks)
		}
		delete(notes, path)
	}
	for path := range notes {
		t.Errorf("the table names %s, which is no file the command links", path)
	}
}
