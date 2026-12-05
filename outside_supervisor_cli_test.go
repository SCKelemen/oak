//go:build darwin || linux

package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

// A program that a command starts ends with the command
// (docs/spec/115-tooling.md section 1, "Signals"; internal/childproc).
//
// Found on 2026-12-04: eleven calls started a program with os/exec and not
// through internal/childproc. The supervisor ends the children it knows
// when the command takes a signal or reaches its time limit; a program it
// does not know went on, for as long as it had work.
//
// Each row is one of those calls that a command of oak reaches, with a
// command line that reaches it. The program the call starts is a stand-in
// that waits where the row says and leaves its process id, so the test
// waits for no moment: the command is ended while its program runs, by
// each signal and by --timeout where the command has one, and the program
// is looked for once the command has exited.
//
// Every row says how long the command lived after it was told to end and
// how long its program lived after the command. A stand-in lives two
// minutes unless OAK_TEST_STAND_IN_LIFE gives it another life in seconds;
// with a short one a row waits for the program's own end, and the two
// times are what a command without the repair gives: the command of `oak
// protocol` lived as long as its program, and every other program as long
// as its own life.

const (
	// standInDirEnv names the directory in which a stand-in counts the
	// questions it is asked and leaves a file named by its process id when
	// it waits.
	standInDirEnv = "OAK_TEST_STAND_IN"
	// standInAtEnv names the question a stand-in waits at: a part of its
	// arguments. standInNthEnv says which time it is asked, from one.
	standInAtEnv  = "OAK_TEST_STAND_IN_AT"
	standInNthEnv = "OAK_TEST_STAND_IN_NTH"
	// standInLifeEnv gives a stand-in that waits its life in seconds.
	// Without it the life is standInLife: longer than a test lasts, and
	// not forever, so that a test that fails cannot leave one behind for
	// good.
	standInLifeEnv = "OAK_TEST_STAND_IN_LIFE"
	standInLife    = 2 * time.Minute
)

// lifeOfStandIns is the life the rows give their stand-ins, and whether it
// was asked for: a row then waits for a program's own end.
func lifeOfStandIns(t *testing.T) (time.Duration, bool) {
	t.Helper()
	text := os.Getenv(standInLifeEnv)
	if text == "" {
		return standInLife, false
	}
	seconds, err := strconv.Atoi(text)
	if err != nil || seconds < 1 {
		t.Fatalf("%s=%q is not a life in seconds", standInLifeEnv, text)
	}
	return time.Duration(seconds) * time.Second, true
}

// standInScript is a program that a command starts, whatever the command
// takes it for. It answers every question but the one a row holds it at:
// there it leaves its process id and becomes a sleep. A probe of the Metal
// runner is answered as the runner answers one: with a device's name and,
// on standard error, with the language version it compiles at, here one
// that is enough for any kernel. A runner that says none is refused, and
// the command would not come to the calls after its first probe
// (codegen/metal/gpu, TestARunnerIsHeldToTheLanguageItSays).
const standInScript = `#!/bin/sh
# A program that a command starts, in a test (outside_supervisor_cli_test.go).
case "$*" in
*"$` + standInAtEnv + `"*)
  count=$(( $(cat "$` + standInDirEnv + `/count" 2>/dev/null || echo 0) + 1 ))
  echo "$count" > "$` + standInDirEnv + `/count"
  if [ "$count" -ge "${` + standInNthEnv + `:-1}" ]; then
    : > "$` + standInDirEnv + `/$$"
    exec sleep "$` + standInLifeEnv + `"
  fi
  ;;
esac
case "$*" in
*--probe*) echo "stand-in device"; echo "oak_metal_run: language 99.0" >&2 ;;
esac
exit 0
`

// writeStandIn writes the stand-in as the program dir/name.
func writeStandIn(t *testing.T, dir, name string) string {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(dir, name)
	if err := os.WriteFile(path, []byte(standInScript), 0o700); err != nil {
		t.Fatal(err)
	}
	return path
}

// An outsidePlace is one call that starts a program, with a command that
// reaches it.
type outsidePlace struct {
	// command is the command of oak, and call the call: the row is
	// named by the two.
	command, call string
	// at is the question the program is held at, and nth which time it
	// is asked.
	at  string
	nth int
	// start starts the command with env added and limit, if it is not
	// zero, as its --timeout.
	start func(t *testing.T, env []string, limit time.Duration) *oakProcess
	// limited is set for a command that takes --timeout.
	limited bool
	// needs says why the call cannot be reached on this machine, or
	// nothing.
	needs func() string
	// silent is set for a command that prints what it found only when it
	// is done: ended, it has printed nothing.
	silent bool
}

// name names the row.
func (place outsidePlace) name() string { return place.command + "/" + place.call }

// endings are the signals a command takes, each with the status a shell
// reports for a command it killed. The supervisor's own list is held to
// this one (TestEveryCommandThatTakesSignalsIsEndedAtEveryCallItReaches).
var endings = []struct {
	sig    syscall.Signal
	status int
}{
	{syscall.SIGTERM, 143},
	{syscall.SIGINT, 130},
	{syscall.SIGHUP, 129},
}

// onDarwin says that a call is reached on macOS alone.
func onDarwin() string {
	if runtime.GOOS != "darwin" {
		return "the call is reached on macOS alone"
	}
	return ""
}

// metalRunnerDir is where a command whose home is home keeps the Metal
// runner (codegen/metal/gpu): a directory named by the runner's source.
func metalRunnerDir(t *testing.T, home string) string {
	t.Helper()
	source, err := os.ReadFile(filepath.Join("codegen", "metal", "gpu", "runner.m.txt"))
	if err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(source)
	return filepath.Join(home, "Library", "Caches", "oak", "metal-runner-"+hex.EncodeToString(sum[:8]))
}

// startMetalCheck runs `oak build --metal-check` with a home of its own.
// With runner set the home holds a stand-in for the Metal runner; without,
// it holds none, and the command builds one with the `cc` of its path,
// which is a stand-in.
func startMetalCheck(runner bool) func(t *testing.T, env []string, limit time.Duration) *oakProcess {
	return func(t *testing.T, env []string, _ time.Duration) *oakProcess {
		home, outputs := t.TempDir(), t.TempDir()
		env = append(env, "HOME="+home, "OAK_CC="+quickCompiler(t), "OAKCACHE=off")
		if runner {
			writeStandIn(t, metalRunnerDir(t, home), "oak_metal_run")
		} else {
			tools := t.TempDir()
			writeStandIn(t, tools, "cc")
			env = append(env, "PATH="+tools+string(os.PathListSeparator)+os.Getenv("PATH"))
		}
		return startOak(t, t.TempDir(), env, "build", "--metal", filepath.Join(outputs, "kernels.metal"), "--metal-check", "-o", filepath.Join(outputs, "out"), kernelPackage(t))
	}
}

// slotsProtocol is a protocol and slotsSets a module for it in sets and
// functions, which is outside the normal form: `oak protocol --conform`
// hands the two to TLC (compiler/protocol_refine_test.go).
const slotsProtocol = `
import(std)
Slots: protocol = {
  data { parked: [2]Bool, woken: [2]u32, last: u32 }
  init { parked: [2]Bool{ false, false }, woken: [2]u32{ 0, 0 }, last: u32(9) }
  initial Running
  park(who: u8): Running -> Running when u32(who) < u32(2) && !data.parked[u32(who)] then { data.parked[u32(who)] = true }
  wake(who: u8): Running -> Running when u32(who) < u32(2) && data.parked[u32(who)] && data.woken[u32(who)] < u32(2) then { data.parked[u32(who)] = false; data.woken[u32(who)] = data.woken[u32(who)] + u32(1); data.last = u32(who) }
  halt: Running -> Halted when data.parked[u32(0)] && data.parked[u32(1)]
}
`

const slotsSets = `---- MODULE SlotsSets ----
EXTENDS Naturals, FiniteSets
CONSTANTS Who
VARIABLES state, parked, woken, last
vars == <<state, parked, woken, last>>
Parked == {k \in 0..1 : parked[k]}
Init == state = "Running" /\ parked = [k \in 0..1 |-> FALSE] /\ woken = [k \in 0..1 |-> 0] /\ last = 9
Park(who) == state = "Running" /\ who \in 0..1 /\ who \notin Parked /\ parked' = [parked EXCEPT ![who] = TRUE] /\ UNCHANGED <<state, woken, last>>
Wake(who) == state = "Running" /\ who \in Parked /\ woken[who] < 2 /\ parked' = [parked EXCEPT ![who] = FALSE] /\ woken' = [woken EXCEPT ![who] = woken[who] + 1] /\ last' = who /\ UNCHANGED state
Halt == state = "Running" /\ Parked = 0..1 /\ state' = "Halted" /\ UNCHANGED <<parked, woken, last>>
Next == (\E who \in Who : Park(who)) \/ (\E who \in Who : Wake(who)) \/ Halt
Spec == Init /\ [][Next]_vars
====
`

// startRefinement runs `oak protocol --conform` on a module that the
// command hands to TLC, with a stand-in for Java.
func startRefinement(t *testing.T, env []string, _ time.Duration) *oakProcess {
	dir := t.TempDir()
	protocol, module, jar := filepath.Join(dir, "slots.oak"), filepath.Join(dir, "SlotsSets.tla"), filepath.Join(dir, "tla2tools.jar")
	for path, text := range map[string]string{protocol: slotsProtocol, module: slotsSets, jar: "a jar\n"} {
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	env = append(env, "OAK_JAVA="+writeStandIn(t, t.TempDir(), "java"), "OAK_TLA2TOOLS_JAR="+jar)
	return startOak(t, t.TempDir(), env, "protocol", "--conform", "Slots", "--against", module, "--out-dir", filepath.Join(dir, "refinement"), protocol)
}

// The calls, as the rows and the table of the commands name them.
const (
	callRunnerCompiler = "the C compiler of the Metal runner"
	callRunnerProbe    = "the Metal runner asked for a device"
	callRunnerCheck    = "the Metal runner checking kernels"
	callRunnerName     = "the Metal runner asked for the device's name"
	callRunnerLaunch   = "the Metal runner launching a kernel"
	callJavaVersion    = "Java asked for its version"
	callTLC            = "TLC"
	callLean           = "Lean"
	callDriverVersion  = "the C driver asked for its version"
)

// startMetalTest runs `oak test` on a package with a launch, with a home
// of its own, as startMetalCheck runs a build. The test program is built
// with the C compiler of the test's own path, by name, so that the `cc`
// the command finds on its path is the runner's alone.
func startMetalTest(runner bool) func(t *testing.T, env []string, limit time.Duration) *oakProcess {
	return func(t *testing.T, env []string, _ time.Duration) *oakProcess {
		home := t.TempDir()
		env = append(env, "HOME="+home, "OAKCACHE=off")
		args := []string{"test"}
		if runner {
			writeStandIn(t, metalRunnerDir(t, home), "oak_metal_run")
		} else {
			compiler, err := exec.LookPath("cc")
			if err != nil {
				t.Skip("no C compiler on the path")
			}
			tools := t.TempDir()
			writeStandIn(t, tools, "cc")
			env = append(env, "PATH="+tools+string(os.PathListSeparator)+os.Getenv("PATH"))
			args = append(args, "--cc", compiler)
		}
		return startOak(t, t.TempDir(), env, append(args, "--run", "LaunchRelu", kernelPackage(t))...)
	}
}

var outsidePlaces = []outsidePlace{
	// The Metal runner (codegen/metal/gpu): the C compiler that builds
	// it, its probe of the device when it is first asked for, its check
	// of a package's kernels, its probe for the device's name, and a
	// launch. A build reaches the first four, and a test with a launch
	// all but the check.
	{command: "build", call: callRunnerCompiler, at: "-fobjc-arc", nth: 1, start: startMetalCheck(false), needs: onDarwin},
	{command: "build", call: callRunnerProbe, at: "--probe", nth: 1, start: startMetalCheck(true), needs: onDarwin},
	{command: "build", call: callRunnerCheck, at: "--check", nth: 1, start: startMetalCheck(true), needs: onDarwin},
	{command: "build", call: callRunnerName, at: "--probe", nth: 2, start: startMetalCheck(true), needs: onDarwin},
	{command: "test", call: callRunnerCompiler, at: "-fobjc-arc", nth: 1, start: startMetalTest(false), needs: onDarwin},
	{command: "test", call: callRunnerProbe, at: "--probe", nth: 1, start: startMetalTest(true), needs: onDarwin},
	{command: "test", call: callRunnerName, at: "--probe", nth: 2, start: startMetalTest(true), needs: onDarwin},
	{command: "test", call: callRunnerLaunch, at: "launch.json", nth: 1, start: startMetalTest(true), needs: onDarwin},
	// Java and TLC, for a module outside the normal form
	// (compiler/protocol_refine.go).
	{command: "protocol", call: callJavaVersion, at: "-version", nth: 1, start: startRefinement, silent: true},
	{command: "protocol", call: callTLC, at: "tlc2.TLC", nth: 1, start: startRefinement, silent: true},
	// Lean, for `:lean check` in a session (repl/leancheck.go).
	{command: "repl", call: callLean, at: "env lean", nth: 1, start: func(t *testing.T, env []string, _ time.Duration) *oakProcess {
		tools, lean := t.TempDir(), t.TempDir()
		writeStandIn(t, tools, "lake")
		if err := os.WriteFile(filepath.Join(lean, "lakefile.toml"), []byte("name = \"stand-in\"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		env = append(env, "PATH="+tools+string(os.PathListSeparator)+os.Getenv("PATH"), "OAK_LEAN_DIR="+lean)
		command := startOak(t, t.TempDir(), env, "repl")
		if _, err := fmt.Fprintf(command.stdin, ":lean check %s\n", filepath.Join(t.TempDir(), "obligations.lean")); err != nil {
			t.Fatal(err)
		}
		return command
	}},
	// The C driver of the solver's build, asked for its version where it
	// is the platform's compiler launcher (oakSolverCCReport). A launcher
	// starts the tool of the developer directory that its environment
	// names; the row names a directory of its own there, for the command
	// alone, whose tool is the stand-in.
	{command: "prove", call: callDriverVersion, at: "--version", nth: 1, limited: true, needs: func() string {
		if _, reason := compilerLauncher(); reason != "" {
			return reason
		}
		return ""
	}, start: func(t *testing.T, env []string, limit time.Duration) *oakProcess {
		launcher, _ := compilerLauncher()
		developer := t.TempDir()
		writeStandIn(t, filepath.Join(developer, "usr", "bin"), launcherTool)
		file := filepath.Join(t.TempDir(), "law.oak")
		if err := os.WriteFile(file, []byte(solverLaw), 0o644); err != nil {
			t.Fatal(err)
		}
		args := []string{"prove", "--solver", "self"}
		if limit != 0 {
			args = append(args, "--timeout", limit.String())
		}
		env = append(env, "DEVELOPER_DIR="+developer, "OAK_CC="+launcher, "OAKPROOFCACHE=off")
		return startOak(t, t.TempDir(), env, append(args, file)...)
	}},
}

// launcherTool is the tool that the platform's compiler launcher starts
// from a developer directory.
const launcherTool = "xcrun"

// compilerLauncher is the C compiler of the path where it is the
// platform's compiler launcher (oakSolverCCLauncher), or why there is
// none.
func compilerLauncher() (string, string) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		return "", "no C compiler on the path"
	}
	if !oakSolverCCLauncher(cc) {
		return "", "the C compiler of the path is no compiler launcher"
	}
	return cc, ""
}

// heldProgram starts the place's command and returns it with the process
// of the program it started, once that program waits: 0 when the command
// ended first, which only a limit that was too short for the machine does.
func (place outsidePlace) heldProgram(t *testing.T, limit time.Duration) (*oakProcess, int) {
	t.Helper()
	started := t.TempDir()
	life, _ := lifeOfStandIns(t)
	env := []string{
		standInDirEnv + "=" + started, standInAtEnv + "=" + place.at, standInNthEnv + "=" + strconv.Itoa(place.nth),
		standInLifeEnv + "=" + strconv.Itoa(int(life/time.Second)),
	}
	command := place.start(t, env, limit)
	waiting := func() int {
		entries, err := os.ReadDir(started)
		if err != nil {
			t.Fatal(err)
		}
		for _, entry := range entries {
			if pid, err := strconv.Atoi(entry.Name()); err == nil {
				return pid
			}
		}
		return 0
	}
	deadline := time.Now().Add(startLimit)
	for {
		if pid := waiting(); pid != 0 {
			t.Cleanup(func() { _ = syscall.Kill(pid, syscall.SIGKILL) })
			// For the check that nothing is left running: the
			// watchdog as well.
			command.descendants()
			return command, pid
		}
		select {
		case <-command.exited:
			return command, waiting()
		case <-time.After(10 * time.Millisecond):
		}
		if time.Now().After(deadline) {
			t.Fatalf("the command did not start its program (%s) within %s", place.at, startLimit)
		}
	}
}

// endedWithItsCommand waits for the command to exit and fails the test for
// a program that still runs endLimit after it. It says how long the
// command lived after told, the moment it was told to end, and how long
// its program lived after the command; where the stand-ins were given a
// life, it waits for the program's own end to say so.
func endedWithItsCommand(t *testing.T, command *oakProcess, program int, told time.Time) {
	t.Helper()
	life, asked := lifeOfStandIns(t)
	// A command that does not end is given half a minute, and where the
	// stand-ins were given a life, that life more: such a command ends
	// when its program does.
	patience, watch := 30*time.Second, endLimit
	if asked {
		patience, watch = life+30*time.Second, life+5*time.Second
	}
	select {
	case <-command.exited:
	case <-time.After(patience):
		t.Fatalf("the command is still running %s after it was told to end", patience)
	}
	exited := time.Now()
	for processAlive(program) && time.Since(exited) <= watch {
		time.Sleep(5 * time.Millisecond)
	}
	outlived := time.Since(exited)
	if !told.IsZero() {
		t.Logf("the command ended %s after it was told to, its program %s after the command", exited.Sub(told).Round(time.Millisecond), outlived.Round(time.Millisecond))
	} else {
		t.Logf("the program ended %s after the command", outlived.Round(time.Millisecond))
	}
	if outlived > endLimit {
		t.Errorf("the program the command started still ran %s after the command had exited: nothing ended it but its own end", endLimit)
	}
	if !told.IsZero() && exited.Sub(told) > life/2 {
		t.Errorf("the command lived %s after it was told to end: it waited for its program, which lives %s", exited.Sub(told).Round(time.Millisecond), life)
	}
}

func TestProgramEndsWithTheCommandThatStartedIt(t *testing.T) {
	for _, place := range outsidePlaces {
		for _, c := range endings {
			t.Run(fmt.Sprintf("%s/%s", place.name(), c.sig), func(t *testing.T) {
				if place.needs != nil {
					if reason := place.needs(); reason != "" {
						t.Skip(reason)
					}
				}
				command, program := place.heldProgram(t, 0)
				if program == 0 {
					t.Fatalf("the command ended before it started its program: %s", command.outcome())
				}
				told := command.signal(c.sig)
				endedWithItsCommand(t, command, program, told)
				if status := command.status(); status != c.status {
					t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
				}
				command.nothingLeft()
				if place.silent {
					// The command was ended before it had found anything:
					// it prints no report of a check that it did not make.
					select {
					case <-command.drained:
					case <-time.After(10 * time.Second):
						t.Error("standard output is still open 10 s after the command ended")
					}
					command.mu.Lock()
					printed := strings.Join(command.printed, "\n")
					command.mu.Unlock()
					if printed != "" {
						t.Errorf("the command went on after the signal and printed:\n%s", printed)
					}
				}
			})
		}
		if !place.limited {
			continue
		}
		t.Run(place.name()+"/--timeout", func(t *testing.T) {
			if place.needs != nil {
				if reason := place.needs(); reason != "" {
					t.Skip(reason)
				}
			}
			// The limit has to expire while the program runs; one that
			// expired first, as it can on a slow machine, is tried again
			// doubled.
			for _, limit := range proveLimits {
				command, program := place.heldProgram(t, limit)
				if program != 0 {
					endedWithItsCommand(t, command, program, time.Time{})
				}
				if status := command.status(); status != proveTimeoutStatus {
					t.Fatalf("with --timeout %s the command did not run into the limit (want exit status %d): %s", limit, proveTimeoutStatus, command.outcome())
				}
				command.nothingLeft()
				if program != 0 {
					return
				}
				t.Logf("--timeout %s expired before the command had started its program; trying a longer limit", limit)
			}
			t.Fatalf("the command did not get as far as its program within a limit of %s", proveLimits[len(proveLimits)-1])
		})
	}
}

// The questions the rows hold a program at are ones the tree asks: a row
// that names another would start nothing and say so, and one whose call
// is gone would hold a program of another call.
func TestOutsidePlacesNameTheQuestionsOfTheTree(t *testing.T) {
	asked := map[string][2]string{
		"-fobjc-arc":  {filepath.Join("codegen", "metal", "gpu", "gpu.go"), `"-fobjc-arc"`},
		"--probe":     {filepath.Join("codegen", "metal", "gpu", "gpu.go"), `"--probe"`},
		"--check":     {filepath.Join("codegen", "metal", "gpu", "gpu.go"), `"--check"`},
		"launch.json": {filepath.Join("codegen", "metal", "gpu", "gpu.go"), `"launch.json"`},
		"-version":    {filepath.Join("compiler", "protocol_refine.go"), `"-version"`},
		"tlc2.TLC":    {filepath.Join("compiler", "protocol_refine.go"), `"tlc2.TLC"`},
		"env lean":    {filepath.Join("repl", "leancheck.go"), `"env", "lean"`},
		"--version":   {"oaksolver.go", `"--version"`},
	}
	for _, place := range outsidePlaces {
		question, known := asked[place.at]
		if !known {
			t.Errorf("%s: no source is named for the question %q", place.name(), place.at)
			continue
		}
		text, err := os.ReadFile(question[0])
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(text), question[1]) {
			t.Errorf("%s: %s asks no program %s", place.name(), question[0], question[1])
		}
	}
}

// reached says, for every command of oak that takes signals, which of the
// calls above it reaches: each pair has its rows. A command that reaches
// none starts only the programs that the tests of the signals hold already
// (the C compiler, the program, the solver, the test program).
var reached = map[string][]string{
	"build":    {callRunnerCompiler, callRunnerProbe, callRunnerCheck, callRunnerName},
	"test":     {callRunnerCompiler, callRunnerProbe, callRunnerName, callRunnerLaunch},
	"prove":    {callDriverVersion},
	"protocol": {callJavaVersion, callTLC},
	"repl":     {callLean},
	"run":      nil,
	"install":  nil,
}

// entries are the functions through which the files of a command reach
// the calls: each with the calls it leads to, and the files that call it
// with the command each belongs to ("" for a file of the function's own
// package, which is no command's).
var entries = []struct {
	function string
	calls    []string
	callers  map[string]string
}{
	{"gpu.Available(", []string{callRunnerCompiler, callRunnerProbe}, map[string]string{"build_cmd.go": "build", "testrunner/launches.go": "test"}},
	{"gpu.Runner(", []string{callRunnerCompiler, callRunnerProbe}, nil},
	{"gpu.Device(", []string{callRunnerName}, map[string]string{"build_cmd.go": "build", "testrunner/launches.go": "test"}},
	{"gpu.Check(", []string{callRunnerCheck}, map[string]string{"build_cmd.go": "build"}},
	{"gpu.Run(", []string{callRunnerLaunch}, map[string]string{"testrunner/launches.go": "test"}},
	// `oak protocol --conform` calls the second, which is the first for a
	// directory that may hold the hand-written module; no file of a command
	// calls the first now, and it stays listed for the one that does next.
	{"CheckRefinement(", []string{callJavaVersion, callTLC}, map[string]string{"compiler/protocol_refine.go": ""}},
	{"CheckRefinementBeside(", []string{callJavaVersion, callTLC}, map[string]string{"compiler/protocol_refine.go": "", "internal/protocolcmd/protocolcmd.go": "protocol"}},
	{"RunRefinement(", []string{callJavaVersion, callTLC}, map[string]string{"compiler/protocol_refine.go": ""}},
	{"LocateTLC(", []string{callJavaVersion}, map[string]string{"compiler/protocol_refine.go": ""}},
	{".LeanCheck(", []string{callLean}, map[string]string{"repl/repl.go": "repl"}},
	{"runLean(", []string{callLean}, map[string]string{"repl/leancheck.go": ""}},
	{"oakSolverCCReport(", []string{callDriverVersion}, map[string]string{"oaksolver.go": "prove"}},
	{"oakSolverCCIdentity(", []string{callDriverVersion}, map[string]string{"oaksolver.go": "prove"}},
	{"oakSolverBinary(", []string{callDriverVersion}, map[string]string{"oaksolver.go": "prove", "prove_cmd.go": "prove"}},
	// The solver is asked for by these, and they by the files of `oak
	// prove` alone.
	{"runOakSolver(", []string{callDriverVersion}, map[string]string{"oaksolver.go": "prove", "prove_cmd.go": "prove"}},
	{"runOakSATWithin(", []string{callDriverVersion}, map[string]string{"oaksolver.go": "prove", "prove_evidence.go": "prove", "prove_cert_cli.go": "prove", "prove_sat.go": "prove"}},
	{"runOakClausesWithin(", []string{callDriverVersion}, map[string]string{"oaksolver.go": "prove", "prove_sat.go": "prove"}},
	{"runOakLRAT(", []string{callDriverVersion}, map[string]string{"oaksolver.go": "prove", "prove_evidence.go": "prove", "prove_cert_cli.go": "prove", "prove_sat.go": "prove"}},
}

// listOf reads the names in the first list of a file's text that a
// pattern finds: what stands between its braces, by commas.
func listOf(t *testing.T, file string, pattern *regexp.Regexp) []string {
	t.Helper()
	text, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	found := pattern.FindSubmatch(text)
	if found == nil {
		t.Fatalf("%s has no list that %s finds", file, pattern)
	}
	var names []string
	for _, name := range strings.Split(string(found[1]), ",") {
		if name = strings.Trim(strings.TrimSpace(name), `"`); name != "" {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return names
}

// The rows above are not the ones that happened to be written. The
// signals are the supervisor's own list and the session's; the commands
// are the ones that take signals; each command has a row for every call
// it reaches, at every signal; and the files that call the functions
// which lead to a call are the ones the table knows. A command that gains
// a signal, a call, or a way to a call without a row fails here.
func TestEveryCommandThatTakesSignalsIsEndedAtEveryCallItReaches(t *testing.T) {
	// The signals.
	var taken []string
	for _, c := range endings {
		taken = append(taken, map[syscall.Signal]string{syscall.SIGTERM: "syscall.SIGTERM", syscall.SIGINT: "syscall.SIGINT", syscall.SIGHUP: "syscall.SIGHUP"}[c.sig])
	}
	sort.Strings(taken)
	supervisor := listOf(t, filepath.Join("internal", "childproc", "childproc_unix.go"), regexp.MustCompile(`var endSignals = \[\]os\.Signal\{([^}]*)\}`))
	if strings.Join(supervisor, " ") != strings.Join(taken, " ") {
		t.Errorf("the supervisor takes %v and the rows end a command by %v", supervisor, taken)
	}
	session := listOf(t, filepath.Join("internal", "replcmd", "replcmd.go"), regexp.MustCompile(`range \[\]os\.Signal\{([^}]*)\}`))
	for i, name := range session {
		if name == "os.Interrupt" {
			session[i] = "syscall.SIGINT"
		}
	}
	sort.Strings(session)
	if strings.Join(session, " ") != strings.Join(taken, " ") {
		t.Errorf("a session takes %v and the rows end one by %v", session, taken)
	}

	// The commands: the ones the supervisor is asked to end, and the
	// session, which asks for its signals itself.
	commands := append(listOf(t, "app.go", regexp.MustCompile(`for _, name := range \[\]string\{([^}]*)\}`)), "repl")
	sort.Strings(commands)
	var known []string
	for command := range reached {
		known = append(known, command)
	}
	sort.Strings(known)
	if strings.Join(commands, " ") != strings.Join(known, " ") {
		t.Errorf("the commands that take signals are %v and the table says what %v reach", commands, known)
	}

	// A row for every call a command reaches, and no row for another.
	rows := map[string]bool{}
	for _, place := range outsidePlaces {
		rows[place.name()] = true
		reaches := false
		for _, call := range reached[place.command] {
			reaches = reaches || call == place.call
		}
		if !reaches {
			t.Errorf("the row %s is of a call the table does not say %s reaches", place.name(), place.command)
		}
	}
	for command, calls := range reached {
		for _, call := range calls {
			if !rows[command+"/"+call] {
				t.Errorf("%s reaches %q and has no row for it", command, call)
			}
		}
	}

	// The ways to a call: the files that call each function.
	texts := map[string][]string{}
	for _, path := range linkedGoFiles(t) {
		text, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		var code []string
		for _, line := range strings.Split(string(text), "\n") {
			statement, _, _ := strings.Cut(line, "//")
			code = append(code, statement)
		}
		texts[filepath.ToSlash(path)] = code
	}
	for _, entry := range entries {
		callers := map[string]bool{}
		for path, code := range texts {
			for _, statement := range code {
				if strings.Contains(statement, entry.function) {
					callers[path] = true
					break
				}
			}
		}
		for path := range callers {
			command, known := entry.callers[path]
			if !known {
				t.Errorf("%s calls %s) and the table names no command for it: say which command the file belongs to, and give that command a row for %v", path, entry.function, entry.calls)
				continue
			}
			if command == "" {
				continue
			}
			for _, call := range entry.calls {
				reaches := false
				for _, has := range reached[command] {
					reaches = reaches || has == call
				}
				if !reaches {
					t.Errorf("%s, a file of %s, calls %s) and the table does not say that %s reaches %q", path, command, entry.function, command, call)
				}
			}
		}
		for path := range entry.callers {
			if !callers[path] {
				t.Errorf("the table says %s calls %s) and it does not: take the file off", path, entry.function)
			}
		}
	}
}
