//go:build darwin || linux

package main

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen/metal/gpu"
)

// A command that is ended where it makes a scratch path leaves nothing
// (docs/spec/115-tooling.md section 1, "Signals"; internal/childproc).
//
// Found on 2026-12-04: `oak prove --solver self --timeout 3s` left an
// oak-build-* directory once in some hundreds of runs. The command made
// the directory and recorded it for removal in two steps, and the process
// that ends removes what is recorded and exits: a directory made after
// that sweep had begun, or between the two steps, stayed. How often
// depended on how long the command's own compilation took beside the
// limit, so no test that waits for a moment shows it.
//
// These tests wait for no moment. The command is this test binary run as
// oak, and it is held at a point of its own code (scratch_hold_test.go):
//
//   - made: the path exists and the command's next instruction has not
//     run. The command is ended there.
//   - making: the command is about to make the path. It is ended there,
//     and let go only when the process has removed what it had recorded;
//     the process then exits once the command has made the path or has
//     been stopped from making it.
//   - resumed: the command is ended where the path has been made, and let
//     go when the process has removed the path with what else it had
//     recorded; the process exits once the command has gone as far as it
//     gets. What the command does next with the path, such as making
//     something by name in it, must not make the path again.
//
// Each row is a place where a command makes a scratch path, with a
// command line that reaches it.

// A scratchPlace is one place of a command that makes a scratch path.
type scratchPlace struct {
	name string
	// pattern is the pattern the place gives childproc, and nth which of
	// the command's paths of that pattern the place makes, from one.
	pattern string
	nth     int
	// start starts the command with env added and limit, if it is not
	// zero, as its --timeout. It returns the command and the directories
	// outside its temporary directory where the place puts its path.
	start func(t *testing.T, env []string, limit time.Duration) (*oakProcess, []string)
	// limited is set for a command that takes --timeout.
	limited bool
	// needs says why the place cannot be reached on this machine, or
	// nothing.
	needs func() string
	// holds are the kinds of hold the place is ended at; every kind,
	// where there is none.
	holds []string
}

// scratchHolds are the kinds of hold a place is ended at.
var scratchHolds = []string{holdMade, holdMaking, holdResumed}

// startBuildForScratch runs `oak build` with a C compiler that finishes at
// once and the build cache as cache says.
func startBuildForScratch(cache func(t *testing.T) string) func(t *testing.T, env []string, limit time.Duration) (*oakProcess, []string) {
	return func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		app := writeApp(t, "wait", waitingProgram)
		outputs := t.TempDir()
		store := cache(t)
		env = append(env, "OAK_CC="+quickCompiler(t), "OAKCACHE="+store)
		watched := []string{outputs}
		if store != "off" {
			watched = append(watched, store)
		}
		return startOak(t, t.TempDir(), env, "build", "-o", filepath.Join(outputs, "out"), app), watched
	}
}

func cacheOff(*testing.T) string { return "off" }

func cacheOfItsOwn(t *testing.T) string { return t.TempDir() }

// startPrivateSolverForScratch runs `oak prove --solver self` where the
// command builds a solver for this run alone (startPrivateSolverBuild).
func startPrivateSolverForScratch(t *testing.T, env []string, limit time.Duration) (*oakProcess, []string) {
	file := filepath.Join(t.TempDir(), "law.oak")
	if err := os.WriteFile(file, []byte(solverLaw), 0o644); err != nil {
		t.Fatal(err)
	}
	args := []string{"prove", "--solver", "self"}
	if limit != 0 {
		args = append(args, "--timeout", limit.String())
	}
	env = append(env, "OAKPROOFCACHE=off", "OAK_CC="+slowCompiler(t))
	return startOak(t, t.TempDir(), env, append(args, file)...), nil
}

// scratchStandIn is the solver that never answers, built once for the rows
// that need a solver in the cache (newSilentSolver): the test that runs
// the rows sets it.
var scratchStandIn *silentSolver

// startSilentSolverForScratch runs `oak prove` with args where the command
// finds a solver in its cache and starts it: the stand-in that never
// answers.
func startSilentSolverForScratch(args ...string) func(t *testing.T, env []string, limit time.Duration) (*oakProcess, []string) {
	return func(t *testing.T, env []string, limit time.Duration) (*oakProcess, []string) {
		standIn := scratchStandIn
		command := append([]string{"prove"}, args...)
		if limit != 0 {
			command = append(command, "--timeout", limit.String())
		}
		return startOak(t, t.TempDir(), append(env, standIn.env...), append(command, standIn.laws)...), nil
	}
}

var scratchPlaces = []scratchPlace{
	{name: "build/staging directory", pattern: "oak-build-", nth: 1, start: startBuildForScratch(cacheOff)},
	{name: "build/work directory", pattern: "oak-build-", nth: 2, start: startBuildForScratch(cacheOff)},
	{name: "build/delivery beside the output", pattern: ".oak-*.tmp", nth: 1, start: startBuildForScratch(cacheOff)},
	{name: "build/cache entry", pattern: ".entry-", nth: 1, start: startBuildForScratch(cacheOfItsOwn)},
	{name: "run/work directory", pattern: "oak-run-", nth: 1, start: func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		app := writeApp(t, "wait", waitingProgram)
		return startOak(t, t.TempDir(), append(env, "OAK_CC="+quickCompiler(t), "OAKCACHE=off"), "run", app), nil
	}},
	{name: "test/build directory", pattern: "oak-test-*", nth: 1, start: func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		pkg := signalTestPackage(t, slowTestSource)
		return startOak(t, t.TempDir(), append(env, "OAKCACHE=off"), "test", "--build-timeout", "30m", "--cc", unfinishedCompiler(t, false), pkg), nil
	}},
	// The entry of the solver is made by name in the private directory
	// (oakSolverCachedBinary): resumed, the command must not make the
	// directory again.
	{name: "prove/private solver directory", pattern: "oak-solver-", nth: 1, start: startPrivateSolverForScratch, limited: true},
	{name: "prove/private solver build", pattern: "build-", nth: 1, start: startPrivateSolverForScratch, limited: true},
	{name: "prove/private solver staging directory", pattern: "oak-build-", nth: 1, start: startPrivateSolverForScratch, limited: true},
	{name: "prove/private solver work directory", pattern: "oak-build-", nth: 2, start: startPrivateSolverForScratch, limited: true},
	// What `oak prove` makes beside its solver: the copy of the law file
	// that the prover written in Oak reads, the file its workers are
	// canceled through, and the directories of the two kinds of witness.
	{name: "prove/source snapshot", pattern: "oak-prove-source-", nth: 1, start: startPrivateSolverForScratch, limited: true},
	{name: "prove/cancellation file", pattern: "oak-cancel-*", nth: 1, start: startSilentSolverForScratch(), limited: true},
	{name: "prove/witness directory of the shell", pattern: "oak-witness-", nth: 1, start: startSilentSolverForScratch("--solver", "self", "--witness"), limited: true},
	{name: "prove/witness directory", pattern: "oak-witness-", nth: 1, limited: true, start: func(t *testing.T, env []string, limit time.Duration) (*oakProcess, []string) {
		file := filepath.Join(t.TempDir(), "law.oak")
		if err := os.WriteFile(file, []byte(solverLaw), 0o644); err != nil {
			t.Fatal(err)
		}
		args := []string{"prove", "--witness"}
		if limit != 0 {
			args = append(args, "--timeout", limit.String())
		}
		env = append(env, "OAK_CC="+quickCompiler(t), "OAKCACHE=off", "OAKPROOFCACHE=off")
		return startOak(t, t.TempDir(), env, append(args, file)...), nil
	}},
	// What a build keeps in the cache beside its entry: the manifest of
	// the front end, and the memo of the compiler's own digest.
	{name: "build/front-end manifest", pattern: ".frontend-", nth: 1, start: startBuildForScratch(cacheOfItsOwn)},
	{name: "build/digest memo", pattern: ".self-", nth: 1, start: startBuildForScratch(cacheOfItsOwn)},
	// The files a result of `oak test` is written through: the replay
	// artifact of a failing property, beside the sources, and the state of
	// a campaign.
	{name: "test/replay artifact", pattern: ".pending-*", nth: 1, start: func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		pkg := signalTestPackage(t, failingPropertySource)
		return startOak(t, t.TempDir(), append(env, "OAKCACHE=off"), "test", "--timeout", "30m", "--build-timeout", "30m", pkg), []string{pkg}
	}},
	{name: "test/campaign state", pattern: ".campaign-*", nth: 1, start: func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		pkg := signalTestPackage(t, passingPropertySource)
		state := filepath.Join(t.TempDir(), "campaign")
		return startOak(t, t.TempDir(), append(env, "OAKCACHE=off"), "test", "--timeout", "30m", "--build-timeout", "30m", "--workers", "2", "--runs", "1000000", "--campaign", state, pkg), []string{state}
	}},
	// The directory in which a session has Lean check its statements
	// (`:lean check`). A session that is let go behind the sweep reads its
	// next line and makes no call that says how far it got, so it is not
	// ended at that hold.
	{name: "repl/Lean check directory", pattern: "oak-lean-trust-", nth: 1, holds: []string{holdMade, holdMaking}, start: func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		tools, lean := t.TempDir(), t.TempDir()
		if err := os.WriteFile(filepath.Join(tools, "lake"), []byte("#!/bin/sh\nexit 0\n"), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(lean, "lakefile.toml"), []byte("name = \"stand-in\"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		env = append(env, "PATH="+tools+string(os.PathListSeparator)+os.Getenv("PATH"), "OAK_LEAN_DIR="+lean)
		command := startOak(t, t.TempDir(), env, "repl")
		if _, err := fmt.Fprintf(command.stdin, ":lean check %s\n", filepath.Join(t.TempDir(), "obligations.lean")); err != nil {
			t.Fatal(err)
		}
		return command, nil
	}},
	// The file a verdict of the native lane is written through, in the
	// verdict cache.
	{name: "build/native verdict", pattern: "*.tmp", nth: 1, start: func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		app := writeApp(t, "wait", waitingProgram)
		verdicts := t.TempDir()
		env = append(env, "OAK_CC="+quickCompiler(t), "OAKCACHE=off", "OAKPROOFCACHE="+verdicts)
		return startOak(t, t.TempDir(), env, "build", "--native", "-o", filepath.Join(t.TempDir(), "out"), app), []string{verdicts}
	}},
	// The directories of a Metal check and of a Metal run, where the
	// machine has a device (docs/spec/56-kernels.md section 9).
	{name: "build/Metal check directory", pattern: "oak-metal-check-", nth: 1, needs: gpu.Available, start: func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		pkg := kernelPackage(t)
		outputs := t.TempDir()
		env = append(env, "OAK_CC="+quickCompiler(t), "OAKCACHE=off")
		return startOak(t, t.TempDir(), env, "build", "--metal", filepath.Join(outputs, "kernels.metal"), "--metal-check", "-o", filepath.Join(outputs, "out"), pkg), nil
	}},
	{name: "test/Metal run directory", pattern: "oak-metal-run-", nth: 1, needs: gpu.Available, start: func(t *testing.T, env []string, _ time.Duration) (*oakProcess, []string) {
		return startOak(t, t.TempDir(), append(env, "OAKCACHE=off"), "test", "--run", "LaunchRelu", kernelPackage(t)), nil
	}},
}

// kernelPackage writes a package with a kernel and a test that launches
// it.
func kernelPackage(t *testing.T) string {
	t.Helper()
	dir := filepath.Join(t.TempDir(), "kernels")
	if err := os.Mkdir(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	for name, text := range map[string]string{
		"kernels.oak": `package main
clamp_relu: (x: f32): f32 = x < 0.0 ? 0.0 | x
relu: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {
  gid < len(y) ? { y[gid] = clamp_relu(x[gid]) }
}
main: (): i32 = 0
`,
		"a_test.oak": `package main
import(testing)
LaunchRelu: (): () {
  x: [4]f32 = [-1.0, 2.0, -3.0, 4.0]
  y: [4]f32 = [0.0, 0.0, 0.0, 0.0]
  test_launch(relu, 4, view(&x), span(&y))
  test_check(y[0] == 0.0 && y[1] == 2.0 && y[2] == 0.0 && y[3] == 4.0, u32(1))
}
`,
		"oak.mod": "module example.com/launch\noak 0.1.0\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// scratchLeft lists what is named as pattern names a path below the
// directories.
func scratchLeft(t *testing.T, pattern string, directories []string) []string {
	t.Helper()
	var left []string
	for _, directory := range directories {
		err := filepath.WalkDir(directory, func(path string, entry fs.DirEntry, err error) error {
			if err != nil {
				return nil
			}
			if path != directory && scratchNamed(pattern, entry.Name()) {
				left = append(left, path)
			}
			return nil
		})
		if err != nil {
			t.Fatal(err)
		}
	}
	return left
}

// heldAt starts the place's command with a hold of a kind and reports
// whether the command got there: false when it ended first, which only a
// limit that was too short for the machine does.
func (place scratchPlace) heldAt(t *testing.T, point string, limit time.Duration) (command *oakProcess, watched []string, held bool) {
	t.Helper()
	marker := filepath.Join(t.TempDir(), "held")
	env := []string{
		fmt.Sprintf("%s=%s %d %s", scratchHoldEnv, point, place.nth, place.pattern),
		scratchHeldEnv + "=" + marker,
	}
	command, watched = place.start(t, env, limit)
	deadline := time.Now().Add(startLimit)
	for {
		if _, err := os.Stat(marker); err == nil {
			// For the check that nothing is left running.
			command.descendants()
			return command, watched, true
		}
		select {
		case <-command.exited:
			if _, err := os.Stat(marker); err == nil {
				return command, watched, true
			}
			return command, watched, false
		case <-time.After(10 * time.Millisecond):
		}
		if time.Now().After(deadline) {
			t.Fatalf("the command did not get to where it makes %s within %s", place.pattern, startLimit)
		}
	}
}

// nothingOfScratch checks that the command left no process, nothing in its
// temporary directory and nothing of the place's pattern where the place
// puts its path.
func (place scratchPlace) nothingOfScratch(t *testing.T, command *oakProcess, watched []string) {
	t.Helper()
	command.nothingLeft()
	if left := scratchLeft(t, place.pattern, watched); len(left) != 0 {
		t.Errorf("left beside what the command writes: %v", left)
	}
}

func TestCommandEndedWhereItMakesScratchLeavesNothing(t *testing.T) {
	scratchStandIn = newSilentSolver(t)
	for _, place := range scratchPlaces {
		holds := scratchHolds
		if place.holds != nil {
			holds = place.holds
		}
		for _, point := range holds {
			for _, c := range interruptions {
				t.Run(fmt.Sprintf("%s/%s/%s", place.name, point, c.sig), func(t *testing.T) {
					if place.needs != nil {
						if reason := place.needs(); reason != "" {
							t.Skip(reason)
						}
					}
					command, watched, held := place.heldAt(t, point, 0)
					if !held {
						t.Fatalf("the command ended before it made %s: %s", place.pattern, command.outcome())
					}
					command.signal(c.sig)
					if status := command.status(); status != c.status {
						t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
					}
					place.nothingOfScratch(t, command, watched)
				})
			}
			if !place.limited {
				continue
			}
			t.Run(fmt.Sprintf("%s/%s/--timeout", place.name, point), func(t *testing.T) {
				// The limit has to expire while the command is held, which
				// it does once the command has got there: a limit that
				// expired first, as it can on a slow machine, is tried
				// again doubled.
				for _, limit := range proveLimits {
					command, watched, held := place.heldAt(t, point, limit)
					// heldAt returns as soon as the command is held, while
					// its own timer ends it at start+limit: allow the limit
					// and then the grace status gives a signal.
					if status := command.statusWithin(limit + 30*time.Second); status != proveTimeoutStatus {
						t.Fatalf("with --timeout %s the command did not run into the limit (want exit status %d): %s", limit, proveTimeoutStatus, command.outcome())
					}
					place.nothingOfScratch(t, command, watched)
					if held {
						return
					}
					t.Logf("--timeout %s expired before the command made %s; trying a longer limit", limit, place.pattern)
				}
				t.Fatalf("the command did not get as far as making %s within a limit of %s", place.pattern, proveLimits[len(proveLimits)-1])
			})
		}
	}
}

// The patterns of the rows are the ones the commands give childproc: a row
// whose pattern no place uses would hold nothing and pass.
func TestScratchPlacesNameThePatternsOfTheTree(t *testing.T) {
	// The file that gives childproc a path of the pattern, with how it
	// writes the pattern where that is not the pattern in quotes.
	sources := map[string][2]string{
		"oak-build-":        {"cbuild.go"},
		".oak-*.tmp":        {filepath.Join("buildcache", "staging.go")},
		".entry-":           {filepath.Join("buildcache", "buildcache.go")},
		"oak-run-":          {"run_cmd.go"},
		"oak-test-*":        {filepath.Join("testrunner", "native.go")},
		"oak-solver-":       {"oaksolver.go"},
		"build-":            {"oaksolver.go"},
		"*.tmp":             {filepath.Join("compiler", "verdict_cache.go"), `key+".*.tmp"`},
		"oak-metal-check-":  {filepath.Join("codegen", "metal", "gpu", "gpu.go")},
		"oak-metal-run-":    {filepath.Join("codegen", "metal", "gpu", "gpu.go")},
		"oak-lean-trust-":   {filepath.Join("repl", "leancheck.go")},
		"oak-prove-source-": {"prove_cmd.go"},
		"oak-cancel-*":      {"oaksolver.go"},
		"oak-witness-":      {"prove_cmd.go"},
		".frontend-":        {filepath.Join("buildcache", "frontend.go")},
		".self-":            {filepath.Join("buildcache", "frontend.go")},
		".pending-*":        {filepath.Join("testrunner", "engine.go")},
		".campaign-*":       {filepath.Join("testrunner", "campaign.go")},
	}
	for _, place := range scratchPlaces {
		source, known := sources[place.pattern]
		if !known {
			t.Errorf("%s: no source is named for the pattern %q", place.name, place.pattern)
			continue
		}
		written := source[1]
		if written == "" {
			written = fmt.Sprintf("%q", place.pattern)
		}
		text, err := os.ReadFile(source[0])
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(text), "Scratch("+written) && !strings.Contains(string(text), ", "+written+")") {
			t.Errorf("%s: %s gives childproc no path of the pattern %q", place.name, source[0], place.pattern)
		}
	}
}

// The points a test holds a command at are in the product, and nothing of
// the product sets one: the oak command runs with childproc.TestPoint nil.
// No file of the tree but a test names it, and the package that declares
// it does not assign it.
func TestNoCommandSetsATestPoint(t *testing.T) {
	declaring := filepath.Join("internal", "childproc", "childproc.go")
	files := 0
	err := filepath.WalkDir(".", func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if path != "." && strings.HasPrefix(entry.Name(), ".") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(path, ".go") || strings.HasSuffix(path, "_test.go") {
			return nil
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		files++
		for number, line := range strings.Split(string(text), "\n") {
			if !strings.Contains(line, "TestPoint") {
				continue
			}
			if path != declaring {
				t.Errorf("%s:%d names the tests' point: %s", path, number+1, strings.TrimSpace(line))
				continue
			}
			code, _, _ := strings.Cut(line, "//")
			if at := strings.Index(code, "TestPoint"); at >= 0 {
				rest := strings.TrimSpace(code[at+len("TestPoint"):])
				if strings.HasPrefix(rest, "=") && !strings.HasPrefix(rest, "==") {
					t.Errorf("%s:%d sets the tests' point: %s", path, number+1, strings.TrimSpace(line))
				}
			}
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if files < 100 {
		t.Fatalf("read %d Go files of the tree, which is not the tree", files)
	}
}
