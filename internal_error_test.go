package main

// The internal-error path, end to end (docs/spec/15-diagnostics.md §13.1,
// review item DG-02): a panic in any phase of any command with a compiler
// in it is one OAK-I0001 line that names the phase and the compiler
// version, the internal-error exit status, no Go stack unless
// OAK_BACKTRACE asks for it, and no temporary directory left behind.

import (
	"bytes"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// injectPanicEnv names a phase for the test binary to panic in when it
// stands in for the compiler (TestMain runs main for `build`): the hook of
// TestInternalErrorEndsTheProcess. Only this test file reads it.
const injectPanicEnv = "OAK_TEST_INJECT_PANIC"

func init() {
	// Under go test a compiler panic in any command line test shows its Go
	// stack, as it did before the commands had a boundary; the tests below
	// choose for themselves.
	if os.Getenv(ice.BacktraceEnv) == "" {
		os.Setenv(ice.BacktraceEnv, "1")
	}
	if name := os.Getenv(injectPanicEnv); name != "" {
		for _, phase := range ice.Phases() {
			if phase.String() == name {
				ice.OnEnter(func(entered ice.Phase) {
					if entered == phase {
						panic("injected into " + name)
					}
				})
			}
		}
	}
}

// internalErrorFixture is a set of small valid programs, one per kind of
// argument the commands take.
type internalErrorFixture struct {
	file    string // a single source file
	module  string // a package directory with an oak.mod
	tests   string // a package directory with a *_test.oak file
	laws    string // a law file with one theorem the exhaustive decider decides
	untidy  string // a file `oak fmt` would change
	out     string // where a build writes
	bin     string // $OAKBIN
	scratch string // the temporary directory the command is given
}

func newInternalErrorFixture(t *testing.T) internalErrorFixture {
	t.Helper()
	const program = "main: (): i32 = {\n  k: i32 = 40\n  k + 2\n}\n"
	root := writeTree(t, map[string]string{
		"one/main.oak":      program,
		"module/oak.mod":    "module example.com/app\n",
		"module/main.oak":   "package main\n\n" + program,
		"tests/a_test.oak":  "import(testing)\nTestPass: (): () { test_check(true, u32(1)) }\n",
		"laws/laws.oak":     "low_bit: (x: u8): u8 = x & u8(1)\n\nlow_bit_small: theorem (x: u8) { low_bit(x) <= u8(1) }\n",
		"untidy/untidy.oak": "main: (): i32 = 42   \n\n\n",
		"scratch/.keep":     "",
	})
	if err := os.Remove(filepath.Join(root, "scratch", ".keep")); err != nil {
		t.Fatal(err)
	}
	return internalErrorFixture{
		file:    filepath.Join(root, "one", "main.oak"),
		module:  filepath.Join(root, "module"),
		tests:   filepath.Join(root, "tests"),
		laws:    filepath.Join(root, "laws", "laws.oak"),
		untidy:  filepath.Join(root, "untidy", "untidy.oak"),
		out:     filepath.Join(root, "out"),
		bin:     filepath.Join(root, "bin"),
		scratch: filepath.Join(root, "scratch"),
	}
}

// arguments spells a command line over the fixture's paths: $file,
// $module, $tests, $laws, $untidy and $out in args stand for them.
func (f internalErrorFixture) arguments(args []string) []string {
	paths := strings.NewReplacer("$file", f.file, "$module", f.module, "$tests", f.tests, "$laws", f.laws, "$untidy", f.untidy, "$out", f.out)
	spelled := make([]string, len(args))
	for i, arg := range args {
		spelled[i] = paths.Replace(arg)
	}
	return spelled
}

// isolate gives the commands of one test an empty temporary directory to
// leave empty, no build cache, an install directory of their own, and no
// request for a Go stack.
func (f internalErrorFixture) isolate(t *testing.T) {
	t.Helper()
	for _, name := range []string{"TMPDIR", "TMP", "TEMP"} {
		t.Setenv(name, f.scratch)
	}
	t.Setenv("OAKCACHE", "off")
	t.Setenv("OAKBIN", f.bin)
	t.Setenv(ice.BacktraceEnv, "")
}

// left lists what is in the fixture's temporary directory.
func (f internalErrorFixture) left(t *testing.T) []string {
	t.Helper()
	entries, err := os.ReadDir(f.scratch)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, entry := range entries {
		names = append(names, entry.Name())
	}
	return names
}

// oakVersion is the version `oak --version` prints.
func oakVersion(t *testing.T) string {
	t.Helper()
	code, out := oak(t, "--version")
	version, found := strings.CutPrefix(strings.TrimSpace(out), "oak version ")
	if code != 0 || !found || version == "" {
		t.Fatalf("oak --version: %d\n%s", code, out)
	}
	return version
}

// internalErrorLine checks that out is what a command prints for a panic
// with the given value in the given phase: one `error[OAK-I0001]` line
// that names the phase and the compiler version and asks for a report,
// and nothing else but the native backend's verdict lines when the build
// had reached them.
func internalErrorLine(t *testing.T, out string, phase ice.Phase, value, version string) {
	t.Helper()
	lines := strings.Split(strings.TrimSuffix(out, "\n"), "\n")
	line := lines[len(lines)-1]
	for _, other := range lines[:len(lines)-1] {
		if !strings.HasPrefix(other, "native: ") {
			t.Errorf("the internal error must be the only thing printed, got also %q", other)
		}
	}
	start := "error[OAK-I0001]: internal compiler error in " + phase.String() + ": " + value + " (oak " + version + ", " + runtime.GOOS + "/" + runtime.GOARCH + "); "
	if !strings.HasPrefix(line, start) {
		t.Errorf("the line must start %q, got:\n%s", start, out)
	}
	for _, want := range []string{"this is a bug in the compiler, not in your program", "please report it at https://github.com/SCKelemen/oak/issues", "(OAK_BACKTRACE=1 prints the Go stack)"} {
		if !strings.Contains(line, want) {
			t.Errorf("the line lacks %q:\n%s", want, out)
		}
	}
	for _, trace := range []string{"goroutine ", "panic:", ".go:"} {
		if strings.Contains(out, trace) {
			t.Errorf("the output shows a Go stack (%q) without %s:\n%s", trace, ice.BacktraceEnv, out)
		}
	}
}

// TestInternalErrorInEveryPhase injects a panic into each phase, through
// the hook of ice.Enter, in a command that reaches it. Every phase but the
// driver is covered, and every command with a compiler in it: build, run,
// install, vet, test, prove, fmt, and the single-file mode (the language
// server has its own test, lsp/server/internal_error_test.go).
func TestInternalErrorInEveryPhase(t *testing.T) {
	version := oakVersion(t)
	host := target.Host()
	needsCC := func() string {
		if _, err := toolchain.Resolve(host, toolchain.Options{}, nil, nil); err != nil {
			return "no C compiler for the host: " + err.Error()
		}
		return ""
	}
	needsNativeLane := func() string {
		if host.AsmArch() == "" {
			return "the native backend has no lane for " + host.String()
		}
		return ""
	}
	needsOakLinker := func() string {
		if reason := needsNativeLane(); reason != "" {
			return reason
		}
		if host.OS != target.OSLinux && !(host.OS == target.OSDarwin && host.Arch == target.ArchArm64) {
			return "the Oak linker writes no executable for " + host.String()
		}
		return ""
	}
	// In args, $file, $module, $tests, $laws, $untidy and $out stand for
	// the fixture's paths. scratch are the prefixes of the directories the
	// command has created in the temporary directory when the panic
	// happens: the ones it must remove on the way out.
	cases := []struct {
		name    string
		phase   ice.Phase
		args    []string
		scratch []string
		skip    func() string
	}{
		{"build/module-loading", ice.ModuleLoad, []string{"build", "-o", "$out", "$module"}, nil, nil},
		{"build/parsing", ice.Parse, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/parsing-a-package", ice.Parse, []string{"build", "-o", "$out", "$module"}, nil, nil},
		{"build/elaboration", ice.Elaborate, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/inlining", ice.Inline, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/type-checking", ice.TypeCheck, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/optimization", ice.Optimize, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/native-lowering", ice.NativeLower, []string{"build", "--native", "--verify-fresh", "-o", "$out", "$file"}, nil, needsNativeLane},
		{"build/borrow-checking", ice.BorrowCheck, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/analysis", ice.Analyze, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/lowering", ice.Lower, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/code-generation", ice.Codegen, []string{"build", "-o", "$out", "$file"}, nil, nil},
		{"build/emit-c", ice.Codegen, []string{"build", "--emit-c", "-o", "$out.c", "$file"}, nil, nil},
		{"build/linking", ice.Link, []string{"build", "-o", "$out", "$file"}, []string{"oak-build-"}, needsCC},
		{"build/oak-linker", ice.Link, []string{"build", "--link", "oak", "--verify-fresh", "-o", "$out", "$file"}, nil, needsOakLinker},
		{"build/c-compilation", ice.CCompile, []string{"build", "-o", "$out", "$file"}, []string{"oak-build-"}, needsCC},
		{"run/type-checking", ice.TypeCheck, []string{"run", "$file"}, nil, nil},
		{"run/c-compilation", ice.CCompile, []string{"run", "$file"}, []string{"oak-run-", "oak-build-"}, needsCC},
		{"install/lowering", ice.Lower, []string{"install", "$module"}, nil, nil},
		{"vet/type-checking", ice.TypeCheck, []string{"vet", "$file"}, nil, nil},
		{"vet/borrow-checking", ice.BorrowCheck, []string{"vet", "$module"}, nil, nil},
		{"test/type-checking", ice.TypeCheck, []string{"test", "$tests"}, []string{"oak-test-"}, nil},
		{"test/running-tests", ice.RunTests, []string{"test", "$tests"}, []string{"oak-test-"}, needsCC},
		{"prove/type-checking", ice.TypeCheck, []string{"prove", "--solver", "go", "$laws"}, nil, nil},
		{"prove/theorem-proving", ice.Prove, []string{"prove", "--solver", "go", "$laws"}, nil, nil},
		{"prove/witness-c-compilation", ice.CCompile, []string{"prove", "--solver", "go", "--witness", "$laws"}, []string{"oak-witness-", "oak-build-"}, needsCC},
		{"fmt/parsing", ice.Parse, []string{"fmt", "-l", "$untidy"}, nil, nil},
		{"file/code-generation", ice.Codegen, []string{"$file"}, nil, nil},
	}
	covered := map[ice.Phase]bool{}
	for _, c := range cases {
		covered[c.phase] = true
		t.Run(c.name, func(t *testing.T) {
			if c.skip != nil {
				if reason := c.skip(); reason != "" {
					t.Skip(reason)
				}
			}
			f := newInternalErrorFixture(t)
			f.isolate(t)
			value := "injected into " + c.phase.String()
			entered := false
			var atPanic []string
			remove := ice.OnEnter(func(p ice.Phase) {
				if p == c.phase && !entered {
					entered = true
					atPanic = f.left(t)
					panic(value)
				}
			})
			defer remove()
			args := f.arguments(c.args)
			before := ice.Current()
			code, out := oak(t, args...)
			remove()
			if !entered {
				t.Fatalf("oak %s never entered %s: exit %d\n%s", strings.Join(args, " "), c.phase, code, out)
			}
			if code != cliapp.InternalError {
				t.Errorf("oak %s: exit %d, want %d\n%s", strings.Join(args, " "), code, cliapp.InternalError, out)
			}
			internalErrorLine(t, out, c.phase, value, version)

			// The scratch directories of the command existed when it
			// panicked, and none is left.
			for _, prefix := range c.scratch {
				found := false
				for _, name := range atPanic {
					found = found || strings.HasPrefix(name, prefix)
				}
				if !found {
					t.Errorf("no %s* directory existed when the panic happened (%v): the test no longer checks its removal", prefix, atPanic)
				}
			}
			// A command may hold more than one directory of a kind: a
			// build keeps the C compiler's output in a staging directory
			// (cbuild_staging.go) beside its work directory (cbuild.go),
			// both named oak-build-*. Every entry is of a kind the case
			// names, so a new kind of scratch still fails here until the
			// case lists it and so checks its removal.
			for _, name := range atPanic {
				known := false
				for _, prefix := range c.scratch {
					known = known || strings.HasPrefix(name, prefix)
				}
				if !known {
					t.Errorf("the temporary directory held %s at the panic, which is none of %v", name, c.scratch)
				}
			}
			if left := f.left(t); len(left) != 0 {
				t.Errorf("oak %s left %v in the temporary directory", strings.Join(args, " "), left)
			}
			for _, output := range []string{f.out, f.out + ".c", filepath.Join(f.bin, "app"), strings.TrimSuffix(f.file, ".oak") + ".c"} {
				if _, err := os.Stat(output); !errors.Is(err, os.ErrNotExist) {
					t.Errorf("oak %s wrote %s although it failed (%v)", strings.Join(args, " "), output, err)
				}
			}
			if text, err := os.ReadFile(f.untidy); err != nil || string(text) != "main: (): i32 = 42   \n\n\n" {
				t.Errorf("oak %s changed the file it was formatting: %q, %v", strings.Join(args, " "), text, err)
			}

			// The phase is not left where the panic was.
			if ice.Current() != before {
				t.Errorf("the phase after the command is %v, before it was %v", ice.Current(), before)
			}
		})
	}
	for _, phase := range ice.Phases() {
		if phase != ice.Driver && !covered[phase] {
			t.Errorf("no command above panics in %s: add one", phase)
		}
	}
}

// With OAK_BACKTRACE set the Go stack follows the line, starting at the
// panic; the status and the line are the same.
func TestInternalErrorBacktraceOnRequest(t *testing.T) {
	version := oakVersion(t)
	f := newInternalErrorFixture(t)
	f.isolate(t)
	remove := ice.OnEnter(func(p ice.Phase) {
		if p == ice.TypeCheck {
			panic("injected into type checking")
		}
	})
	defer remove()
	for _, value := range []string{"1", "yes"} {
		t.Setenv(ice.BacktraceEnv, value)
		code, out := oak(t, "vet", f.file)
		line, stack, _ := strings.Cut(out, "\n")
		start := "error[OAK-I0001]: internal compiler error in type checking: injected into type checking (oak " + version + ", "
		if code != cliapp.InternalError || !strings.HasPrefix(line, start) {
			t.Errorf("%s=%s: exit %d, first line %q", ice.BacktraceEnv, value, code, line)
		}
		if !strings.HasPrefix(stack, "\ngoroutine ") || !strings.Contains(stack, "\npanic(") || !strings.Contains(stack, "compiler.Compilation.check") {
			t.Errorf("%s=%s: the Go stack of the checker must follow the line:\n%s", ice.BacktraceEnv, value, out)
		}
	}
	t.Setenv(ice.BacktraceEnv, "0")
	if code, out := oak(t, "vet", f.file); code != cliapp.InternalError || strings.Count(out, "\n") != 1 || strings.Contains(out, "goroutine") {
		t.Errorf("%s=0 must print the line alone: exit %d\n%s", ice.BacktraceEnv, code, out)
	}
}

// A command that does not panic is not changed by the boundary, and its
// last phase does not outlive it.
func TestInternalErrorBoundaryLeavesSuccessAlone(t *testing.T) {
	f := newInternalErrorFixture(t)
	f.isolate(t)
	var entered []ice.Phase
	remove := ice.OnEnter(func(p ice.Phase) { entered = append(entered, p) })
	defer remove()
	before := ice.Current()
	code, out := oak(t, "build", "--emit-c", "-o", f.out+".c", f.file)
	remove()
	if code != 0 || !strings.Contains(out, "Built "+f.file) {
		t.Fatalf("exit %d\n%s", code, out)
	}
	if ice.Current() != before {
		t.Errorf("the phase after a build is %v, before it was %v", ice.Current(), before)
	}
	// The phases of a C build, in the order the pipeline reaches them. A
	// parse inside another phase (the standard library's) is not listed.
	want := []ice.Phase{ice.Driver, ice.Parse, ice.Elaborate, ice.Inline, ice.TypeCheck, ice.Optimize, ice.BorrowCheck, ice.Analyze, ice.Lower, ice.Codegen}
	next := 0
	for _, p := range entered {
		if next < len(want) && p == want[next] {
			next++
		}
	}
	if next != len(want) {
		t.Errorf("a build entered %v; want, in order, %v", entered, want)
	}
}

// reviewProbe is probes2/ice_valid_unit2.oak of the diagnostics review
// (docs/notes/v1-review-2026-11/diagnostics.md, finding 2): a valid
// program, which `oak vet` accepts, whose expression-bodied `caller`
// calls a helper that ends in an assignment.
const reviewProbe = `total: i32 = 0

bump: (n: i32): () = {
  total = total + n
}

caller: (n: i32): () = bump(n)

main: (): i32 = {
  caller(3)
  total - 3
}
`

// The review's reproduction: the inliner asserted the shape of a block it
// had rewritten (compiler/inline.go, an unchecked
// `.(*ast.ExpressionStatement)` in inlineHelpers) and panicked on this
// valid program. The panic reached the user as a Go stack trace with exit
// status 2, and then, once the commands had a boundary, as the internal
// error, which this test pinned while the inliner still panicked.
//
// The inliner now asks the statement what it is, so the program does what
// the review expected of it: `oak build` exits 0 and prints no internal
// error, and the program it builds exits 0 (total - 3). The C emitter is
// asked first, since it runs the inliner and needs no C compiler.
//
// This was the one test in which the compiler raised the panic itself.
// Every other test of the path injects its panic (TestInternalErrorInEveryPhase
// and the tests beside it).
func TestInternalErrorGoneFromTheReviewProbe(t *testing.T) {
	f := newInternalErrorFixture(t)
	f.isolate(t)
	probe := filepath.Join(filepath.Dir(f.file), "probe.oak")
	if err := os.WriteFile(probe, []byte(reviewProbe), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "vet", probe); code != 0 || !strings.Contains(out, "no recorded assumptions") {
		t.Fatalf("the probe is a valid program: oak vet exits %d\n%s", code, out)
	}
	if code, out := oak(t, "build", "--emit-c", "-o", f.out+".c", probe); code != 0 || strings.Contains(out, "OAK-I0001") {
		t.Fatalf("oak build --emit-c: exit %d, want 0 and no internal error\n%s", code, out)
	}
	if _, err := toolchain.Resolve(target.Host(), toolchain.Options{}, nil, nil); err != nil {
		t.Skipf("no C compiler for the host to build and run the probe with: %v", err)
	}
	if code, out := oak(t, "build", "-o", f.out, probe); code != 0 || strings.Contains(out, "OAK-I0001") {
		t.Fatalf("oak build: exit %d, want 0 and no internal error\n%s", code, out)
	}
	if err := exec.Command(f.out).Run(); exitCode(t, err) != 0 {
		t.Fatalf("the program oak build wrote ends with %v, want exit status 0 (total - 3)", err)
	}
	if left := f.left(t); len(left) != 0 {
		t.Errorf("the builds left %v in the temporary directory", left)
	}
}

// The process itself: the test binary stands in for the compiler (TestMain)
// and runs main, so the exit status is the one a shell sees, the line is on
// standard error and nothing is on standard output.
func TestInternalErrorEndsTheProcess(t *testing.T) {
	f := newInternalErrorFixture(t)
	executable, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	// "0" and not the empty string: this file's init turns the stack on in
	// a test binary that is not told otherwise.
	for _, backtrace := range []string{"0", "1"} {
		child := exec.Command(executable, "build", "-o", f.out, f.file)
		child.Env = append(os.Environ(),
			injectPanicEnv+"="+ice.TypeCheck.String(),
			ice.BacktraceEnv+"="+backtrace,
			"TMPDIR="+f.scratch, "TMP="+f.scratch, "TEMP="+f.scratch, "OAKCACHE=off")
		var stdout, stderr bytes.Buffer
		child.Stdout, child.Stderr = &stdout, &stderr
		err := child.Run()
		var exit *exec.ExitError
		if !errors.As(err, &exit) || exit.ExitCode() != cliapp.InternalError {
			t.Fatalf("%s=%q: the process ended with %v, want exit status %d\n%s", ice.BacktraceEnv, backtrace, err, cliapp.InternalError, stderr.String())
		}
		if stdout.Len() != 0 {
			t.Errorf("%s=%q: standard output: %q", ice.BacktraceEnv, backtrace, stdout.String())
		}
		line, stack, _ := strings.Cut(stderr.String(), "\n")
		if !strings.HasPrefix(line, "error[OAK-I0001]: internal compiler error in type checking: injected into type checking (oak ") {
			t.Errorf("%s=%q: first line of standard error %q", ice.BacktraceEnv, backtrace, line)
		}
		switch backtrace {
		case "0":
			if stack != "" {
				t.Errorf("a Go stack without %s:\n%s", ice.BacktraceEnv, stderr.String())
			}
		default:
			if !strings.HasPrefix(stack, "\ngoroutine ") || !strings.Contains(stack, "compiler.Compilation.check") {
				t.Errorf("with %s=1 the Go stack must follow the line:\n%s", ice.BacktraceEnv, stderr.String())
			}
		}
		if left := f.left(t); len(left) != 0 {
			t.Errorf("the process left %v in its temporary directory", left)
		}
	}
}

// The status, the code, the variable and every phase name are documented
// where the user and the specification look for them.
func TestInternalErrorIsDocumented(t *testing.T) {
	status := strconv.Itoa(cliapp.InternalError)
	code, topic := oak(t, "help", "exit-codes")
	if code != 0 || !strings.Contains(topic, "\n  "+status+"   An internal compiler error") || !strings.Contains(topic, "error[OAK-I0001]") || !strings.Contains(topic, ice.BacktraceEnv+"=1") {
		t.Errorf("oak help exit-codes does not document status %s:\n%s", status, topic)
	}
	if code, topic := oak(t, "help", "environment"); code != 0 || !strings.Contains(topic, ice.BacktraceEnv) {
		t.Errorf("oak help environment does not list %s:\n%s", ice.BacktraceEnv, topic)
	}
	t.Setenv(ice.BacktraceEnv, "from-the-test")
	if code, out := oak(t, "env", ice.BacktraceEnv); code != 0 || strings.TrimSpace(out) != "from-the-test" {
		t.Errorf("oak env %s: %d\n%s", ice.BacktraceEnv, code, out)
	}

	tooling, err := os.ReadFile(filepath.Join("docs", "spec", "115-tooling.md"))
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"and " + status + " on an\ninternal compiler error (`15-diagnostics.md` §13.1)", "| `" + ice.BacktraceEnv + "` |"} {
		if !strings.Contains(string(tooling), want) {
			t.Errorf("docs/spec/115-tooling.md lacks %q", want)
		}
	}
	chapter, err := os.ReadFile(filepath.Join("docs", "spec", "15-diagnostics.md"))
	if err != nil {
		t.Fatal(err)
	}
	_, section, found := strings.Cut(string(chapter), "### 13.1 A compiler panic (`OAK-I0001`)")
	if !found {
		t.Fatal("docs/spec/15-diagnostics.md has no section 13.1 on compiler panics")
	}
	section, _, _ = strings.Cut(section, "\n## ")
	prose := strings.Join(strings.Fields(section), " ")
	for _, want := range []string{"**Exit status " + status + "**", "`" + ice.BacktraceEnv + "`", ice.ReportURL, "error[OAK-I0001]: internal compiler error in <phase>: <what failed> (oak <version>, <os>/<arch>);"} {
		if !strings.Contains(prose, want) {
			t.Errorf("docs/spec/15-diagnostics.md section 13.1 lacks %q", want)
		}
	}
	for _, phase := range ice.Phases() {
		if name := strings.TrimPrefix(phase.String(), "the "); !strings.Contains(prose, name) {
			t.Errorf("docs/spec/15-diagnostics.md section 13.1 does not name the phase %q", name)
		}
	}
}
