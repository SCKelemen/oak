package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// `oak build` and `oak test` compile generated C in one dialect
// (docs/spec/90-backend.md section 2b), so a test exercises the program
// that ships. A stand-in compiler records the arguments of both compiles
// of one package and passes them on: every flag that selects a standard or
// a code-generation option (-std=, -f...) is the same in both and is the
// toolchain's one list. The package is the review's: settle never returns
// for 3, so its test times out, and the program built at each optimization
// level that could delete the loop is still running when it is stopped.
// With `oak test` on -std=c11 the test passed while the built program
// never returned. The rule that a loop is never assumed to terminate rests
// on the standard the dialect selects; this test pins it for the flags the
// two drivers pass.
func TestBuildAndTestShareTheCDialect(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the stand-in compiler is a shell script")
	}
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	tools := t.TempDir()
	record := filepath.Join(tools, "argv")
	standIn := filepath.Join(tools, "cc")
	script := "#!/bin/sh\n{ for arg in \"$@\"; do printf '%s\\n' \"$arg\"; done; printf '\\n'; } >> \"" + record + "\"\nexec \"" + cc + "\" \"$@\"\n"
	if err := os.WriteFile(standIn, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("OAK_CC", standIn) // the build's compiler, and `oak test --cc`'s variable
	t.Setenv("OAK_CFLAGS", "")
	t.Setenv("OAKCACHE", "off")
	pkg := writeTree(t, map[string]string{
		"settle.oak": `// Halve until 1. Bug: an odd value above 1 never changes, so the loop never ends.
settle: (x: u32): u32 {
  v: u32 = x
  while v != u32(1) {
    v = v % u32(2) == u32(0) ? v / u32(2) | v
  }
  u32(1)
}

main: (): i32 {
  settle(u32(3)) == u32(1) ? i32(0) | i32(1)
}
`,
		"settle_test.oak": `import(testing)

TestSettleOdd: (): () {
  test_check_eq_u32(settle(u32(3)), u32(1), u32(1))
}
`,
	})

	levels := []string{"1", "2", "3"}
	t.Cleanup(func() { cOptLevel = defaultOptLevel() })
	returned := make(chan string, len(levels))
	var programs []*exec.Cmd
	for _, level := range levels {
		binary := filepath.Join(t.TempDir(), "settle")
		if code, out := oak(t, "build", "--opt", level, "-o", binary, filepath.Join(pkg, "settle.oak")); code != 0 {
			t.Fatalf("oak build --opt %s: exit %d\n%s", level, code, out)
		}
		program := exec.Command(binary)
		if err := program.Start(); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = program.Process.Kill() })
		programs = append(programs, program)
		go func() {
			// Only a program that returned counts, not one that was killed.
			if program.Wait(); program.ProcessState != nil && program.ProcessState.Exited() {
				returned <- level
			}
		}()
	}
	select {
	case level := <-returned:
		t.Errorf("the program built with --opt %s returned: settle(3) never does", level)
	case <-time.After(3 * time.Second):
	}
	for _, program := range programs {
		_ = program.Process.Kill()
	}

	// Five seconds: long enough that a test returning at once, the defect,
	// is not starved into the expected timeout on a loaded machine.
	code, out := oak(t, "test", "--timeout", "5s", pkg)
	if code != 1 || !strings.Contains(out, "FAIL") || !strings.Contains(out, "liveness: timeout") {
		t.Errorf("oak test must fail the test of a function that never returns with a timeout: exit %d\n%s", code, out)
	}

	data, err := os.ReadFile(record)
	if err != nil {
		t.Fatal(err)
	}
	// One compile per source name: program.c is the build's, test.c the
	// harness's (the stand-in also sees the runner ask its version).
	compiles := map[string][][]string{}
	for _, invocation := range strings.Split(strings.TrimSuffix(string(data), "\n\n"), "\n\n") {
		args := strings.Split(invocation, "\n")
		for _, arg := range args {
			if name := filepath.Base(arg); name == "program.c" || name == "test.c" {
				compiles[name] = append(compiles[name], args)
			}
		}
	}
	semantic := func(args []string) []string {
		var flags []string
		for _, arg := range args {
			switch arg {
			case "-framework", "-ffunction-sections", "-fdata-sections":
				// A linker input, and the sections a build's dead strip
				// works on outside Darwin: no code-generation option.
				continue
			}
			if strings.HasPrefix(arg, "-std=") || strings.HasPrefix(arg, "-f") {
				flags = append(flags, arg)
			}
		}
		return flags
	}
	builds, tests := compiles["program.c"], compiles["test.c"]
	if len(builds) != len(levels) || len(tests) != 1 {
		t.Fatalf("expected %d compiles of program.c and one of test.c, recorded:\n%s", len(levels), data)
	}
	want := toolchain.SemanticFlags()
	if len(want) < 2 || !strings.HasPrefix(want[0], "-std=") {
		t.Fatalf("the dialect must name a standard first: %v", want)
	}
	// On a host whose compilers probe the stack on request, both drivers
	// ask, before the dialect (docs/spec/90-backend.md section 2c): a test
	// runs the frames the built program has.
	want = append(toolchain.StackProbeFlags(target.Host()), want...)
	for i, build := range builds {
		if got := semantic(build); !slices.Equal(got, want) || !slices.Contains(build, "-O"+levels[i]) {
			t.Errorf("oak build --opt %s compiled with %v, want the dialect %v at -O%s", levels[i], build, want, levels[i])
		}
	}
	if got := semantic(tests[0]); !slices.Equal(got, want) {
		t.Errorf("oak test compiled with %v, want the dialect %v", got, want)
	}
}

// A build-cache hit starts no C compiler (docs/spec/115-tooling.md section
// 3.1: a hit copies the cached binary). `oak build` and `oak run` of an
// unchanged program launch nothing, and `oak test` of an unchanged package
// only asks the compiler its version, as it always has. A stand-in compiler
// records every launch. The two builds run as processes of their own (the
// test binary stands in as oak, TestMain), so nothing one process learned
// about the compiler can spare the next a launch.
func TestCachedBuildStartsNoCompiler(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the stand-in compiler is a shell script")
	}
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	tools := t.TempDir()
	record := filepath.Join(tools, "launches")
	standIn := filepath.Join(tools, "cc")
	script := "#!/bin/sh\nprintf '%s\\n' \"$*\" >> \"" + record + "\"\nexec \"" + cc + "\" \"$@\"\n"
	if err := os.WriteFile(standIn, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("OAK_CC", standIn) // the build's compiler, and `oak test --cc`'s variable
	t.Setenv("OAK_CFLAGS", "")
	t.Setenv("OAKCACHE", t.TempDir())
	pkg := writeTree(t, map[string]string{
		"answer.oak":      "answer: (): i32 = 42\n\nmain: (): i32 = answer()\n",
		"answer_test.oak": "import(testing)\n\nTestAnswer: (): () { test_check(answer() == i32(42), u32(1)) }\n",
	})
	source := filepath.Join(pkg, "answer.oak")
	launches := func() []string {
		t.Helper()
		data, err := os.ReadFile(record)
		if os.IsNotExist(err) {
			return nil
		}
		if err != nil {
			t.Fatal(err)
		}
		return strings.Split(strings.TrimSuffix(string(data), "\n"), "\n")
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	build := func(output string) string {
		t.Helper()
		out, err := exec.Command(exe, "build", "-o", output, source).CombinedOutput()
		if err != nil {
			t.Fatalf("oak build -o %s: %v\n%s", output, err, out)
		}
		return string(out)
	}
	dir := t.TempDir()
	if out := build(filepath.Join(dir, "first")); strings.Contains(out, "(cached)") {
		t.Fatalf("the first build must miss the cache:\n%s", out)
	}
	if got := launches(); len(got) != 1 || !strings.Contains(got[0], "program.c") {
		t.Fatalf("a build that misses the cache starts the compiler once, to compile: %q", got)
	}
	if out := build(filepath.Join(dir, "second")); !strings.Contains(out, "(cached)") {
		t.Fatalf("the second build must hit the cache:\n%s", out)
	}
	if got := launches(); len(got) != 1 {
		t.Fatalf("a build that hits the cache must start no compiler; it started %q", got[1:])
	}
	if code, out := oak(t, "run", source); code != 42 {
		t.Fatalf("oak run: exit %d\n%s", code, out)
	}
	if got := launches(); len(got) != 1 {
		t.Fatalf("oak run of a cached program must start no compiler; it started %q", got[1:])
	}
	// The test runner asks the compiler its version for the build
	// fingerprint (docs/spec/110-testing.md, "Corpus and replay") and, on a
	// miss, compiles: two launches, then one. The budgets are ones a loaded
	// machine cannot reach; the default two seconds starve a healthy case.
	test := []string{"test", "--timeout", "60s", "--build-timeout", "10m", pkg}
	if code, out := oak(t, test...); code != 0 {
		t.Fatalf("oak test: exit %d\n%s", code, out)
	}
	if got := launches(); len(got) != 3 || got[1] != "--version" || !strings.Contains(got[2], "test.c") {
		t.Fatalf("oak test on a miss starts the compiler for its version and to compile: %q", got[1:])
	}
	if code, out := oak(t, test...); code != 0 {
		t.Fatalf("oak test again: exit %d\n%s", code, out)
	}
	if got := launches(); len(got) != 4 || got[3] != "--version" {
		t.Fatalf("oak test on a hit starts the compiler for its version only: %q", got[3:])
	}
}
