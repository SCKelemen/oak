package toolchain

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"
)

// standInCompiler writes a shell script that stands in for a C compiler.
func standInCompiler(t *testing.T, script string) string {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("the stand-in compilers are shell scripts")
	}
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	path := filepath.Join(t.TempDir(), "cc")
	if err := os.WriteFile(path, []byte("#!/bin/sh\n"+script), 0o755); err != nil {
		t.Fatal(err)
	}
	return path
}

// The dialect is one fixed list plus the flags a compiler accepts
// (docs/spec/90-backend.md section 2b). A compiler that takes
// -fno-finite-loops and returns the unit it was asked to preprocess gets
// the flag; it is asked with the driver's own arguments, by a command that
// names no output, once in a process.
func TestSemanticFlagsAskTheCompiler(t *testing.T) {
	ctx := context.Background()
	all := []string{"-std=c99", "-ffp-contract=off", "-fno-finite-loops"}

	// A compiler: it takes every argument and preprocesses its last one.
	argv := filepath.Join(t.TempDir(), "argv")
	compiler := standInCompiler(t, "for arg in \"$@\"; do printf '%s\\n' \"$arg\"; done >> \""+argv+"\"\nfor unit in \"$@\"; do :; done\ncat \"$unit\"\n")
	driverArgs := []string{"--target=example"}
	var questions [][]string
	if got := SemanticFlags(ctx, compiler, driverArgs, func(question *exec.Cmd) { questions = append(questions, question.Args) }); !slices.Equal(got, all) {
		t.Fatalf("a compiler that accepts the flag: %v, want %v", got, all)
	}
	// The answer is kept for the executable: another driver of the same
	// compiler, and Driver's own method, do not ask again.
	if got := SemanticFlags(ctx, compiler, []string{"--target=other"}, nil); !slices.Equal(got, all) {
		t.Fatalf("the same compiler with other arguments: %v, want %v", got, all)
	}
	if got := (Driver{Path: compiler, Args: driverArgs}).SemanticFlags(); !slices.Equal(got, all) {
		t.Fatalf("Driver.SemanticFlags: %v, want %v", got, all)
	}
	recorded, err := os.ReadFile(argv)
	if err != nil {
		t.Fatal(err)
	}
	asked := strings.Split(strings.TrimSuffix(string(recorded), "\n"), "\n")
	if len(asked) != 4 || asked[0] != "--target=example" || asked[1] != "-fno-finite-loops" || asked[2] != "-E" || filepath.Base(asked[3]) != "unit.c" {
		t.Fatalf("the compiler must be asked once, with the driver's arguments first, to preprocess one unit and write no file: %q", asked)
	}
	// The caller sees the one command that asked, as it ran.
	if len(questions) != 1 || !slices.Equal(questions[0][1:], asked) {
		t.Fatalf("the observer saw %q, the compiler %q", questions, asked)
	}
	if _, err := os.Stat(filepath.Dir(asked[3])); !os.IsNotExist(err) {
		t.Fatalf("the question's directory must be removed: %v", err)
	}

	// A compiler named by a relative path, as OAK_CC=./cc is, is asked
	// from the working directory the build runs it from.
	relative := standInCompiler(t, "for unit in \"$@\"; do :; done\ncat \"$unit\"\n")
	t.Chdir(filepath.Dir(relative))
	if got := SemanticFlags(ctx, "./"+filepath.Base(relative), nil, nil); !slices.Equal(got, all) {
		t.Fatalf("a compiler named by a relative path: %v, want %v", got, all)
	}
}

// A compiler that does not answer as a compiler gets the flags every
// driver passes and no optional one, whatever it is: one that rejects the
// flag, one that fails, a stub that exits 0 and prints nothing (true(1)), a
// script that only writes its -o file, one that echoes its arguments, one
// that cannot be run. The build goes on with a defined dialect.
func TestSemanticFlagsOfACompilerThatDoesNotAnswer(t *testing.T) {
	ctx := context.Background()
	fixed := []string{"-std=c99", "-ffp-contract=off"}
	invoked := filepath.Join(t.TempDir(), "invoked")
	count := "echo x >> \"" + invoked + "\"\n"
	for _, tc := range []struct{ name, script string }{
		{"rejects the flag", "for arg in \"$@\"; do\n  if [ \"$arg\" = -fno-finite-loops ]; then echo \"unknown argument: $arg\" >&2; exit 1; fi\ndone\nfor unit in \"$@\"; do :; done\ncat \"$unit\"\n"},
		{"fails after answering", "for unit in \"$@\"; do :; done\ncat \"$unit\"\nexit 3\n"},
		{"exits 0 and prints nothing", "exit 0\n"},
		{"only writes its -o file", "out=\nprev=\nfor arg in \"$@\"; do\n  if [ \"$prev\" = -o ]; then out=$arg; fi\n  prev=$arg\ndone\n[ -n \"$out\" ] || exit 95\nprintf 'program\\n' > \"$out\"\n"},
		{"echoes its arguments", "printf '%s\\n' \"$@\"\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			stub := standInCompiler(t, count+tc.script)
			before, _ := os.ReadFile(invoked)
			for range 3 {
				if got := SemanticFlags(ctx, stub, nil, nil); !slices.Equal(got, fixed) {
					t.Fatalf("%v, want %v", got, fixed)
				}
			}
			// Asked once, though the answer was no answer.
			after, _ := os.ReadFile(invoked)
			if len(after)-len(before) != len("x\n") {
				t.Fatalf("the stub ran %d times, want 1", (len(after)-len(before))/len("x\n"))
			}
		})
	}
	for _, missing := range []string{"", filepath.Join(t.TempDir(), "no-such-compiler")} {
		if got := SemanticFlags(ctx, missing, nil, nil); !slices.Equal(got, fixed) {
			t.Fatalf("compiler %q cannot be asked: %v, want %v", missing, got, fixed)
		}
	}

	// A question cut short has the same answer, and it is kept: the
	// compiler is asked at most once in a process.
	late := standInCompiler(t, count+"for unit in \"$@\"; do :; done\ncat \"$unit\"\n")
	done, cancel := context.WithCancel(ctx)
	cancel()
	before, _ := os.ReadFile(invoked)
	if got := SemanticFlags(done, late, nil, nil); !slices.Equal(got, fixed) {
		t.Fatalf("a canceled question: %v, want %v", got, fixed)
	}
	if got := SemanticFlags(ctx, late, nil, nil); !slices.Equal(got, fixed) {
		t.Fatalf("after a canceled question: %v, want %v (asked once)", got, fixed)
	}
	if after, _ := os.ReadFile(invoked); len(after) != len(before) {
		t.Fatal("a canceled question must not run the compiler afterwards")
	}

	// A stand-in that never answers is not waited for beyond the bound.
	// The margin is wide: a loaded machine takes seconds to start a script.
	saved := questionTimeout
	questionTimeout = 300 * time.Millisecond
	defer func() { questionTimeout = saved }()
	silent := standInCompiler(t, "exec sleep 120\n")
	start := time.Now()
	if got := SemanticFlags(ctx, silent, nil, nil); !slices.Equal(got, fixed) {
		t.Fatalf("a compiler that never answers: %v, want %v", got, fixed)
	}
	if waited := time.Since(start); waited > time.Minute {
		t.Fatalf("waited %s for a compiler that never answers", waited)
	}
}

// divergingLoop is the review's settle: for an odd value above 1 the loop
// never ends, its condition is not constant and its body has no side
// effect, the shape C11 lets a compiler assume finite.
const divergingLoop = `typedef unsigned int u32;
static u32 settle(u32 x) {
  u32 v = x;
  while (v != 1u) {
    v = (v % 2u == 0u) ? v / 2u : v;
  }
  return 1u;
}
int main(int argc, char **argv) {
  (void)argv;
  return settle((u32)argc + 2u) == 1u ? 0 : 1;
}
`

// An Oak loop is never assumed to terminate (docs/spec/90-backend.md
// section 2b): compiled with the dialect, a diverging loop is still running
// at every optimization level `--opt` offers. A compiler that deleted the
// loop would return at once. The check holds whether or not the host's
// compiler accepts the optional flag.
func TestDialectKeepsADivergingLoop(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	dir := t.TempDir()
	source := filepath.Join(dir, "settle.c")
	if err := os.WriteFile(source, []byte(divergingLoop), 0o600); err != nil {
		t.Fatal(err)
	}
	flags := SemanticFlags(context.Background(), cc, nil, nil)
	t.Logf("%s: %v", cc, flags)
	levels := []string{"-O0", "-O1", "-O2", "-O3"}
	exited := make(chan string, len(levels))
	var running []*exec.Cmd
	for _, level := range levels {
		binary := filepath.Join(dir, "settle"+level)
		args := append(append([]string{}, flags...), level, "-o", binary, source)
		if out, err := exec.Command(cc, args...).CombinedOutput(); err != nil {
			t.Fatalf("%s %v: %v\n%s", cc, args, err, out)
		}
		program := exec.Command(binary)
		if err := program.Start(); err != nil {
			t.Fatalf("%s: %v", level, err)
		}
		running = append(running, program)
		go func() {
			// Only a program that returned counts, not one this test or
			// the host killed.
			if program.Wait(); program.ProcessState != nil && program.ProcessState.Exited() {
				exited <- level
			}
		}()
	}
	select {
	case level := <-exited:
		t.Errorf("at %s the loop was assumed finite: the program returned", level)
	case <-time.After(3 * time.Second):
	}
	for _, program := range running {
		_ = program.Process.Kill()
	}
}

// The commands a user is told to compile exported C with carry the
// dialect: the libFuzzer export is the same generated C, and under another
// standard its loops mean something else.
func TestDocumentedCompileCommandsCarryTheDialect(t *testing.T) {
	want := append(append([]string{}, dialectFlags...), optionalFlags...)
	for _, name := range []string{"../testrunner/README.md", "../.github/workflows/testing.yml", "../docs/spec/110-testing.md"} {
		data, err := os.ReadFile(filepath.FromSlash(name))
		if err != nil {
			t.Fatal(err)
		}
		commands := 0
		for _, line := range strings.Split(strings.ReplaceAll(string(data), "\\\n", " "), "\n") {
			if !strings.Contains(line, "-fsanitize=fuzzer") {
				continue
			}
			commands++
			for _, flag := range want {
				if !slices.Contains(strings.Fields(strings.ReplaceAll(line, "`", " ")), flag) {
					t.Errorf("%s: the libFuzzer compile command lacks %s:\n%s", name, flag, strings.TrimSpace(line))
				}
			}
		}
		if commands == 0 {
			t.Errorf("%s: no libFuzzer compile command found", name)
		}
	}
}
