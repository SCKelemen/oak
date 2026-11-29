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
// (docs/spec/90-backend.md section 2b): a compiler that takes
// -fno-finite-loops gets it, one that rejects it gets the fixed list, and
// the compiler is asked with the driver's own arguments, once.
func TestSemanticFlagsAskTheCompiler(t *testing.T) {
	ctx := context.Background()
	fixed := []string{"-std=c99", "-ffp-contract=off"}
	all := []string{"-std=c99", "-ffp-contract=off", "-fno-finite-loops"}

	argv := filepath.Join(t.TempDir(), "argv")
	accepting := standInCompiler(t, "for arg in \"$@\"; do printf '%s\\n' \"$arg\"; done >> \""+argv+"\"\nexit 0\n")
	driverArgs := []string{"--target=example"}
	if got := SemanticFlags(ctx, accepting, driverArgs); !slices.Equal(got, all) {
		t.Fatalf("a compiler that accepts every flag: %v, want %v", got, all)
	}
	if got := (Driver{Path: accepting, Args: driverArgs}).SemanticFlags(); !slices.Equal(got, all) {
		t.Fatalf("Driver.SemanticFlags: %v, want %v", got, all)
	}
	recorded, err := os.ReadFile(argv)
	if err != nil {
		t.Fatal(err)
	}
	asked := strings.Split(strings.TrimSuffix(string(recorded), "\n"), "\n")
	if len(asked) != 6 || asked[0] != "--target=example" || asked[1] != "-fno-finite-loops" || asked[2] != "-c" || asked[3] != "-o" {
		t.Fatalf("the compiler must be asked once, with the driver's arguments first, by compiling to an object: %q", asked)
	}

	refusing := standInCompiler(t, "for arg in \"$@\"; do\n  if [ \"$arg\" = -fno-finite-loops ]; then echo \"unknown argument: $arg\" >&2; exit 1; fi\ndone\nexit 0\n")
	if got := SemanticFlags(ctx, refusing, nil); !slices.Equal(got, fixed) {
		t.Fatalf("a compiler that rejects -fno-finite-loops: %v, want %v", got, fixed)
	}
	for _, missing := range []string{"", filepath.Join(t.TempDir(), "no-such-compiler")} {
		if got := SemanticFlags(ctx, missing, nil); !slices.Equal(got, fixed) {
			t.Fatalf("compiler %q cannot be asked: %v, want %v", missing, got, fixed)
		}
	}

	// A question cut short decides nothing: the next one asks again.
	late := standInCompiler(t, "exit 0\n")
	done, cancel := context.WithCancel(ctx)
	cancel()
	if got := SemanticFlags(done, late, nil); !slices.Equal(got, fixed) {
		t.Fatalf("a canceled question: %v, want %v", got, fixed)
	}
	if got := SemanticFlags(ctx, late, nil); !slices.Equal(got, all) {
		t.Fatalf("the question after a canceled one: %v, want %v", got, all)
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
	flags := SemanticFlags(context.Background(), cc, nil)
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
			_ = program.Wait()
			exited <- level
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
