package toolchain

import (
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

// The dialect is one list, the same for every compiler, and starts none
// (docs/spec/90-backend.md section 2b).
func TestSemanticFlags(t *testing.T) {
	want := []string{"-std=c99", "-ffp-contract=off", "-fno-strict-aliasing"}
	if got := SemanticFlags(); !slices.Equal(got, want) {
		t.Fatalf("SemanticFlags() = %v, want %v", got, want)
	}
	// A caller that appends its own flags must not change the next one's.
	_ = append(SemanticFlags(), "-O3")
	if got := SemanticFlags(); !slices.Equal(got, want) {
		t.Fatalf("SemanticFlags() after a caller appended to it = %v, want %v", got, want)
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
// section 2b). The rule rests on the standard the dialect selects, and this
// test pins it: compiled with the dialect, a diverging loop is still
// running at every optimization level `--opt` offers. A compiler that
// deleted the loop would return at once, and the dialect would then need
// more than the standard for that compiler.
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
	flags := SemanticFlags()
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
	want := SemanticFlags()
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
