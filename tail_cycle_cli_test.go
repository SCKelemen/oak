package main

import (
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// A build says which tail calls it leaves as calls
// (docs/spec/85-discipline.md §2). A cycle of tail calls the backend lowers
// runs in one frame and nothing is recorded; a cycle it does not lower is
// recorded as OAK-D0102, and the program's stack then depends on the C
// compiler. The review found the record shown by `oak vet` alone
// (optimizer F5): `oak build` printed nothing for a program that overflowed
// its stack at `--opt 0`, and `oak vet` recorded two functions that differ
// only in what they call their parameter, which the build now lowers.
//
// lowered.oak is the review's program: three million tail calls between two
// functions with their own parameter names. recorded.oak is a cycle that
// stays calls, because its functions take different parameter lists, at a
// depth calls can reach.
var tailCyclePrograms = map[string]string{
	"lowered.oak": `is_even: (n: u32): Bool = n == u32(0) ? true | is_odd(n - u32(1))
is_odd: (m: u32): Bool = m == u32(0) ? false | is_even(m - u32(1))

main: (): i32 {
  is_even(u32(3000000)) ? 42 | 1
}
`,
	"recorded.oak": `wide: (n: u32, acc: u32): u32 = n == u32(0) ? acc | narrow(n - u32(1))
narrow: (m: u32): u32 = m == u32(0) ? u32(7) | wide(m - u32(1), m + u32(41))

main: (): i32 {
  i32_bits_u32(wide(u32(10), u32(0)))
}
`,
	"tool/main.oak": `package main

wide: (n: u32, acc: u32): u32 = n == u32(0) ? acc | narrow(n - u32(1))
narrow: (m: u32): u32 = m == u32(0) ? u32(7) | wide(m - u32(1), m + u32(41))

main: (): i32 {
  i32_bits_u32(wide(u32(10), u32(0)))
}
`,
}

const tailCycleRecord = "warning[OAK-D0102]"

// recordedTailCycle returns the lines of the OAK-D0102 record in a
// command's output: the warning and the notes and help under it.
func recordedTailCycle(log string) string {
	var record []string
	for _, line := range strings.Split(log, "\n") {
		switch {
		case strings.HasPrefix(line, tailCycleRecord):
			record = append(record, line)
		case len(record) != 0 && strings.HasPrefix(line, "  = "):
			record = append(record, line)
		case len(record) != 0:
			return strings.Join(record, "\n")
		}
	}
	return strings.Join(record, "\n")
}

func TestBuildAndVetAgreeOnTheTailCyclesLeftAsCalls(t *testing.T) {
	dir := writeTree(t, tailCyclePrograms)
	out := t.TempDir()
	t.Setenv("OAKBIN", filepath.Join(out, "bin")) // where `oak install` writes
	t.Cleanup(func() { cOptLevel = defaultOptLevel() })
	file := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }

	t.Run("a lowered cycle is recorded by neither", func(t *testing.T) {
		if status, log := oak(t, "vet", file("lowered.oak")); status != 0 || !strings.Contains(log, "no recorded assumptions") {
			t.Fatalf("oak vet: exit %d\n%s", status, log)
		}
		// --opt 0 is the level at which the C compiler eliminates no call:
		// the program finishes only because the build made the cycle a loop.
		binary := filepath.Join(out, "lowered")
		status, log := oak(t, "build", "--opt", "0", "-o", binary, file("lowered.oak"))
		if status != 0 || strings.Contains(log, tailCycleRecord) {
			t.Fatalf("oak build --opt 0: exit %d, and it must record nothing\n%s", status, log)
		}
		if code := exitCode(t, exec.Command(binary).Run()); code != 42 {
			t.Fatalf("the program built at --opt 0 exited %d, want 42", code)
		}
	})

	status, vetted := oak(t, "vet", file("recorded.oak"))
	record := recordedTailCycle(vetted)
	if status != 0 || strings.Count(vetted, tailCycleRecord) != 1 || !strings.Contains(record, "[narrow wide]") {
		t.Fatalf("oak vet must record the cycle once: exit %d\n%s", status, vetted)
	}
	if !strings.Contains(record, "narrow and wide take different numbers of parameters (1 and 2)") {
		t.Fatalf("the record must say why the cycle is not lowered:\n%s", record)
	}

	for _, command := range []struct {
		name   string
		args   []string
		status int // of the command: `oak run` exits as the program does
	}{
		{"build", []string{"build", "-o", filepath.Join(out, "recorded"), file("recorded.oak")}, 0},
		{"build --opt 0", []string{"build", "--opt", "0", "-o", filepath.Join(out, "recorded0"), file("recorded.oak")}, 0},
		{"build --emit-c", []string{"build", "--emit-c", "-o", filepath.Join(out, "recorded.c"), file("recorded.oak")}, 0},
		{"build --native", []string{"build", "--native", "-o", filepath.Join(out, "recorded_native"), file("recorded.oak")}, 0},
		{"run", []string{"run", file("recorded.oak")}, 42},
		{"install", []string{"install", file("tool")}, 0},
	} {
		t.Run(command.name+" prints the record once", func(t *testing.T) {
			status, log := oak(t, command.args...)
			if status != command.status {
				t.Fatalf("exit %d, want %d\n%s", status, command.status, log)
			}
			if strings.Count(log, tailCycleRecord) != 1 {
				t.Fatalf("want the record exactly once:\n%s", log)
			}
			if command.name != "install" && recordedTailCycle(log) != record {
				t.Fatalf("the build must print what oak vet lists:\n%s\nwant:\n%s", recordedTailCycle(log), record)
			}
		})
	}

	t.Run("the strict profile rejects the record, printed once", func(t *testing.T) {
		status, log := oak(t, "build", "--profile", "strict", "-o", filepath.Join(out, "strict"), file("recorded.oak"))
		if status != 1 || strings.Count(log, tailCycleRecord) != 1 || !strings.Contains(log, "discipline failed") {
			t.Fatalf("exit %d\n%s", status, log)
		}
	})
}
