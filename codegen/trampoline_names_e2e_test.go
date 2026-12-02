package codegen_test

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// trampolineNamePrograms are tail cycles whose C names met: two cycles
// whose members join to one name, and a member spelled `state`, which is
// what the type of an engine's states ends in. The first stopped in the
// linker (`_oak_a_b`, referenced from `_main`: the second cycle's engine
// took the place of the first, whose members were never defined) and the
// second in the C compiler (`redefinition of 'oak_tramp_other_state_state'
// as different kind of symbol`), both after `oak vet` had accepted them.
// Each exits 42.
var trampolineNamePrograms = map[string]string{
	"two cycles that join to one name": `
a_b: (n: u32): u32 = n == u32(0) ? u32(1) | c(n - u32(1))
c: (n: u32): u32 = n == u32(0) ? u32(2) | a_b(n - u32(1))
a: (n: u32): u32 = n == u32(0) ? u32(3) | b_c(n - u32(1))
b_c: (n: u32): u32 = n == u32(0) ? u32(4) | a(n - u32(1))
main: (): i32 {
  // An odd count ends in the other member of each cycle.
  a_b(u32(3)) * u32(10) + a(u32(3)) == u32(24) && a_b(u32(2)) * u32(10) + a(u32(2)) == u32(13) ? 42 | 1
}`,
	"a member named state": `
state: (n: u32): u32 = n == u32(0) ? u32(1) | other(n - u32(1))
other: (n: u32): u32 = n == u32(0) ? u32(2) | state(n - u32(1))
main: (): i32 {
  state(u32(3)) * u32(10) + other(u32(3)) == u32(21) ? 42 | 1
}`,
	"a state of one cycle named like the states of another": `
x_y: (n: u32): u32 = n == u32(0) ? u32(1) | state(n - u32(1))
state: (n: u32): u32 = n == u32(0) ? u32(2) | x_y(n - u32(1))
x: (n: u32): u32 = n == u32(0) ? u32(3) | y(n - u32(1))
y: (n: u32): u32 = n == u32(0) ? u32(4) | x(n - u32(1))
main: (): i32 {
  x_y(u32(3)) * u32(10) + x(u32(3)) == u32(24) ? 42 | 1
}`,
}

// TestTrampolineNamesBuildAndRun builds the programs with the C compiler
// and runs them (docs/spec/90-backend.md, "C identifier mangling").
func TestTrampolineNamesBuildAndRun(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	for name, source := range trampolineNamePrograms {
		t.Run(name, func(t *testing.T) {
			generated, err := compiler.New().WithSource("trampoline_names.oak", source).EmitC().Get()
			if err != nil {
				t.Fatalf("Oak compilation: %v", err)
			}
			if count := strings.Count(generated, "/* trampoline for mutual tail recursion:"); count != 2 && name != "a member named state" {
				t.Fatalf("the program has %d engines, want 2:\n%s", count, generated)
			}
			if status := buildAndRunC(t, cc, t.TempDir(), "trampoline_names", generated); status != 42 {
				t.Fatalf("the program exits %d, want 42", status)
			}
		})
	}
}
