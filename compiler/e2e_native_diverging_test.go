package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/target"
)

// Optimizer F8: a function whose body never returns (e.g. `while true` with no
// break, or an unconditional tail-recursive loop like golden/tail_recursion)
// must not fail the native backend with an unreachable-label checker error.
func TestNativeDivergingFunctionsAdmitted(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "while_true_loop",
			src: `
spin: (): i32 {
  i: i32 = 0
  while true {
    i = i + 1
  }
  i
}
main: (): i32 = 0
`,
		},
		{
			name: "unconditional_tail_recursion",
			src: `
countdown: (n: i32, acc: i32): i32 = countdown(n - 1, acc + n)
main: (): i32 = 0
`,
		},
	}
	targets := []struct {
		name string
		tgt  target.Target
	}{
		{"darwin_arm64", target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}},
		{"linux_riscv64", target.Target{OS: target.OSLinux, Arch: target.ArchRiscv64}},
	}
	for _, tc := range cases {
		for _, tgt := range targets {
			t.Run(tc.name+"/"+tgt.name, func(t *testing.T) {
				comp := New().WithSource(tc.name+".oak", tc.src).
					WithTarget(tgt.tgt).
					WithNativeBodies().
					WithNativeAsm()
				if _, err := comp.SemanticModel().Get(); err != nil {
					t.Fatalf("%s on %s failed native lowering/checking: %v", tc.name, tgt.name, err)
				}
			})
		}
	}
}
