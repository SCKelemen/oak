package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A subslice checks its bounds at its declaration. The following call
// cannot postpone that check until after a condition or another argument.
func TestE2ENativeSpanForwardEvaluationOrder(t *testing.T) {
	requireArm64Host(t)
	const conditional = `
read_idx: (s: []u8): u32 {
  index: u32 = 0
  while index < len(s) { index = index + 1 }
  index
}
look: (s: []u8, flag: Bool, start: u32): u32 {
  part: []u8 = subslice(s, start, 1)
  flag ? read_idx(part) | u32(42)
}
main: (): i32 {
  data: [1]u8
  i32_bits_u32(look(view(&data), false, 5))
}`
	const global = `
cursor: u32 = 0
advance: (): u32 {
  while cursor < 1 { cursor = cursor + 1 }
  0
}
pick: (prior: u32, part: []u8): u32 {
  n := u32(part[0])
  n = n + prior
  n
}
look: (data: []u8): u32 {
  part: []u8 = subslice(data, cursor, 1)
  pick(advance(), part)
}
main: (): i32 {
  data: [2]u8 = [u8(17), u8(25)]
  i32_bits_u32(look(view(&data)))
}`
	for _, test := range []struct {
		name, source string
		code         int
		traps        bool
	}{{"untaken_arm", conditional, 0, true}, {"earlier_argument_writes_bound", global, 17, false}} {
		t.Run(test.name, func(t *testing.T) {
			var reports []string
			c := New().WithSource("forward.oak", test.source)
			native := c.WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					reports = append(reports, d.Message)
				}
			})
			for _, run := range []struct {
				name string
				comp Compilation
			}{{"c", c}, {"native", native}} {
				_, code, trapped := buildAndRunFrom(t, run.name, run.comp)
				if trapped != test.traps || !trapped && code != test.code {
					t.Errorf("%s returned %d, trapped %v; want %d, trapped %v", run.name, code, trapped, test.code, test.traps)
				}
			}
			if s := strings.Join(reports, "\n"); !strings.Contains(s, "asm unit look:") {
				t.Errorf("look must execute natively: %s", s)
			}
		})
	}
}
