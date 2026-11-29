package compiler

import "testing"

// Hoisting an eligible leaf into an enclosing statement must respect the
// residual reads, writes and traps of the original expression.
func TestInlineOperandEvaluationOrder(t *testing.T) {
	for _, test := range []struct {
		name, source string
		want         int64
	}{
		{"call_arguments", `counter: u32 = 0
slow: (): u32 {
  while counter < 10 { counter = counter + 1 }
  counter
}
bump: (): u32 {
  counter = counter + 1
  counter
}
combine: (a:u32,b:u32):u32 {
  total:u32 = a+b
  total = total ^ 0
  total
}
main:():i32 {
  answer:u32 = combine(slow(),bump())
  i32_bits_u32(answer)
}
`, 21},
		{"prior_global_read", `counter: u32 = 5
bump: (): u32 {
  counter = counter + 1
  counter
}
main:():i32 {
  answer:u32 = counter + bump()
  i32_bits_u32(answer)
}
`, 11},
		{"prior_conditional_arm", `plus: (v:u32):u32 { q:u32=v+2; q=q ^ 0; q }
pair: (a:u32,b:u32):u32 { q:u32=a+b; q=q ^ 0; q }
outer: (x:u32):u32 {
  tmp: u32 = x
  pair(true ? { tmp=tmp+1; tmp } | 0, plus(tmp))
}
main:():i32 = i32_bits_u32(outer(5))
`, 14},
		{"overloaded_operator", `counter: u32 = 5
Box: type = struct { v: u32 }
operator(+) plus: (a: Box,b: Box): Box {
  counter = counter + 1
  Box {v: a.v + b.v}
}
pair: (a: u32,b: u32): u32 { q: u32=a+b; q=q ^ 0; q }
main:():i32 {
  l: Box = Box {v: 2}
  r: Box = Box {v: 3}
  i32_bits_u32(pair(counter, (l+r).v))
}
`, 10},
	} {
		t.Run(test.name, func(t *testing.T) {
			if got := interpretChecked(t, test.source); got != test.want {
				t.Fatalf("interpreter = %d, want %d", got, test.want)
			}
			comp := New().WithSource("operand.oak", test.source)
			_, code, abnormal := buildAndRunFrom(t, "operand", comp)
			if abnormal || int64(code) != test.want {
				t.Fatalf("C exit = %d, abnormal %t, want %d", code, abnormal, test.want)
			}
			if test.name == "prior_conditional_arm" {
				t.Run("verified_macho", func(t *testing.T) {
					requireDarwinArm64Host(t)
					image, err := comp.WithVerifiedProfile().EmitExecutable().Get()
					if err != nil {
						t.Fatal(err)
					}
					code, abnormal := runOakMachO(t, "operand", image)
					if abnormal || int64(code) != test.want {
						t.Fatalf("verified ARM64 exit = %d, abnormal %t, want %d", code, abnormal, test.want)
					}
				})
			}
		})
	}
}
