package compiler

import "testing"

// A pattern variable ends with its arm (docs/spec/10-syntax.md §4c: the
// arms of a `?` are scopes; docs/spec/50-borrowing.md §9: within the arm
// the name denotes the payload). When the variable reused the name of an
// outer local, the OptIR lowering left the payload bound after a guarded
// arm, so the merge behind the match read the payload as the outer local
// (Core Wasm returned 80 and 222 for the first two programs), and deleted
// the outer local after a final arm, which refused the third with
// "OptIR conditional lost checked local v".
func TestWasmMatchBindingEndsWithItsArm(t *testing.T) {
	const result = "R: type = | Ok: u32 | Err: u32\n"
	cases := map[string]string{
		"binding shadows a parameter read after the match": result + `
f: (p: u32, n: R): u32 {
  r: u32 = n ? | .Ok(p) => p | .Err(e) => p + e
  r + p
}

main: (): i32 = i32_bits_u32(f(u32(2), .Ok(u32(40))))
`,
		"binding shadows a local read by a later operand": result + `
main: (): i32 {
  v: u32 = u32(2)
  n: R = .Ok(u32(20))
  r: u32 = v + (n ? | .Ok(v) => v | .Err(e) => u32(0)) + v * u32(10)
  i32_bits_u32(r)
}
`,
		"final arm's binding shadows an outer arm's": result + `
main: (): i32 {
  n: R = .Ok(u32(1))
  m: R = .Err(u32(40))
  r: u32 = u32(1) + (n ? | .Ok(v) => (m ? | .Ok(v) => v | .Err(v) => v + u32(0)) + v | .Err(e) => u32(0))
  i32_bits_u32(r)
}
`,
		"nested arm's binding ends before the outer arm continues": result + `
main: (): i32 {
  n: R = .Ok(u32(1))
  m: R = .Ok(u32(40))
  r: u32 = n ? | .Ok(v) => {
    w: u32 = m ? | .Ok(v) => v + u32(1) | .Err(e) => v
    w + v
  } | .Err(e) => u32(0)
  i32_bits_u32(r)
}
`,
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			if got := interpretChecked(t, src); got != 42 {
				t.Fatalf("interpreted: %d, want 42", got)
			}
			if code, abnormal := buildAndRun(t, "binding_scope", src); abnormal || code != 42 {
				t.Fatalf("C backend: exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
			runWasmMain(t, "binding_scope", src)
		})
	}
}
