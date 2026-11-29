package compiler

import "testing"

func TestScalarRefinementFactsFollowLexicalBindings(t *testing.T) {
	const small = "Small: type = u32 where value < u32(8)\n"
	const box = "Box: type = Some: u32 | Empty\n"
	const flag = "Flag: type = Some: Bool | Empty\n"
	for _, tc := range []struct {
		name, source        string
		guarded, discharged int
	}{
		{"payload shadows bounded scalar", box + `
f: (x: u32, b: Box): Small = x < 8 ? { b ? | .Some(x) => Small(x) | .Empty => Small(x) } | Small(u32(0))`, 1, 2},
		{"boolean condition mentions shadowed scalar", box + `
f: (x: u32, b: Box): Small {
  ok := x < 8
  b ? | .Some(x) => { ok ? Small(x) | Small(u32(0)) } | .Empty => { ok ? Small(x) | Small(u32(0)) }
}`, 1, 3},
		{"payload shadows remembered Bool", flag + `
f: (x: u32, b: Flag): Small {
  ok := x < 8
  b ? | .Some(ok) => { ok ? Small(x) | Small(u32(0)) } | .Empty => { ok ? Small(x) | Small(u32(0)) }
}`, 1, 3},
		{"scalar bound returns after arm", box + `
f: (x: u32, b: Box): Small = x < 8 ? {
  n: u32 = b ? | .Some(x) => { x = u32(9); x } | .Empty => u32(3)
  Small(x)
} | Small(u32(0))`, 0, 2},
		{"changing a visible participant kills a shadowed condition", box + `
f: (x: u32, b: Box): Small {
  ok := x < 8
  n: u32 = b ? | .Some(x) => { ok = true; x } | .Empty => u32(0)
  ok ? Small(x) | Small(u32(0))
}`, 1, 1},
		{"branch assignment cannot establish unconditional Bool facts", `
f: (x: u32, choice: Bool): Small {
  ok: Bool = true
  choice ? { ok = x < 8 }
  ok ? Small(x) | Small(u32(0))
}`, 1, 1},
		{"assignment kills incoming Bool facts at join", `
f: (x: u32, choice: Bool): Small {
  ok := x < 8
  choice ? { ok = true }
  ok ? Small(x) | Small(u32(0))
}`, 1, 1},
		{"functions have independent boolean bindings", `
remember: (x: u32): Bool { ok := x < 8; ok }
f: (x: u32, ok: Bool): Small = ok ? Small(x) | Small(u32(0))`, 1, 1},
		{"callable parameters shadow definition-site bounds", `
f: (x: u32): Small = x < 8 ? {
  g := fn(x: u32): Small = Small(x)
  g(u32(4))
} | Small(u32(0))`, 1, 1},
		{"callable entry includes its own parameter refinements", `
f: (x: u32): Small {
  g := fn(x: Small): Small = Small(x)
  g(Small(u32(4)))
}`, 0, 2},
		{"payload shadows exact scalar global", box + `
limit: u32 = 8
f: (x: u32, b: Box): Small = b ? | .Some(limit) => { x < limit ? Small(x) | Small(u32(0)) } | .Empty => Small(u32(0))`, 1, 2},
	} {
		t.Run(tc.name, func(t *testing.T) {
			model, err := New().WithSource("lexical_scalar.oak", small+tc.source).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			guarded, discharged := model.TypeChecker.RefinementConstructions()
			if guarded != tc.guarded || discharged != tc.discharged {
				t.Fatalf("guarded %d, discharged %d, want %d, %d", guarded, discharged, tc.guarded, tc.discharged)
			}
		})
	}
}

func TestScalarPatternAndCallableBindingsExecute(t *testing.T) {
	const src = `
Small: type = u32 where value < u32(8)
Box: type = Some: u32 | Empty
choose: (x: u32, b: Box): Small = x < 8 ? {
  b ? | .Some(x) => Small(x) | .Empty => Small(x)
} | Small(u32(0))
main: (): i32 {
  make := fn(x: u32): Small = Small(x)
  b: Box = .Some(u32(5))
  first: Small = make(u32(3))
  second: Small = choose(u32(2), b)
  i32_bits_u32(u32(first) + u32(second))
}
`
	if got := interpretChecked(t, src); got != 8 {
		t.Fatalf("interpreted %d, want 8", got)
	}
	if got := buildAndReturn(t, "scalar_pattern_callable", src); got != 8 {
		t.Fatalf("compiled %d, want 8", got)
	}
}

func BenchmarkScalarBindingScopes(b *testing.B) {
	const prelude = "Small: type = u32 where value < u32(8)\nBox: type = Some: u32 | Empty\n"
	for _, tc := range []struct{ name, body string }{
		{"direct", "x < 8 ? Small(x) | Small(u32(0))"},
		{"shadow", "x < 8 ? { b ? | .Some(x) => Small(x) | .Empty => Small(x) } | Small(u32(0))"},
		{"remembered", "{ ok := x < 8; b ? | .Some(x) => { ok ? Small(x) | Small(u32(0)) } | .Empty => { ok ? Small(x) | Small(u32(0)) } }"},
	} {
		b.Run(tc.name, func(b *testing.B) {
			source := prelude + "f: (x: u32, b: Box): Small = " + tc.body
			b.ReportAllocs()
			for b.Loop() {
				if _, err := New().WithSource("binding_scopes.oak", source).Check().Get(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
