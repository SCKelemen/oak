package nativegen

import "testing"

func TestAnalyzeLoopRewriteEligibilityUsesExactMatchersWithoutMutation(t *testing.T) {
	const source = `
sum: (v: []u32): u32 {
  acc: u32 = 0
  i: u32 = 0
  while i < len(v) {
    acc = acc + v[i]
    i = i + u32(1)
  }
  acc
}
map: (dst: [*]u32, src: []u32): () {
  len(dst) == len(src) ? {
    i: u32 = 0
    while i < len(src) {
      dst[i] = src[i] + u32(1)
      i = i + u32(1)
    }
  } | { }
}
dot: (a: []f32, b: []f32): f32 {
  total: f32 = 0.0
  len(a) == len(b) ? {
    i: u32 = 0
    while i < len(a) {
      total = total + a[i] * b[i]
      i = i + u32(1)
    }
  }
  total
}
rounds: (x: u32): u32 {
  i: u32 = 0
  while i < u32(3) {
    x = x + i
    i = i + u32(1)
  }
  x
}
plain: (x: u32): u32 = x + u32(1)
`
	_, functions, _, tc := checkedFillFunction(t, source, "sum")
	cases := []struct {
		name string
		want LoopRewriteEligibility
	}{
		{"sum", LoopRewriteEligibility{Reduction: true, VectorReduction: true}},
		{"map", LoopRewriteEligibility{VectorMap: true}},
		{"dot", LoopRewriteEligibility{VectorFold: true}},
		{"rounds", LoopRewriteEligibility{Constant: true}},
		{"plain", LoopRewriteEligibility{}},
	}
	for _, test := range cases {
		fn := functions[test.name]
		before := fn.Body.String()
		if got := AnalyzeLoopRewriteEligibility(fn, functions, tc); got != test.want {
			t.Errorf("%s eligibility = %+v, want %+v", test.name, got, test.want)
		}
		if after := fn.Body.String(); after != before {
			t.Fatalf("%s eligibility scan mutated checked source:\nbefore: %s\nafter: %s", test.name, before, after)
		}
	}
}

func TestAnalyzeLoopRewriteEligibilityIncludesNativeHelperExpansion(t *testing.T) {
	const source = `
reduce: (seed: simd.U32x4, values: []u32): simd.U32x4 {
  total: u32 = 0
  i: u32 = 0
  while i < len(values) {
    total = total + values[i]
    i = i + u32(1)
  }
  seed
}
caller: (seed: simd.U32x4, values: []u32): simd.U32x4 {
  reduce(seed, values)
}
`
	caller, functions, _, tc := checkedFillFunction(t, source, "caller")
	before := caller.Body.String()
	want := LoopRewriteEligibility{Reduction: true, VectorReduction: true}
	if got := AnalyzeLoopRewriteEligibility(caller, functions, tc); got != want {
		t.Fatalf("expanded helper eligibility = %+v, want %+v", got, want)
	}
	if after := caller.Body.String(); after != before {
		t.Fatalf("helper eligibility scan mutated checked caller:\nbefore: %s\nafter: %s", before, after)
	}
}

func TestVectorMapLengthSnapshot(t *testing.T) {
	for _, test := range []struct {
		name, prefix, bound string
		want                bool
	}{
		{"captured", "n: u32 = len(v); i: u32 = 0", "n", true},
		{"inferred_after_index", "i: u32 = 0; n := len(v)", "n", true},
		{"reassigned", "n: u32 = len(v); n = n / u32(2); i: u32 = 0", "n", false},
		{"different_span", "n: u32 = len(other); i: u32 = 0", "n", false},
		{"index_is_bound", "i: u32 = len(v)", "i", false},
		{"index_initializer_changes_bound", "n: u32 = len(v); i: u32 = true ? { n = 0; u32(0) } | u32(0)", "n", false},
	} {
		t.Run(test.name, func(t *testing.T) {
			source := "map: (v: [*]u32, other: []u32): () { " + test.prefix +
				"; while i < " + test.bound + " { v[i] = v[i] + u32(1); i = i + u32(1) } }"
			fn, functions, _, tc := checkedFillFunction(t, source, "map")
			if got := AnalyzeLoopRewriteEligibility(fn, functions, tc).VectorMap; got != test.want {
				t.Fatalf("eligibility = %v, want %v", got, test.want)
			}
			if _, got := vectorizeMaps(fn, fn.Body, tc, true); got != test.want {
				t.Fatalf("rewritten = %v, want %v", got, test.want)
			}
		})
	}
}

func TestVectorMapUsesVisibleBindings(t *testing.T) {
	const prelude = "Storage: type = Small: [17]u8 | Wide: [17]u32\npaint: (v: [*]u32, storage: Storage, flag: Bool): () { "
	const loop = "while i < n { v[i] = 1; i = i + u32(1) }"
	const captured = "n: u32 = len(v); i: u32 = 0; " + loop
	const direct = "i: u32 = 0; while i < len(v) { v[i] = 1; i = i + u32(1) }"
	for _, test := range []struct {
		name, body string
		want       bool
	}{
		{"shadowed_span_snapshot", "storage ? | .Small(v) => { " + captured + " } | .Wide(w) => { }", false},
		{"shadowed_span_direct", "storage ? | .Small(v) => { " + direct + " } | .Wide(w) => { }", false},
		{"unshadowed_span_in_sibling", "storage ? | .Small(v) => { } | .Wide(w) => { " + captured + " }", true},
		{"sibling_cannot_widen_index", "flag ? { n: u32 = len(v); i: u8 = 0; while i < n { v[i] = 1; i = i + u8(1) } } | { i: u32 = 0; _ = i }", false},
		{"sibling_cannot_narrow_index", "flag ? { " + captured + " } | { i: u8 = 0; _ = i }", true},
	} {
		t.Run(test.name, func(t *testing.T) {
			fn, functions, _, tc := checkedFillFunction(t, prelude+test.body+" }", "paint")
			if got := AnalyzeLoopRewriteEligibility(fn, functions, tc).VectorMap; got != test.want {
				t.Fatalf("eligibility = %v, want %v", got, test.want)
			}
			if _, got := vectorizeMaps(fn, fn.Body, tc, true); got != test.want {
				t.Fatalf("rewritten = %v, want %v", got, test.want)
			}
		})
	}
}
