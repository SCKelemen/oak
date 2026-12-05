package typechecker

import (
	"strings"
	"testing"
)

func TestScalableActiveShapeMismatchRejected(t *testing.T) {
	cases := []struct {
		name   string
		source string
		want   string
	}{
		{
			name: "direct active_u8 passed to load_active_u32",
			source: `
f: (words: []u32): u32 {
  chunk: simd.ScalableU32 = simd.load_active_u32(words, u32(0), simd.active_u8(u32(16)))
  simd.reduce_add_active_u32(chunk, simd.active_u32(u32(4)))
}
`,
			want: "simd.load_active_u32 expects an active extent from simd.active_u32, got one from simd.active_u8",
		},
		{
			name: "bound active_u8 passed to load_active_u32",
			source: `
f: (words: []u32): u32 {
  active: simd.Active = simd.active_u8(u32(16))
  chunk: simd.ScalableU32 = simd.load_active_u32(words, u32(0), active)
  simd.reduce_add_active_u32(chunk, simd.active_u32(u32(4)))
}
`,
			want: "simd.load_active_u32 expects an active extent from simd.active_u32, got one from simd.active_u8",
		},
		{
			name: "bound active_u32 passed to load_active_u8",
			source: `
f: (bytes: []u8): Bool {
  active: simd.Active = simd.active_u32(u32(4))
  chunk: simd.ScalableU8 = simd.load_active_u8(bytes, u32(0), active)
  simd.any_active_u8(chunk, simd.active_u8(u32(4)))
}
`,
			want: "simd.load_active_u8 expects an active extent from simd.active_u8, got one from simd.active_u32",
		},
		{
			name: "aliased active_u8 passed to splat_active_u32",
			source: `
f: (): u32 {
  a: simd.Active = simd.active_u8(u32(16))
  b: simd.Active = a
  v: simd.ScalableU32 = simd.splat_active_u32(u32(7), b)
  simd.reduce_add_active_u32(v, simd.active_u32(u32(4)))
}
`,
			want: "simd.splat_active_u32 expects an active extent from simd.active_u32, got one from simd.active_u8",
		},
		{
			name: "loop-carried reassignment from active_u32 to active_u8",
			source: `
f: (words: []u32): u32 {
  active: simd.Active = simd.active_u32(u32(4))
  i: u32 = u32(0)
  total: u32 = u32(0)
  while i < u32(2) {
    chunk: simd.ScalableU32 = simd.load_active_u32(words, u32(0), active)
    total = total + simd.reduce_add_active_u32(chunk, simd.active_u32(u32(4)))
    active = simd.active_u8(u32(16))
    i = i + u32(1)
  }
  total
}
`,
			want: "simd.load_active_u32 expects an active extent from simd.active_u32, got one from simd.active_u8",
		},
		{
			name: "conditional mixing active_u8 and active_u32",
			source: `
f: (flag: Bool, words: []u32): u32 {
  active: simd.Active = flag ? simd.active_u8(u32(16)) | simd.active_u32(u32(4))
  chunk: simd.ScalableU32 = simd.load_active_u32(words, u32(0), active)
  simd.reduce_add_active_u32(chunk, simd.active_u32(u32(4)))
}
`,
			want: "simd.load_active_u32 expects an active extent from simd.active_u32, got one from simd.active_u8",
		},
	}

	for _, tcCase := range cases {
		t.Run(tcCase.name, func(t *testing.T) {
			tc := setupTypeChecker(tcCase.source)
			program := parseProgram(tcCase.source)
			tc.CheckProgram(program)
			all := strings.Join(tc.Errors(), "\n")
			if !strings.Contains(all, tcCase.want) {
				t.Fatalf("expected error containing %q, got:\n%s", tcCase.want, all)
			}
		})
	}
}

func TestScalableActiveMatchingShapesAccepted(t *testing.T) {
	source := `
f: (bytes: []u8, words: []u32): u32 {
  total: u32 = u32(0)
  off: u32 = u32(0)
  while off < u32(len(bytes)) {
    active: simd.Active = simd.active_u8(u32(len(bytes)) - off)
    chunk: simd.ScalableU8 = simd.load_active_u8(bytes, off, active)
    total = total + simd.count_nonzero_active_u8(chunk, active)
    off = off + simd.count(active)
  }
  woff: u32 = u32(0)
  while woff < u32(len(words)) {
    active: simd.Active = simd.active_u32(u32(len(words)) - woff)
    chunk: simd.ScalableU32 = simd.load_active_u32(words, woff, active)
    total = total + simd.reduce_add_active_u32(chunk, active)
    woff = woff + simd.count(active)
  }
  total
}
`
	tc := setupTypeChecker(source)
	program := parseProgram(source)
	tc.CheckProgram(program)
	if len(tc.Errors()) != 0 {
		t.Fatalf("valid scalable active usage rejected: %v", tc.Errors())
	}
}
