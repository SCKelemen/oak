package nativegen

import (
	"reflect"
	"testing"
)

const realizeSource = `
P: type = struct { high: u64, low: u64 }

pub ones: (x: u32): u32 {
  a: u32 = x - ((x >> 1) & 0x55555555)
  b: u32 = (a & 0x33333333) + ((a >> 2) & 0x33333333)
  ((b + (b >> 4)) & 0x0F0F0F0F) * 0x01010101 >> 24
}
pub narrow: (x: u8): u32 = ones(u32(x))
pub turn: (x: u16, count: u32): u16 = (x << u16_trunc_u32(count & 15)) | (x >> u16_trunc_u32((u32(16) - (count & 15)) & 15))
pub wide: (a: u64, b: u64): P = P { high: a, low: b }
pub looped: (x: u32): u32 {
  i: u32 = 0
  while i < x { i = i + u32(1) }
  i
}
pub indexed: (x: u32): u32 {
  t: [4]u32
  t[x & 3]
}
pub signed: (x: i32): i32 = x
pub three: (a: u32, b: u32, c: u32): u32 = a + b + c
pub chooses: (x: u32): u32 = x > u32(3) ? x | u32(3)
pub calls_looped: (x: u32): u32 = looped(x) + u32(1)

pub lz: (x: u32): u32 = arm64.clz32(x)
pub blen: (x: u32): u32 = u32(32) - lz(x)
pub blen8: (x: u8): u32 = blen(u32(x))
pub plain: (x: u32): u32 = x + u32(1)
pub over_plain: (x: u32): u32 = plain(x) + u32(1)
pub branchy: (x: u32): u32 = x > u32(3) ? lz(x) | u32(3)
main: (): i32 = 0
`

// The realization search considers pure straight-line functions over one
// or two fixed-width unsigned operands, and nothing else.
func TestRealizationCandidates(t *testing.T) {
	_, functions, _, _ := checkedFillFunction(t, realizeSource, "ones")
	want := map[string]bool{
		"ones": true, "narrow": true, "turn": true, "wide": true, "lz": true, "blen": true, "blen8": true, "plain": true, "over_plain": true,
		"looped": false, "indexed": false, "signed": false, "three": false, "chooses": false, "calls_looped": false, "branchy": false, "main": false,
	}
	for name, expected := range want {
		fn := functions[name]
		if fn == nil {
			t.Fatalf("%s is not declared", name)
		}
		if got := RealizationCandidate(fn, functions); got != expected {
			t.Errorf("RealizationCandidate(%s) = %v, want %v", name, got, expected)
		}
	}
}

// The expressions a signature admits, in the order they are tried.
func TestRealizationTemplates(t *testing.T) {
	_, functions, _, _ := checkedFillFunction(t, realizeSource, "ones")
	cases := []struct {
		function string
		fields   []string
		want     []string
	}{
		{"ones", nil, []string{
			"arm64.cnt32(x)", "arm64.clz32(x)", "arm64.clz32(arm64.rbit32(x))", "arm64.rbit32(x)", "arm64.rev32(x)",
		}},
		{"narrow", nil, []string{
			"arm64.cnt32(u32(x))", "arm64.clz32(u32(x)) - u32(24)", "arm64.clz32(arm64.rbit32(u32(x) | u32(256)))", "arm64.rbit32(u32(x)) >> 24",
		}},
		{"turn", nil, []string{
			"u16_trunc_u32(arm64.rorv32(u32(x) | (u32(x) << 16), count))",
			"u16_trunc_u32(arm64.rorv32(u32(x) | (u32(x) << 16), u32(0) - count))",
		}},
		{"wide", []string{"high", "low"}, []string{
			"P { high: arm64.umulh(a, b), low: a * b }", "P { high: a * b, low: arm64.umulh(a, b) }",
			"P { high: arm64.umulh(b, a), low: a * b }", "P { high: a * b, low: arm64.umulh(b, a) }",
		}},
		{"three", nil, nil},
	}
	for _, c := range cases {
		if got := RealizationTemplates(functions[c.function], c.fields); !reflect.DeepEqual(got, c.want) {
			t.Errorf("RealizationTemplates(%s) = %q, want %q", c.function, got, c.want)
		}
	}
	if got, want := RealizationSource(functions["turn"], "x"), "turn: (x: u16, count: u32): u16 = x\n"; got != want {
		t.Errorf("RealizationSource = %q, want %q", got, want)
	}
}

// A function that is one expression over instruction functions, directly
// or through another such function, is expanded at its calls; one that
// reaches no instruction, or branches, is not.
func TestInstructionHelpers(t *testing.T) {
	_, functions, _, _ := checkedFillFunction(t, realizeSource, "ones")
	want := map[string]bool{
		"lz": true, "blen": true, "blen8": true,
		"plain": false, "over_plain": false, "branchy": false, "ones": false, "narrow": false, "wide": false, "main": false,
	}
	for name, expected := range want {
		if got := instructionHelper(functions[name], functions); got != expected {
			t.Errorf("instructionHelper(%s) = %v, want %v", name, got, expected)
		}
	}
}
