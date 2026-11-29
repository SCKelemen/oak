package nativegen

import "testing"

// A scalar population count goes through a vector register. On a target
// whose lane has no SIMD the body is not lowered natively, so no function
// is realized as a count there; a leading-zero count, a general-register
// instruction, lowers either way.
func TestScalarCountNeedsSIMD(t *testing.T) {
	const source = `
pub ones: (x: u32): u32 = arm64.cnt32(x)
pub zeros: (x: u32): u32 = arm64.clz32(x)
main: (): i32 = 0
`
	fn, functions, _, tc := checkedFillFunction(t, source, "ones")
	if _, err := CompileFor(Lane{}, fn, functions, nil, nil, nil, tc); err != nil {
		t.Fatalf("the count must lower with SIMD: %v", err)
	}
	_, err := CompileFor(Lane{NoSIMD: true}, fn, functions, nil, nil, nil, tc)
	if _, outside := err.(Unsupported); !outside {
		t.Fatalf("the count without SIMD: %v, want unsupported", err)
	}
	if _, err := CompileFor(Lane{NoSIMD: true}, functions["zeros"], functions, nil, nil, nil, tc); err != nil {
		t.Fatalf("clz without SIMD: %v", err)
	}
}
