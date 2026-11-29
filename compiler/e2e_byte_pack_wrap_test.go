package compiler

import (
	"runtime"
	"strings"
	"testing"
)

// Byte-pack recognition (codegen/byte_pack.go) lowers four or eight
// little-endian reads `src[o + u32(K)] .. src[o + u32(K + L - 1)]` into a
// single helper call. Oak's `o + u32(K)` wraps at the checked addition width
// (u32 for u8/u16/u32 offsets, u64 for u64 offsets); computing the base offset
// in u64 for a u32 addition dropped the u32 wrap and trapped where the
// interpreter and native backend returned the packed word.
func TestE2EBytePackWrapsAtCheckedWidth(t *testing.T) {
	wrapU32 := `
pack4: (v: []u8, o: u32): u32 {
  u32(v[o + u32(4)]) | (u32(v[o + u32(5)]) << u32(8)) | (u32(v[o + u32(6)]) << u32(16)) | (u32(v[o + u32(7)]) << u32(24))
}

pack8: (v: []u8, o: u32): u64 {
  u64(v[o + u32(8)]) |
    (u64(v[o + u32(9)]) << u64(8)) |
    (u64(v[o + u32(10)]) << u64(16)) |
    (u64(v[o + u32(11)]) << u64(24)) |
    (u64(v[o + u32(12)]) << u64(32)) |
    (u64(v[o + u32(13)]) << u64(40)) |
    (u64(v[o + u32(14)]) << u64(48)) |
    (u64(v[o + u32(15)]) << u64(56))
}

main: (): i32 {
  data: [8]u8 = [8]u8{ 7, 1, 2, 3, 4, 5, 6, 8 }
  v: []u8 = view(&data)
  w4: u32 = pack4(v, u32(4294967292))
  w4b: u32 = pack4(v, u32(4294967295))
  w8: u64 = pack8(v, u32(4294967288))
  want4: u32 = u32(7) | (u32(1) << u32(8)) | (u32(2) << u32(16)) | (u32(3) << u32(24))
  want4b: u32 = u32(3) | (u32(4) << u32(8)) | (u32(5) << u32(16)) | (u32(6) << u32(24))
  want8: u64 = u64(want4) | ((u64(4) | (u64(5) << u64(8)) | (u64(6) << u64(16)) | (u64(8) << u64(24))) << u64(32))
  w4 == want4 && w4b == want4b && w8 == want8 ? 42 | 1
}
`
	emitted, err := New().WithSource("pack_wrap.oak", wrapU32).EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC failed: %v", err)
	}
	if !strings.Contains(emitted, "oak_byte_pack_le_u32(") || !strings.Contains(emitted, "oak_byte_pack_le_u64(") {
		t.Fatalf("expected byte-pack helpers in emitted C:\n%s", emitted)
	}
	_, code, abnormal := buildAndRunOutput(t, "byte_pack_wrap_u32", wrapU32, "-fsanitize=address,undefined")
	if abnormal || code != 42 {
		t.Fatalf("C lane (ASan/UBSan): exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
	if result := interpretChecked(t, wrapU32); result != 42 {
		t.Fatalf("interpreter: got %d, want 42", result)
	}
	if runtime.GOARCH == "arm64" {
		comp := New().WithSource("pack_wrap.oak", wrapU32).WithNativeBodies().WithNativeAsm()
		_, ncode, nabnormal := buildAndRunFrom(t, "byte_pack_wrap_u32_native", comp)
		if nabnormal || ncode != 42 {
			t.Fatalf("native lane: exit=(%d, abnormal=%v), want 42", ncode, nabnormal)
		}
	}

	// u64 offset wrapping at 2^64 must wrap mod 2^64, while 2^32 - 4 + u32(4)
	// promotes to u64(2^32) and must trap rather than wrapping mod 2^32.
	wrapU64 := `
pack4_u64: (v: []u8, o: u64): u32 {
  u32(v[o + u32(4)]) | (u32(v[o + u32(5)]) << u32(8)) | (u32(v[o + u32(6)]) << u32(16)) | (u32(v[o + u32(7)]) << u32(24))
}

main: (): i32 {
  data: [8]u8 = [8]u8{ 9, 2, 3, 4, 0, 0, 0, 0 }
  v: []u8 = view(&data)
  w: u32 = pack4_u64(v, u64(18446744073709551612))
  want: u32 = u32(9) | (u32(2) << u32(8)) | (u32(3) << u32(16)) | (u32(4) << u32(24))
  w == want ? 42 | 1
}
`
	_, code, abnormal = buildAndRunOutput(t, "byte_pack_wrap_u64", wrapU64, "-fsanitize=address,undefined")
	if abnormal || code != 42 {
		t.Fatalf("u64 wrap C lane: exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
	if result := interpretChecked(t, wrapU64); result != 42 {
		t.Fatalf("u64 wrap interpreter: got %d, want 42", result)
	}
}

func TestE2EBytePackWrapTrapCases(t *testing.T) {
	cases := []struct {
		name   string
		source string
	}{
		{
			name: "u32_wrap_crosses_2_32_mid_pack",
			source: `
pack4: (v: []u8, o: u32): u32 {
  u32(v[o + u32(4)]) | (u32(v[o + u32(5)]) << u32(8)) | (u32(v[o + u32(6)]) << u32(16)) | (u32(v[o + u32(7)]) << u32(24))
}
main: (): i32 {
  data: [8]u8
  v: []u8 = view(&data)
  _ = pack4(v, u32(4294967291))
  0
}
`,
		},
		{
			name: "u32_wrap_exceeds_len_by_one",
			source: `
pack4: (v: []u8, o: u32): u32 {
  u32(v[o + u32(4)]) | (u32(v[o + u32(5)]) << u32(8)) | (u32(v[o + u32(6)]) << u32(16)) | (u32(v[o + u32(7)]) << u32(24))
}
main: (): i32 {
  data: [6]u8
  v: []u8 = view(&data)
  _ = pack4(v, u32(4294967295))
  0
}
`,
		},
		{
			name: "u64_offset_does_not_wrap_at_2_32",
			source: `
pack4_u64: (v: []u8, o: u64): u32 {
  u32(v[o + u32(4)]) | (u32(v[o + u32(5)]) << u32(8)) | (u32(v[o + u32(6)]) << u32(16)) | (u32(v[o + u32(7)]) << u32(24))
}
main: (): i32 {
  data: [8]u8
  v: []u8 = view(&data)
  _ = pack4_u64(v, u64(4294967292))
  0
}
`,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, _, abnormal := buildAndRunOutput(t, "byte_pack_trap_"+tc.name, tc.source, "-fsanitize=address,undefined")
			if !abnormal {
				t.Fatalf("expected out-of-bounds byte pack %s to trap", tc.name)
			}
		})
	}
}
