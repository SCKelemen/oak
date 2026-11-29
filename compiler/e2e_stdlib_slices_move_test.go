package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

func TestSliceMoveRealization(t *testing.T) {
	const source = `
shift: (s: [*]u32, d: u32, from: u32, n: u32): Bool =
  slices.move_within(s,d,from,n) ? | .Ok(k) => k == n | .Err(e) => false
main: (): i32 = 0
`
	comp := slicesPackage(t, source)
	code, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	const intrinsic = "__builtin_memmove("
	if !strings.Contains(cFunctionBody(t, code, "oak_slices__move_uelements_u32"), intrinsic) {
		t.Fatal("expected hosted primitive move specialization")
	}
	const harness = `
#undef main
#if !__STDC_HOSTED__ || defined(OAK_FREESTANDING)
int64_t oak_host_write(int64_t fd, const uint8_t *buf, size_t len) {
  (void)fd; (void)buf; (void)len;
  __builtin_trap();
}
#endif
int main(void) {
  if (!oak_shift((oak_span_u32){0, 0}, 0, 0, 0)) return 1;
  for (u32 d = 0; d <= 17; ++d) {
    for (u32 s = 0; s <= 17; ++s) {
      for (u32 n = 0; n <= 17; ++n) {
        u32 row[16], original[16];
        for (u32 i = 0; i < 16; ++i) row[i] = original[i] = 65536 + i;
        int fits = d+n <= 16 && s+n <= 16;
        if (oak_shift((oak_span_u32){row,16}, d, s, n) != fits) return 2;
        for (u32 i = 0; i < 16; ++i) {
          u32 expected = fits && d <= i && i < d+n ? original[s+i-d] : original[i];
          if (row[i] != expected) return 3;
        }
      }
    }
  }
  return 0;
}
`
	program := "#define main oak_test_main\n" + code + harness
	for _, tc := range []struct {
		name  string
		flags []string
	}{
		{"hosted", []string{"-O2"}},
		{"portable", []string{"-O2", "-DOAK_PORTABLE_INTRINSICS", "-D__builtin_memmove=unexpected_host_call"}},
		{"freestanding", []string{"-O2", "-ffreestanding", "-D__builtin_memmove=unexpected_host_call"}},
		{"sanitized", []string{"-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if exit, abnormal := runSliceC(t, "slice_move", program, nil, tc.flags...); exit != 0 || abnormal {
				t.Fatalf("move failed: exit %d, abnormal %v", exit, abnormal)
			}
		})
	}
	audited, err := comp.WithElisionAudit().EmitC().Get()
	if err != nil || strings.Contains(audited, intrinsic) {
		t.Fatalf("audit must execute the Oak stores: %v", err)
	}
	original := stdlib.Packages["slices"]
	t.Cleanup(func() { stdlib.Packages["slices"] = original })
	stdlib.Packages["slices"] = strings.Replace(original, "dst < src ?", "dst > src ?", 1)
	edited, err := slicesPackage(t, source).EmitC().Get()
	if err != nil || strings.Contains(edited, intrinsic) {
		t.Fatalf("changed loop must execute the new Oak body: %v", err)
	}
}
