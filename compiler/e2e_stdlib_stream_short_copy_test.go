package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// Exercise the C boundary as well as legal Oak borrows. A foreign caller
// can supply overlapping descriptors. The old forward loop is the oracle
// for those cases, including when an earlier store changes a later load.
const shortCopyHarness = `
#undef main
#include <stdlib.h>
#include <string.h>
int main(void) {
  if (oak_stream__copy_uprefix((oak_span_u8){0,0}, (oak_view_u8){0,0}) != 0) return 1;
  const size_t starts[] = {0, 15, 16, 17, 24, 80, 99};
  for (u32 src_len = 0; src_len <= 80; ++src_len) {
    for (u32 dst_len = 0; dst_len <= 80; ++dst_len) {
      u32 n = src_len < dst_len ? src_len : dst_len;
      for (size_t j = 0; j < sizeof starts / sizeof starts[0]; ++j) {
        size_t dst = starts[j];
        u8 got[180], want[180];
        for (size_t i = 0; i < sizeof got; ++i) got[i] = (u8)(29*i + 13);
        memcpy(want, got, sizeof got);
        for (u32 i = 0; i < n; ++i) want[dst+i] = want[16+i];
        u32 count = oak_stream__copy_uprefix((oak_span_u8){got+dst,dst_len},
                                            (oak_view_u8){got+16,src_len});
        if (count != n || memcmp(got, want, sizeof got)) return 2;
      }
    }
  }
  // Exactly sized, unaligned allocations put the first byte after the
  // transfer in the sanitizer's red zone for both reads and writes.
  for (u32 n = 1; n <= 80; ++n) {
    u8 *src = malloc(n+1), *dst = malloc(n+1);
    if (!src || !dst) return 3;
    for (u32 i = 0; i <= n; ++i) { src[i] = (u8)(19*i); dst[i] = 0xa5; }
    u32 count = oak_stream__copy_uprefix((oak_span_u8){dst+1,n}, (oak_view_u8){src+1,n});
    if (count != n || dst[0] != 0xa5 || memcmp(dst+1, src+1, n)) return 4;
    free(src);
    free(dst);
  }
  return 0;
}
`

func TestE2EStdlibStreamCopyShort(t *testing.T) {
	comp := New().WithPackageDir(streamPackageModule(t))
	code, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(cFunctionBody(t, code, "oak_stream__copy_uprefix"), "__builtin_memcpy_inline") {
		t.Fatal("embedded prefix kernel did not receive the short-copy realization")
	}
	program := "#define main oak_stream_fixture_main\n" + code + shortCopyHarness
	for _, tc := range []struct {
		name  string
		flags []string
	}{
		{"optimized", []string{"-O2"}},
		{"portable", []string{"-O2", "-DOAK_PORTABLE_INTRINSICS"}},
		{"sanitized", []string{"-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if exit, abnormal := runSliceC(t, "short_copy", program, nil, tc.flags...); exit != 0 || abnormal {
				t.Fatalf("kernel disagrees with forward copy: exit %d, abnormal %v", exit, abnormal)
			}
		})
	}
	t.Run("missing_tail", func(t *testing.T) {
		const tail = "__builtin_memcpy_inline(dst.base + (n - 16), src.base + (n - 16), 16);"
		if strings.Count(code, tail) != 1 {
			t.Fatal("expected one 16-byte tail store")
		}
		// Check that the harness detects loss of the tail. A compiler
		// without the inline builtin always runs the portable Oak loop.
		const gate = `
#ifndef __has_builtin
#define __has_builtin(x) 0
#endif
#if __has_builtin(__builtin_memcpy_inline) && __has_builtin(__builtin_constant_p)
`
		mutant := strings.Replace(code, tail, "", 1)
		testProgram := "#define main oak_stream_fixture_main\n" + mutant + gate + shortCopyHarness +
			"\n#else\n#undef main\nint main(void) { return 77; }\n#endif\n"
		exit, abnormal := runSliceC(t, "missing_tail", testProgram, nil, "-O2")
		if !abnormal && exit == 77 {
			t.Skip("C compiler uses the portable kernel")
		}
		if abnormal || exit != 2 {
			t.Fatalf("expected the byte comparison to catch the missing tail, got %d, abnormal %v", exit, abnormal)
		}
	})
	audited, err := comp.WithElisionAudit().EmitC().Get()
	if err != nil || strings.Contains(audited, "__builtin_memcpy_inline") {
		t.Fatalf("elision audit must execute the checked Oak body: %v", err)
	}
	original := stdlib.Packages["stream"]
	t.Cleanup(func() { stdlib.Packages["stream"] = original })
	stdlib.Packages["stream"] = strings.Replace(original, "dst[i] = src[i]", "dst[i] = src[i] ^ u8(1)", 1)
	edited, err := New().WithPackageDir(streamPackageModule(t)).EmitC().Get()
	if err != nil || strings.Contains(edited, "__builtin_memcpy_inline") {
		t.Fatalf("edited kernel must execute its new body: %v", err)
	}
}
