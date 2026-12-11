package codegen

import (
	"strings"
	"testing"
)

func TestPortableScalableHelpersGuardBoundsAndNullBase(t *testing.T) {
	u32Ops := []string{
		"splat_active_u32",
		"load_active_u32",
		"store_active_u32",
		"shr_active_u32",
		"any_active_u32",
		"all_active_u32",
		"load_masked_active_u32",
		"store_masked_active_u32",
		"select_active_u32",
		"count_nonzero_active_u32",
		"reduce_add_active_u32",
		"add_active_u32",
		"eq_active_u32",
	}
	for _, member := range u32Ops {
		src := scalableHelperSource(member)
		if !strings.Contains(src, "if (a > 4u) { __builtin_trap(); }") {
			t.Errorf("%s portable branch lacks cap trap:\n%s", member, src)
		}
		if strings.Contains(src, "oak_scalable_u32 r;") {
			t.Errorf("%s leaves result struct uninitialized:\n%s", member, src)
		}
		if strings.HasPrefix(member, "load_") {
			if !strings.Contains(src, "if (a == 0)") || !strings.Contains(src, "if (v.base == 0) { __builtin_trap(); }") {
				t.Errorf("%s lacks empty/NULL base guard:\n%s", member, src)
			}
		}
		if strings.HasPrefix(member, "store_") {
			if !strings.Contains(src, "if (a == 0) { return; }") || !strings.Contains(src, "if (s.base == 0) { __builtin_trap(); }") {
				t.Errorf("%s lacks empty/NULL base guard:\n%s", member, src)
			}
		}
	}
	if src := scalableHelperSource("load_active_u8"); !strings.Contains(src, "if (a > 16u) { __builtin_trap(); }") || !strings.Contains(src, "oak_scalable_u8 r = {0};") {
		t.Errorf("load_active_u8 missing portable cap trap or zero init:\n%s", src)
	}
}

func TestZeroInitializerForScalarTypes(t *testing.T) {
	for _, scalar := range []string{"u8", "u64", "i32", "f16", "bf16", "f32", "f64", "Bool", "u8 *"} {
		if got := zeroInitializerFor(scalar); got != " = 0" {
			t.Errorf("zeroInitializerFor(%q) = %q, want %q", scalar, got, " = 0")
		}
	}
	for _, aggregate := range []string{"u128", "byte", "rune", "f8e4m3", "f8e5m2", "oak_view_u8", "struct Foo"} {
		if got := zeroInitializerFor(aggregate); got != " = {0}" {
			t.Errorf("zeroInitializerFor(%q) = %q, want %q", aggregate, got, " = {0}")
		}
	}
	if got := zeroInitializerFor("oak_scalable_u32"); got != " = OAK_SCALABLE_ZERO_U32" {
		t.Errorf("zeroInitializerFor(%q) = %q, want %q", "oak_scalable_u32", got, " = OAK_SCALABLE_ZERO_U32")
	}
}

func TestVolatileZeroAndHostReadGuards(t *testing.T) {
	src := `package main

wipe: (s: [*]u64): () {
  volatile_zero(s)
}

main: (): i32 {
  buf: [2]u64
  wipe(span(&buf))
  0
}
`
	c := generateC(t, src)
	if !strings.Contains(c, "if ((size_t)s.len > SIZE_MAX / sizeof(*s.base)) { __builtin_trap(); }") {
		t.Fatalf("volatile_zero helper missing multiplication overflow guard:\n%s", c)
	}

	cg := New("main", nil)
	cg.usesHostRead = true
	cg.emitHostReads()
	hostReadC := cg.output.String()
	if !strings.Contains(hostReadC, "if (len > (size_t)1073741824) { len = (size_t)1073741824; }") {
		t.Fatalf("oak_host_read missing 1 GiB length clamp:\n%s", hostReadC)
	}
}

func TestFloatTruncSequencedBeforeEffect(t *testing.T) {
	src := `package main

bump: (c: [*]i32): i32 {
  c[0] = c[0] + i32(1)
  c[0]
}

probe: (x: f32, c: [*]i32): i32 = i32_trunc_f32(x) + bump(c)
`
	c := generateC(t, src)
	var lines []string
	for _, line := range strings.Split(c, "\n") {
		if strings.Contains(line, " oak__seq_") && strings.Contains(line, " = ") {
			lines = append(lines, line)
		}
	}
	if len(lines) != 2 || !strings.Contains(lines[0], "oak_conv_i32_trunc_f32") || !strings.Contains(lines[1], "oak_bump") {
		t.Fatalf("expected i32_trunc_f32 sequenced before bump, got temporaries: %v\n%s", lines, c)
	}
}
