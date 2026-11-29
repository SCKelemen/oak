package compiler

import (
	"runtime"
	"strings"
	"testing"
)

// User-facing layout introspection and compile-time assertion
// (docs/spec/40-records.md §6b): size_of/align_of/offset_of lower to
// sizeof/_Alignof/offsetof over the emitted type, Oak decides each
// static_assert before any C exists, and the emitted C holds the C compiler
// to every number Oak's layout model gave.
func TestE2ELayoutIntrospection(t *testing.T) {
	src := `
Ring: type = struct {
  head: u32
  tail: u32
  buffer: [8]u8
}

Line: type = struct(align: 64) {
  cell: u32
}

static_assert(size_of[Ring]() == u32(16))
static_assert(offset_of[Ring](tail) == u32(4))
static_assert(align_of[Line]() == u32(64))

main: (): i32 {
  static_assert(offset_of[Ring](buffer) == u32(8))
  assert(size_of[Ring]() == u32(16))
  assert(size_of[u64]() == u32(8))
  assert(align_of[Line]() == u32(64))
  assert(offset_of[Ring](tail) == u32(4))
  42
}
`
	output, err := New().WithSource("layoutq.oak", src).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	for _, want := range []string{
		"sizeof(oak_Ring)", "offsetof(oak_Ring, tail)", "_Alignof(oak_Line)",
		"typedef char oak_layout_models_disagree_size_of_Ring[ (((u32)sizeof(oak_Ring)) == 16u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_offset_of_Ring__tail[ (((u32)offsetof(oak_Ring, tail)) == 4u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_offset_of_Ring__buffer[ (((u32)offsetof(oak_Ring, buffer)) == 8u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_align_of_Line[ (((u32)_Alignof(oak_Line)) == 64u) ? 1 : -1 ];",
		"typedef char oak_layout_models_disagree_size_of_u64[ (((u32)sizeof(u64)) == 8u) ? 1 : -1 ];",
	} {
		if !strings.Contains(output, want) {
			t.Fatalf("emitted C lacks %q:\n%s", want, output)
		}
	}
	// A claim Oak decided is not handed to the C compiler to decide again.
	if strings.Contains(output, "oak_static_assert_") || strings.Contains(output, "sizeof(char[") {
		t.Fatalf("emitted C still states a claim for the C compiler:\n%s", output)
	}
	code, abnormal := buildAndRun(t, "layoutq", src)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// A false static_assert fails the build in Oak, with its coded diagnostic,
// before any C is emitted: it used to reach the C compiler and fail there
// (compiler/static_assert_test.go holds the other lanes to the same).
func TestE2EStaticAssertFailsTheBuild(t *testing.T) {
	output, err := New().WithSource("badassert.oak", `
Ring: type = struct {
  head: u32
  tail: u32
}

static_assert(size_of[Ring]() == u32(64))

main: (): i32 = 42
`).EmitC().Get()
	if err == nil || output != "" {
		t.Fatalf("a false static_assert must fail the build before C is emitted, got error %v and C:\n%s", err, output)
	}
	for _, want := range []string{CodeStaticAssert, "static_assert failed: size_of[Ring]() == u32(64) is false: the left side is 8 and the right side is 64"} {
		if !strings.Contains(err.Error(), want) {
			t.Fatalf("the rejection lacks %q: %v", want, err)
		}
	}
}

// Section placement for statics (docs/spec/65-machine-memory.md).
func TestE2ESectionPlacement(t *testing.T) {
	section := ".oakring"
	if runtime.GOOS == "darwin" {
		section = "__DATA,oakring"
	}
	src := `
ring: [4]u64 (section: "` + section + `")
counter: u32 (section: "` + section + `") = 40

main: (): i32 {
  ring[u32(1)] = u64(2)
  assert(counter + u32_trunc_u64(ring[u32(1)]) == u32(42))
  42
}
`
	output, err := New().WithSource("section.oak", src).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	if strings.Count(output, `__attribute__((section("`+section+`")))`) != 2 {
		t.Fatalf("section attribute not emitted for both statics:\n%s", output)
	}
	code, abnormal := buildAndRun(t, "section", src)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// address_of names an asm-backed function's code symbol — the vector-table
// install path — and nothing else.
func TestE2EAddressOfAsmFunction(t *testing.T) {
	requireArm64Host(t)
	comp := New().WithSource("addrof.oak", `
add_asm: (left, right: u32) -> u32

main: (): i32 {
  entry: u64 = address_of(add_asm)
  assert(entry != u64(0))
  assert(add_asm(u32(40), u32(2)) == u32(42))
  42
}
`).WithAsmUnit("add.arm64.oakasm", `
add_asm: (left, right: u32) -> u32 = {
  bind w0 = left
  bind w1 = right
  add w0, w0, w1
  ret
}
`)
	_, code, abnormal := buildAndRunFrom(t, "addrof", comp)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	_, err := New().WithSource("addrbad.oak", "plain: (x: u32): u32 = x\nmain: (): i32 {\n  a: u64 = address_of(plain)\n  42\n}\n").EmitC().Get()
	if err == nil || !strings.Contains(err.Error(), "admits only asm-backed") {
		t.Fatalf("address_of of an ordinary function must be rejected, got %v", err)
	}
}

func TestLayoutBuiltinRejections(t *testing.T) {
	for name, src := range map[string]string{
		"runtime static_assert": "main: (): i32 {\n  x: u32 = 5\n  static_assert(x == u32(5))\n  42\n}\n",
		"unknown field":         "R: type = struct { a: u32 }\nmain: (): i32 {\n  assert(offset_of[R](b) == u32(0))\n  42\n}\n",
		"section spelling":      "ring: [4]u64 (section: \"bad name\")\nmain: (): i32 = 42\n",
	} {
		if _, err := New().WithSource(name+".oak", src).EmitC().Get(); err == nil {
			t.Fatalf("%s must be rejected", name)
		}
	}
}
