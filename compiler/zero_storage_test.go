package compiler

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// Storage declared without a value, in the C the backend emits (library
// request D101, docs/spec/90-backend.md section 6).
//
// One function writes the zero of a type for a global and for a local
// (codegen.zeroInitializer; its rows are in codegen/zero_initializer_test.go).
// These tests give what it writes to the C compiler, with the flags the
// drivers pass, at two optimization levels, and run the program:
//
//   - a global of a simd vector, which is a struct of its lanes, was
//     `static u32x4 x = 0;`, and a global of the type of a sealed import,
//     a typedef of the package's struct, was the same: "initializing
//     'u32x4' (aka 'struct oak_u32x4') with an expression of incompatible
//     type 'int'" in every build of a program `oak vet` accepts, where the
//     same declaration as a local built;
//   - an array whose inner dimension has no elements, `[2][0]u8`, was
//     `= {0}` as a global and as a local: "initializer for aggregate with
//     no elements requires explicit braces";
//   - a global of `u128`, of an 8-bit float or of one of fifteen c scalars
//     was `= 0` where a local of the type was `= {0}`. Both built. The
//     global takes the local's braces now, the one text of a program that
//     built before that moved, and the C compiler says nothing of it.

// buildAndRunAt compiles emitted C at an optimization level with the
// drivers' flags, requires that the C compiler says nothing, runs the
// program and returns its exit status.
func buildAndRunAt(t *testing.T, code, level string) int {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	file := filepath.Join(dir, "program.c")
	if err := os.WriteFile(file, []byte(code), 0o644); err != nil {
		t.Fatal(err)
	}
	binary := filepath.Join(dir, "program")
	arguments := append(append([]string{}, testCFlags...), level, "-o", binary, file)
	if out, err := exec.Command(cc, arguments...).CombinedOutput(); err != nil || len(out) != 0 {
		t.Fatalf("the C compiler at %s: %v\n%s", level, err, out)
	}
	err = exec.Command(binary).Run()
	if err == nil {
		return 0
	}
	var exit *exec.ExitError
	if !errors.As(err, &exit) || exit.ExitCode() < 0 {
		t.Fatalf("the program at %s: %v", level, err)
	}
	return exit.ExitCode()
}

// zeroTail ends a program with a main that gives 42 when probe, which
// counts what does not read as zero, gives 0.
const zeroTail = "\nmain: (): i32 = i32(u8_trunc_u32(probe())) + 42\n"

func TestGlobalsWithoutAValueBuildAndRun(t *testing.T) {
	section := ".oak_zero"
	if runtime.GOOS == "darwin" {
		section = "__DATA,__oak_zero"
	}
	for name, tt := range map[string]struct {
		source string
		// declared are the globals' declarations in the emitted C.
		declared []string
	}{
		"the eighteen scalars a local wrote in braces": {
			source: `z_wide: u128
z_narrow: f8e4m3
z_narrower: f8e5m2
z_char: c.Char
z_int8: c.Int8
z_int16: c.Int16
z_int32: c.Int32
z_int64: c.Int64
z_uint8: c.UInt8
z_uint16: c.UInt16
z_uint32: c.UInt32
z_uint64: c.UInt64
z_cint: c.Int
z_cuint: c.UInt
z_long: c.Long
z_ulong: c.ULong
z_float: c.Float
z_double: c.Double

probe: (): u32 {
  no_long: c.Long
  no_ulong: c.ULong
  u32(0) + (z_wide == u128(0) ? u32(0) | u32(1)) + (f32(z_narrow) == 0.0 ? u32(0) | u32(1)) + (f32(z_narrower) == 0.0 ? u32(0) | u32(1)) + (u8(z_char) == u8(0) ? u32(0) | u32(1)) + (i8(z_int8) == i8(0) ? u32(0) | u32(1)) + (i16(z_int16) == i16(0) ? u32(0) | u32(1)) + (i32(z_int32) == i32(0) ? u32(0) | u32(1)) + (i64(z_int64) == i64(0) ? u32(0) | u32(1)) + (u8(z_uint8) == u8(0) ? u32(0) | u32(1)) + (u16(z_uint16) == u16(0) ? u32(0) | u32(1)) + (u32(z_uint32) == u32(0) ? u32(0) | u32(1)) + (u64(z_uint64) == u64(0) ? u32(0) | u32(1)) + (i32(z_cint) == i32(0) ? u32(0) | u32(1)) + (u32(z_cuint) == u32(0) ? u32(0) | u32(1)) + (z_long == no_long ? u32(0) | u32(1)) + (z_ulong == no_ulong ? u32(0) | u32(1)) + (f32(z_float) == 0.0 ? u32(0) | u32(1)) + (f64(z_double) == 0.0 ? u32(0) | u32(1))
}
`,
			declared: []string{
				"static u128 z_wide = {0};", "static f8e4m3 z_narrow = {0};", "static f8e5m2 z_narrower = {0};",
				"static char z_char = {0};", "static int8_t z_int8 = {0};", "static int16_t z_int16 = {0};",
				"static int32_t z_int32 = {0};", "static int64_t z_int64 = {0};", "static uint8_t z_uint8 = {0};",
				"static uint16_t z_uint16 = {0};", "static uint32_t z_uint32 = {0};", "static uint64_t z_uint64 = {0};",
				"static int z_cint = {0};", "static unsigned int z_cuint = {0};", "static long z_long = {0};",
				"static unsigned long z_ulong = {0};", "static float z_float = {0};", "static double z_double = {0};",
			},
		},
		"the six simd vectors, one placed, one in a field, one in an element": {
			source: `z_bytes: simd.U8x16
z_halves: simd.U16x8
z_words: simd.U32x4
z_doubles: simd.U64x2
z_singles: simd.F32x4
z_reals: simd.F64x2
z_placed: simd.U32x4 (section: "` + section + `")
Holder: type = struct { v: simd.U32x4, n: u8 }
z_held: Holder
z_row: [2]simd.U32x4

probe: (): u32 {
  simd.movemask_u8x16(z_bytes) + (simd.any_u16x8(z_halves) ? u32(1) | u32(0)) + (simd.any_u32x4(z_words) ? u32(1) | u32(0)) + (simd.any_u64x2(z_doubles) ? u32(1) | u32(0)) + (simd.extract_f32x4(z_singles, u32(3)) == 0.0 ? u32(0) | u32(1)) + (simd.extract_f64x2(z_reals, u32(1)) == 0.0 ? u32(0) | u32(1)) + (simd.any_u32x4(z_placed) ? u32(1) | u32(0)) + (simd.any_u32x4(z_held.v) ? u32(1) | u32(z_held.n)) + (simd.any_u32x4(z_row[1]) ? u32(1) | u32(0))
}
`,
			declared: []string{
				"static u8x16 z_bytes = {0};", "static u16x8 z_halves = {0};", "static u32x4 z_words = {0};",
				"static u64x2 z_doubles = {0};", "static f32x4 z_singles = {0};", "static f64x2 z_reals = {0};",
				"static u32x4 z_placed = {0};", "static oak_Holder z_held = {0};", "static oak_arr_u32x4_2 z_row = {0};",
			},
		},
		"arrays with an inner dimension of no elements": {
			source: `rows: [2][0]u8
grids: [3][2][0]u8

probe: (): u32 {
  local: [2][0]u8
  u32(len(rows)) + u32(len(grids)) + u32(len(local)) - u32(7)
}
`,
			declared: []string{
				"static oak_arr_oak_arr_u8_0_2 rows = { { } };",
				"static oak_arr_oak_arr_oak_arr_u8_0_2_3 grids = { { } };",
				"oak_arr_oak_arr_u8_0_2 local = { { } };",
			},
		},
	} {
		t.Run(name, func(t *testing.T) {
			code, err := New().WithSource("zero.oak", tt.source+zeroTail).EmitC().Get()
			if err != nil {
				t.Fatalf("EmitC = %v, want C", err)
			}
			// A declaration is read with single spaces: the emitter pads a
			// statement of a body.
			flat := strings.ReplaceAll(strings.Join(strings.Fields(code), " "), " ;", ";")
			for _, declaration := range tt.declared {
				if !strings.Contains(flat, declaration) {
					t.Errorf("the emitted C does not declare %q", declaration)
				}
			}
			if t.Failed() {
				t.Fatalf("the emitted C:\n%s", code)
			}
			for _, level := range []string{"-O0", "-O2"} {
				if status := buildAndRunAt(t, code, level); status != 42 {
					t.Errorf("at %s the program exits with %d, want 42: a global declared without a value does not read as zero", level, status)
				}
			}
		})
	}
}

// The type of a sealed import (docs/spec/83-modules.md section 6.3) is a
// fresh type the backend writes as a typedef of the package's. It has no
// declaration of its own, so a global of it was neither a builtin nor a
// declared name to the emitter, which wrote `= 0` for the struct.
func TestAGlobalOfASealedImportsTypeBuildsAndRuns(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/zeroes\noak 0.1.0\n",
		"fnv/fnv.oak": `package fnv

pub Key: type = struct { v: u64, n: u8 }

pub key: (v: u64): Key = Key { v: v, n: 0 }

pub hash: (k: Key): u64 = k.v + u64(k.n)
`,
		"main.oak": `package main

h: { Key: type, key: (u64) -> Key, hash: (Key) -> u64 } = import("example.com/zeroes/fnv")

held: h.Key

probe: (): u32 {
  local: h.Key
  u32(u8_trunc_u64(h.hash(held))) + u32(u8_trunc_u64(h.hash(local)))
}
` + zeroTail,
	})
	code, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC = %v, want C", err)
	}
	flat := strings.ReplaceAll(strings.Join(strings.Fields(code), " "), " ;", ";")
	for _, declaration := range []string{" held = {0};", " local = {0};"} {
		if !strings.Contains(flat, declaration) {
			t.Fatalf("the emitted C has no declaration ending in %q:\n%s", declaration, code)
		}
	}
	for _, level := range []string{"-O0", "-O2"} {
		if status := buildAndRunAt(t, code, level); status != 42 {
			t.Errorf("at %s the program exits with %d, want 42", level, status)
		}
	}
}

// scalableLocals is a program whose function `probe`, or the realization
// `probe` is dispatched to on a feature, declares both scalable vectors,
// without a value or with their zero written.
func scalableLocals(feature string, written bool) string {
	bytes, words := "bytes: simd.ScalableU8", "words: simd.ScalableU32"
	if written {
		bytes += " = simd.splat_active_u8(u8(0), a)"
		words += " = simd.splat_active_u32(u32(0), b)"
	}
	body := "  a := simd.active_u8(u32(4))\n  b := simd.active_u32(u32(4))\n  " + bytes + "\n  " + words + "\n" +
		"  u32(0) + (simd.any_active_u8(bytes, a) ? u32(1) | u32(0)) + simd.reduce_add_active_u32(words, b)\n"
	if feature == "" {
		return "probe: (): u32 {\n" + body + "}\n" + zeroTail
	}
	return "probe: (): u32 dispatch { " + feature + ": probe_realized } = {\n  u32(0)\n}\n\nprobe_realized: (): u32 = {\n" + body + "}\n" + zeroTail
}

// A local of a scalable vector declared without a value was `= {0}`
// whatever its C type (docs/spec/90-backend.md section 6). In an ordinary
// function on a target without a scalable extension the type is a struct,
// and the program built. In the realization a function is dispatched to
// on `sve` the type is SVE's sizeless vector wherever the C compiler has
// <arm_sve.h>, on any AArch64 processor, since the realization is compiled
// for the feature and run only where the processor has it: every build of
// such a program stopped in the C compiler, on a machine without SVE as on
// one with it, where the same realization with the vector written built.
//
// Each program is built here with the drivers' flags at two optimization
// levels and run. What runs is the baseline on a processor without the
// feature, so the test says which realizations this C compiler compiled
// for their feature and which slots are inert on this target; it does not
// run one. codegen's TestAScalableVectorWithoutAValueCompilesWhereItIsSizeless
// gives the same C to a compiler for the targets whose baseline has the
// feature.
func TestAScalableVectorWithoutAValueBuildsAndRuns(t *testing.T) {
	cc, ccErr := exec.LookPath("cc")
	for _, tt := range []struct {
		name, feature string
		// sizeless is the zero of the realization's vector where the C
		// compiler compiles it for the feature.
		sizeless string
	}{
		{"an ordinary function", "", ""},
		{"a realization for sve", "sve", "svdup_n_u8(0)"},
		{"a realization for sve2", "sve2", "svdup_n_u8(0)"},
		{"a realization for rvv", "rvv", "__riscv_vmv_v_x_u8m1(0, __riscv_vsetvlmax_e8m1())"},
	} {
		for _, written := range []bool{false, true} {
			name := tt.name
			if written {
				name += ", the vectors written"
			}
			t.Run(name, func(t *testing.T) {
				code, err := New().WithSource("zero.oak", scalableLocals(tt.feature, written)).EmitC().Get()
				if err != nil {
					t.Fatalf("EmitC = %v, want C", err)
				}
				if defines := strings.Contains(code, "OAK_SCALABLE_ZERO"); defines == written {
					t.Fatalf("the emitted C names the zero of a scalable vector: %v, and the program declares one without a value: %v", defines, !written)
				}
				for _, level := range []string{"-O0", "-O2"} {
					if status := buildAndRunAt(t, code, level); status != 42 {
						t.Errorf("at %s the program exits with %d, want 42", level, status)
					}
				}
				if written || tt.feature == "" || ccErr != nil {
					return
				}
				// Which carrier the realization's vector has here: the
				// preprocessor's output holds the zero it was declared with.
				file := filepath.Join(t.TempDir(), "program.c")
				if err := os.WriteFile(file, []byte(code), 0o644); err != nil {
					t.Fatal(err)
				}
				out, err := exec.Command(cc, append(append([]string{}, testCFlags...), "-E", file)...).Output()
				if err != nil {
					t.Fatalf("the C preprocessor: %v", err)
				}
				flat := strings.ReplaceAll(strings.Join(strings.Fields(string(out)), " "), " ;", ";")
				switch {
				case strings.Contains(flat, "bytes = "+tt.sizeless+";"):
					t.Logf("%s on %s/%s: the realization is compiled for the feature, its vectors sizeless; the baseline ran", tt.feature, runtime.GOOS, runtime.GOARCH)
				case strings.Contains(flat, "bytes = {0};"):
					t.Logf("%s on %s/%s: the slot is inert, or the C compiler has no header for the feature; the realization's vectors are the baseline's struct", tt.feature, runtime.GOOS, runtime.GOARCH)
				default:
					t.Logf("%s on %s/%s: the realization is not compiled for this target", tt.feature, runtime.GOOS, runtime.GOARCH)
				}
			})
		}
	}
}
