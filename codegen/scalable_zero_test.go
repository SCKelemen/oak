package codegen

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/semir"
)

// The zero of a scalable vector (docs/spec/93-simd.md section 4,
// docs/spec/90-backend.md section 6, library request D101).
//
// A local `x: simd.ScalableU8` declared without a value was written
// `= {0}` whatever its C type. The type is a struct of lanes on a target
// without a scalable extension, and a sizeless vector where the unit, or a
// realization of a dispatched function, is compiled for SVE or for the
// RISC-V vector extension; no braces initialize a sizeless vector
// ("initializing 'oak_scalable_u8' (aka '__SVUint8_t') with an expression
// of incompatible type 'int'"). A function dispatched to `sve` compiles
// its realization for SVE on every AArch64 target whose C compiler has
// <arm_sve.h>, so a realization with such a local stopped every build
// there, on a processor without SVE as on one with it.
//
// The declaration names a macro now, defined beside each typedef of the
// type: the splat of zero for the sizeless vectors, the braces for the
// struct.

// scalableZeroBaseline declares both scalable vectors without a value in
// an ordinary function.
const scalableZeroBaseline = `
package main

probe: (): u32 {
  a := simd.active_u8(u32(4))
  b := simd.active_u32(u32(4))
  bytes: simd.ScalableU8
  words: simd.ScalableU32
  u32(0) + (simd.any_active_u8(bytes, a) ? u32(1) | u32(0)) + simd.reduce_add_active_u32(words, b)
}

main: (): i32 = i32(u8_trunc_u32(probe())) + 42
`

// scalableZeroRealization declares them in the realization a function is
// dispatched to on a feature.
func scalableZeroRealization(feature string) string {
	return `
package main

probe: (): u32 dispatch { ` + feature + `: probe_realized } = {
  u32(0)
}

probe_realized: (): u32 = {
  a := simd.active_u8(u32(4))
  b := simd.active_u32(u32(4))
  bytes: simd.ScalableU8
  words: simd.ScalableU32
  u32(0) + (simd.any_active_u8(bytes, a) ? u32(1) | u32(0)) + simd.reduce_add_active_u32(words, b)
}

main: (): i32 = i32(u8_trunc_u32(probe())) + 42
`
}

// scalableZeroWritten gives both vectors a value: a unit that declares no
// scalable vector without one.
const scalableZeroWritten = `
package main

probe: (): u32 {
  a := simd.active_u8(u32(4))
  b := simd.active_u32(u32(4))
  bytes: simd.ScalableU8 = simd.splat_active_u8(u8(0), a)
  words: simd.ScalableU32 = simd.splat_active_u32(u32(0), b)
  u32(0) + (simd.any_active_u8(bytes, a) ? u32(1) | u32(0)) + simd.reduce_add_active_u32(words, b)
}

main: (): i32 = i32(u8_trunc_u32(probe())) + 42
`

// flatC reads emitted C with single spaces and nothing before a
// semicolon: the emitter pads a statement of a body.
func flatC(code string) string {
	return strings.ReplaceAll(strings.Join(strings.Fields(code), " "), " ;", ";")
}

func TestAScalableVectorWithoutAValueNamesTheZeroOfItsMode(t *testing.T) {
	t.Run("in an ordinary function", func(t *testing.T) {
		code := generateSourceC(t, scalableZeroBaseline)
		flat := flatC(code)
		for _, want := range []string{
			"oak_scalable_u8 bytes = OAK_SCALABLE_ZERO_U8;",
			"oak_scalable_u32 words = OAK_SCALABLE_ZERO_U32;",
			// Each carrier of the baseline, with its zeros beside its
			// typedefs.
			"typedef vuint32m1_t oak_scalable_u32; #define OAK_SCALABLE_ZERO_U8 __riscv_vmv_v_x_u8m1(0, __riscv_vsetvlmax_e8m1()) #define OAK_SCALABLE_ZERO_U32 __riscv_vmv_v_x_u32m1(0, __riscv_vsetvlmax_e32m1())",
			"typedef svuint32_t oak_scalable_u32; #define OAK_SCALABLE_ZERO_U8 svdup_n_u8(0) #define OAK_SCALABLE_ZERO_U32 svdup_n_u32(0)",
			"typedef struct oak_scalable_u32 { u32 lanes[4]; } oak_scalable_u32; #define OAK_SCALABLE_ZERO_U8 {0} #define OAK_SCALABLE_ZERO_U32 {0}",
		} {
			if !strings.Contains(flat, want) {
				t.Errorf("the emitted C lacks %q", want)
			}
		}
		if t.Failed() {
			t.Logf("the emitted C:\n%s", code)
		}
	})
	for _, mode := range []struct{ feature, suffix, bytes, words string }{
		{"sve", "__sve", "svdup_n_u8(0)", "svdup_n_u32(0)"},
		{"sve2", "__sve", "svdup_n_u8(0)", "svdup_n_u32(0)"},
		{"rvv", "__rvv", "__riscv_vmv_v_x_u8m1(0, __riscv_vsetvlmax_e8m1())", "__riscv_vmv_v_x_u32m1(0, __riscv_vsetvlmax_e32m1())"},
	} {
		t.Run("in a realization for "+mode.feature, func(t *testing.T) {
			code := generateSourceC(t, scalableZeroRealization(mode.feature))
			flat := flatC(code)
			for _, want := range []string{
				"oak_scalable_u8" + mode.suffix + " bytes = OAK_SCALABLE_ZERO_U8" + mode.suffix + ";",
				"oak_scalable_u32" + mode.suffix + " words = OAK_SCALABLE_ZERO_U32" + mode.suffix + ";",
				// The mode's own types, with the feature's zeros.
				"oak_scalable_u32" + mode.suffix + "; #define OAK_SCALABLE_ZERO_U8" + mode.suffix + " " + mode.bytes + " #define OAK_SCALABLE_ZERO_U32" + mode.suffix + " " + mode.words,
				// Where the mode's types alias the baseline's, so do its
				// zeros.
				"typedef oak_scalable_u32 oak_scalable_u32" + mode.suffix + "; #define OAK_SCALABLE_ZERO_U8" + mode.suffix + " OAK_SCALABLE_ZERO_U8 #define OAK_SCALABLE_ZERO_U32" + mode.suffix + " OAK_SCALABLE_ZERO_U32",
				// And the baseline's are defined for them to alias.
				"#define OAK_SCALABLE_ZERO_U8 {0}",
			} {
				if !strings.Contains(flat, want) {
					t.Errorf("the emitted C lacks %q", want)
				}
			}
			if t.Failed() {
				t.Logf("the emitted C:\n%s", code)
			}
		})
	}
	// A unit that declares no scalable vector without a value has its
	// types as it always had them: no zero is defined in it.
	t.Run("in no unit that declares none", func(t *testing.T) {
		for name, source := range map[string]string{
			"an ordinary function": scalableZeroWritten,
			"a realization":        aarch64DispatchSource,
		} {
			code := generateSourceC(t, source)
			if strings.Contains(code, "OAK_SCALABLE_ZERO") {
				t.Errorf("%s: the emitted C defines or names the zero of a scalable vector, and the program declares none without a value", name)
			}
			if !strings.Contains(code, scalableTypedefs) {
				t.Errorf("%s: the scalable types of the baseline are not the text they were", name)
			}
		}
	})
}

// scalableModeZeros is every lowering mode a function can be dispatched
// to (semir.CPUFeatures), with the carrier of its scalable vectors. A mode
// added to the catalog without a row here, or without the zeros beside
// its typedefs, fails TestEveryDispatchModeHasTheZeroOfItsScalableVectors
// and not a build.
var scalableModeZeros = map[string]string{
	"sve": "sve",
	"rvv": "rvv",
}

func TestEveryDispatchModeHasTheZeroOfItsScalableVectors(t *testing.T) {
	// The baseline first: three carriers, each with its zeros.
	baseline := scalableTypedefSource(true)
	for _, carrier := range scalableCarrierTypedefs {
		want := carrier.typedef + scalableZeroDefinitions(carrier.carrier, "")
		if strings.Count(baseline, want) != 1 {
			t.Errorf("the baseline's %s carrier does not define its zeros beside %q", carrier.carrier, strings.TrimSpace(carrier.typedef))
		}
		for _, element := range scalableElements {
			if scalableCarrierZeros[carrier.carrier][element] == "" {
				t.Errorf("the %s carrier has no zero for a scalable vector of %s", carrier.carrier, element)
			}
		}
	}
	if got := strings.Count(baseline, "#define OAK_SCALABLE_ZERO_"); got != len(scalableCarrierTypedefs)*len(scalableElements) {
		t.Errorf("the baseline defines %d zeros, want one for each of %d element types on each of %d carriers", got, len(scalableElements), len(scalableCarrierTypedefs))
	}
	if strings.Count(scalableTypedefs, "oak_scalable_u32;\n") != len(scalableCarrierTypedefs) {
		t.Errorf("the baseline declares the scalable types on a number of carriers this test does not know: give the new carrier its zeros (scalableCarrierTypedefs, scalableCarrierZeros)")
	}
	if scalableTypedefSource(false) != scalableTypedefs {
		t.Errorf("a unit that declares no scalable vector without a value does not get the baseline's types as they were")
	}

	modes := map[string]bool{}
	for _, feature := range semir.CPUFeatures() {
		if feature.Mode == "" || modes[feature.Mode] {
			continue
		}
		modes[feature.Mode] = true
		t.Run(feature.Mode, func(t *testing.T) {
			carrier, known := scalableModeZeros[feature.Mode]
			if !known {
				t.Fatalf("the mode %s has no row: say which carrier its scalable vectors have (scalableModeZeros) and define their zeros beside its typedefs (dispatchModeTypedefs)", feature.Mode)
			}
			suffix := modeSuffix(feature.Mode)
			with := (&CodeGenerator{scalableZero: true}).dispatchModeTypedefs(feature.Mode)
			// Every typedef of the mode's types has the zeros beside it:
			// the feature's own once, the baseline's wherever the types
			// alias the baseline's.
			own := "oak_scalable_u32" + suffix + ";\n" + scalableZeroDefinitions(carrier, suffix)
			alias := "typedef oak_scalable_u32 oak_scalable_u32" + suffix + ";\n" + scalableZeroDefinitions("", suffix)
			typedefs := strings.Count(with, " oak_scalable_u32"+suffix+";\n")
			if strings.Count(with, own) != 1 {
				t.Errorf("the mode's own types do not have the zeros of the %s carrier beside them:\n%s", carrier, with)
			}
			if got := strings.Count(with, own) + strings.Count(with, alias); got != typedefs {
				t.Errorf("%d of the %d typedefs of the mode's types have their zeros beside them:\n%s", got, typedefs, with)
			}
			without := (&CodeGenerator{}).dispatchModeTypedefs(feature.Mode)
			if strings.Contains(without, "OAK_SCALABLE_ZERO") {
				t.Errorf("a unit that declares no scalable vector without a value defines a zero:\n%s", without)
			}
			if stripped := strings.ReplaceAll(strings.ReplaceAll(with, scalableZeroDefinitions(carrier, suffix), ""), scalableZeroDefinitions("", suffix), ""); stripped != without {
				t.Errorf("the zeros are not all that a unit which declares one adds to the mode's types:\n%s\n--- without\n%s", with, without)
			}
		})
	}
	for mode := range scalableModeZeros {
		if !modes[mode] {
			t.Errorf("the row of the mode %s names no mode of the catalog", mode)
		}
	}
}

// The emitted C compiles where the scalable vector is a sizeless one:
// under the dialect the drivers pass, for AArch64 with SVE and for RISC-V
// with the vector extension, and for the same targets without the
// extension, where a realization is compiled for it all the same. zig
// carries the compilers and the headers. Compiled to an object, not linked
// and not run: no test here runs on a processor with either extension.
func TestAScalableVectorWithoutAValueCompilesWhereItIsSizeless(t *testing.T) {
	zig, err := exec.LookPath("zig")
	if err != nil {
		t.Skip("zig is not on PATH: the emitted C is not given to a C compiler for a target whose scalable vectors are sizeless")
	}
	dir := t.TempDir()
	for name, source := range map[string]string{
		"baseline": scalableZeroBaseline,
		"sve":      scalableZeroRealization("sve"),
		"sve2":     scalableZeroRealization("sve2"),
		"rvv":      scalableZeroRealization("rvv"),
	} {
		file := filepath.Join(dir, name+".c")
		if err := os.WriteFile(file, []byte(generateSourceC(t, source)), 0o600); err != nil {
			t.Fatal(err)
		}
		for _, target := range []struct{ triple, cpu string }{
			{"aarch64-linux-gnu", "generic+sve"},
			{"aarch64-linux-gnu", "generic"},
			{"riscv64-linux-gnu", "generic_rv64+v"},
			{"riscv64-linux-gnu", "generic_rv64+m+a+f+d+c"},
		} {
			t.Run(name+" for "+target.triple+" "+target.cpu, func(t *testing.T) {
				object := filepath.Join(dir, name+"-"+target.triple+"-"+strings.ReplaceAll(target.cpu, "+", "-")+".o")
				out, err := exec.Command(zig, "cc", "--target="+target.triple, "-mcpu="+target.cpu, "-std=c99", "-ffp-contract=off", "-O1",
					"-Wno-parentheses-equality", "-c", file, "-o", object).CombinedOutput()
				if err != nil {
					t.Fatalf("zig cc --target=%s -mcpu=%s: %v\n%s", target.triple, target.cpu, err, out)
				}
			})
		}
	}
}
