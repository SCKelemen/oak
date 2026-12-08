package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// The verified native profile (docs/spec/94-assembler.md §9, "The verified
// profile"): a program links under it only when every body the native
// backend lowered carries a proven verdict and none stayed with the C
// backend. The refusal is the burn-down list, grouped by reason.

const verifiedProfileProgram = `add3: (a: u32, b: u32, c: u32): u32 = a + b + c

clamp: (v: u32, hi: u32): u32 = v > hi ? hi | v

main: (): i32 {
  i32_bits_u32(clamp(add3(u32(1), u32(2), u32(3)), u32(4)) - u32(4))
}
`

// A body every path of which traps (a division by a zero local) is a
// trusted verdict on both lanes: there is no returning input to compare.
// (A loop with a `break` was the example until `break` became verifiable,
// docs/spec/94-assembler.md §9 "Loops that break".) The strict profile
// must reject the body, while an ordinary native build links. main reaches
// held (the profile holds the bodies main reaches) on a path it never
// takes, and `pub` keeps the leaf out of the source-level inliner, so held
// is its own body rather than an arm of main's.
const verifiedProfileHeldProgram = `pub held: (n: u32): u32 {
  zero: u32 = u32(0)
  n / zero
}

main: (): i32 {
  u32(6) == u32(6) ? i32_bits_u32(u32(6) - u32(6)) | i32_bits_u32(held(u32(1)))
}
`

func TestE2EVerifiedProfileLinksProvenBodies(t *testing.T) {
	for _, arch := range []string{target.ArchArm64, target.ArchRiscv64} {
		tgt := target.Target{OS: target.OSFreestanding, Arch: arch}
		image, err := New().WithSource("verified.oak", verifiedProfileProgram).WithTarget(tgt).WithVerifiedProfile().EmitExecutable().Get()
		if err != nil {
			t.Fatalf("%s: %v", tgt, err)
		}
		if len(image) == 0 {
			t.Fatalf("%s: empty image", tgt)
		}
	}
}

func TestE2EVerifiedProfileRefusesTrustedBodies(t *testing.T) {
	for _, arch := range []string{target.ArchArm64, target.ArchRiscv64} {
		tgt := target.Target{OS: target.OSFreestanding, Arch: arch}
		_, err := New().WithSource("verified.oak", verifiedProfileHeldProgram).WithTarget(tgt).WithVerifiedProfile().EmitExecutable().Get()
		if err == nil {
			t.Fatalf("%s: a trusted body linked under the verified profile", tgt)
		}
		for _, want := range []string{"verified profile: 1 bodies are not proven", "trusted: every path traps (1): held"} {
			if !strings.Contains(err.Error(), want) {
				t.Errorf("%s: refusal lacks %q:\n%s", tgt, want, err)
			}
		}
		// Without the profile the same program links: the body is trusted,
		// not refused.
		if _, err := New().WithSource("verified.oak", verifiedProfileHeldProgram).WithTarget(tgt).EmitExecutable().Get(); err != nil {
			t.Fatalf("%s: the plain native link refused a trusted body: %v", tgt, err)
		}
	}
}

// The profile is an output gate, not a property of the linking lane: the
// C emitter holds a build to the same refusal as the executable emitters,
// so `oak build --verified -o out.c` and `--emit-c` cannot bypass it.
func TestE2EVerifiedProfileRefusesCEmission(t *testing.T) {
	tgt := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	_, err := New().WithSource("verified.oak", verifiedProfileHeldProgram).WithTarget(tgt).WithVerifiedProfile().EmitC().Get()
	if err == nil {
		t.Fatal("C emission ignored the verified profile")
	}
	for _, want := range []string{"verified profile: 1 bodies are not proven", "trusted: every path traps (1): held"} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("refusal lacks %q:\n%s", want, err)
		}
	}
	code, err := New().WithSource("verified.oak", verifiedProfileProgram).WithTarget(tgt).WithVerifiedProfile().EmitC().Get()
	if err != nil {
		t.Fatalf("a proven program's C was refused: %v", err)
	}
	if code == "" {
		t.Fatal("a proven program emitted no C")
	}
}

// The verified profile and the Oak linker hold the bodies main reaches
// (Options.VerifiedProfile, Options.EntryReachable): a body no entry point
// reaches is not lowered, not in the image, and does not refuse the build,
// while the same body reached from main still does.
func TestE2EVerifiedProfileIgnoresUnreachableBodies(t *testing.T) {
	tgt := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}
	unreached := "scale: (x: f64) -> f64 = x * 2.0\n\nmain: (): i32 {\n  i32(7) - i32(7)\n}\n"
	comp := New().WithSource("verified.oak", unreached).WithTarget(tgt)
	image, err := comp.WithVerifiedProfile().EmitExecutable().Get()
	if err != nil {
		t.Fatalf("an unreached C body refused the verified profile: %v", err)
	}
	if _, err := comp.EmitExecutable().Get(); err != nil {
		t.Fatalf("an unreached C body refused the Oak linker: %v", err)
	}
	reached := "pub scale: (x: f64) -> f64 = x * 2.0\n\nmain: (): i32 {\n  scale(1.0) == 2.0 ? 0 | 1\n}\n"
	if _, err := New().WithSource("verified.oak", reached).WithTarget(tgt).WithVerifiedProfile().EmitExecutable().Get(); err == nil || !strings.Contains(err.Error(), "scale") {
		t.Fatalf("a reached C body must still refuse, naming it: %v", err)
	}
	// Last: runImage skips the test where no system emulator is installed.
	if code := runImage(t, tgt, image); code != 0 {
		t.Fatalf("the executable exited %d, want 0", code)
	}
}

// A body left to the C backend is refused with its reason.
func TestE2EVerifiedProfileRefusesCBodies(t *testing.T) {
	// pub keeps scale out of the source-level inliner: its own body, reached
	// from main, rather than an unreached copy of a helper main inlined.
	source := "pub scale: (x: f64) -> f64 = x * 2.0\n\nmain: (): i32 {\n  scale(1.0) == 2.0 ? 0 | 1\n}\n"
	_, err := New().WithSource("verified.oak", source).WithTarget(target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}).WithVerifiedProfile().EmitExecutable().Get()
	if err == nil || !strings.Contains(err.Error(), "left to the C backend: ") || !strings.Contains(err.Error(), "scale") {
		t.Fatalf("a C body linked under the verified profile, or the reason is missing: %v", err)
	}
}

// cli-dx 2 / optimizer F6 / native-arm64 F3: tampering with .verdict files in
// the user's proof cache (flipping `"kind":0` trusted to `"kind":1` proven)
// must never turn a refused --verified build into an admitted executable.
func TestE2EVerifiedProfileIgnoresTamperedVerdictCache(t *testing.T) {
	verdictCacheEnvironment(t)
	cacheRoot := t.TempDir()
	t.Setenv("OAKCACHE", cacheRoot)
	tgt := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}

	// First run a plain native build so the verdict cache is populated with
	// the `trusted` verdict for `held`.
	if _, err := New().WithSource("verified.oak", verifiedProfileHeldProgram).WithTarget(tgt).EmitExecutable().Get(); err != nil {
		t.Fatalf("plain native build failed: %v", err)
	}
	verdictDir := filepath.Join(cacheRoot, "proof", "verdict")
	entries, err := filepath.Glob(filepath.Join(verdictDir, "*.verdict"))
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) == 0 {
		t.Fatalf("expected plain native build to populate verdict cache in %s", verdictDir)
	}
	flipped := 0
	for _, path := range entries {
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if strings.Contains(string(raw), `"kind":0`) {
			mutated := strings.ReplaceAll(string(raw), `"kind":0`, `"kind":1`)
			if err := os.WriteFile(path, []byte(mutated), 0o600); err != nil {
				t.Fatal(err)
			}
			flipped++
		}
	}
	if flipped == 0 {
		t.Fatalf("expected at least one trusted (kind:0) verdict entry in %s", verdictDir)
	}

	// Now --verified must still refuse held, ignoring the tampered verdict file.
	if _, err := New().WithSource("verified.oak", verifiedProfileHeldProgram).WithTarget(tgt).WithVerifiedProfile().EmitExecutable().Get(); err == nil || !strings.Contains(err.Error(), "held") {
		t.Fatalf("verified profile must ignore tampered verdict cache files and refuse held, got: %v", err)
	}
}
