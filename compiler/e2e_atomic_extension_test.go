package compiler

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// Atomics on a RISC-V processor without the A extension
// (docs/spec/69-riscv-memory-refinement.md §3): the freestanding RISC-V
// defaults are RV64IM and RV32IM, which have no LR/SC and no AMO. A program
// that declares an atomic cell is refused for them by Oak, against the
// cell, naming the extension and the flag — not by the C compiler's
// negative-array-size assertion, and never by a libatomic call.
const atomicExtensionProgram = `package main

Counter: type = struct { hits: Atomic[u32], total: Atomic[u64] }

flag: Atomic[u32]

pub bump: (c: [*]Counter): u32 { atomic_fetch_add_relaxed(c[0].hits, u32(1)) }

main: (): i32 {
  atomic_store_release(flag, u32(1))
  i32_bits_u32(atomic_load_acquire(flag) - u32(1))
}
`

const atomicFreeProgram = `package main

main: (): i32 {
  i32(0)
}
`

func TestE2EAtomicExtensionRefusedOnRISCVWithoutA(t *testing.T) {
	rv64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}
	rv32 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv32}
	hosted := target.Target{OS: target.OSLinux, Arch: target.ArchRiscv64}
	emits := map[string]func(Compilation) error{
		"EmitC": func(c Compilation) error { _, err := c.EmitC().Get(); return err },
		"EmitNative": func(c Compilation) error {
			_, err := c.EmitNative(ObjectFormat(c.Options().Target)).Get()
			return err
		},
	}
	refused := []struct {
		name      string
		tgt       target.Target
		cpu       string
		processor string
		fix       string
	}{
		{"freestanding/riscv64 default", rv64, "", "generic_rv64+m (the default for freestanding/riscv64)", "--cpu generic_rv64+m+a"},
		{"freestanding/riscv32 default", rv32, "", "generic_rv32+m (the default for freestanding/riscv32)", "--cpu generic_rv32+m+a"},
		{"freestanding/riscv64 rv64imc", rv64, "rv64imc", "processor rv64imc ", "--cpu generic_rv64+m+a"},
		{"linux/riscv64 generic_rv64+m", hosted, "generic_rv64+m", "processor generic_rv64+m ", "--cpu generic_rv64+m+a"},
	}
	admitted := []struct {
		name string
		tgt  target.Target
		cpu  string
	}{
		{"linux/riscv64 default (rv64gc)", hosted, ""},
		{"freestanding/riscv64 generic_rv64+m+a", rv64, "generic_rv64+m+a"},
		{"freestanding/riscv64 rv64gc", rv64, "rv64gc"},
		{"freestanding/riscv64 rv64imac", rv64, "rv64imac"},
		{"freestanding/riscv32 generic_rv32+m+a", rv32, "generic_rv32+m+a"},
		// A named processor does not spell its extensions: Oak does not
		// decide it, and the C build's lock-free assertion does.
		{"freestanding/riscv64 sifive_u74", rv64, "sifive_u74"},
		{"freestanding/arm64", target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}, ""},
	}
	for name, emit := range emits {
		t.Run(name, func(t *testing.T) {
			for _, c := range refused {
				err := emit(New().WithSource("atomics.oak", atomicExtensionProgram).WithTarget(c.tgt).WithCPU(c.cpu))
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) || len(rejected.Diagnostics) != 3 {
					t.Fatalf("%s: want three diagnostics (one per cell), got %v", c.name, err)
				}
				lines := map[int]bool{}
				for _, d := range rejected.Diagnostics {
					if d.Code != CodeAtomicExtension {
						t.Fatalf("%s: code %s, want %s", c.name, d.Code, CodeAtomicExtension)
					}
					for _, want := range []string{"A extension", c.processor, c.fix, c.tgt.String()} {
						if !strings.Contains(d.Message, want) {
							t.Fatalf("%s: message lacks %q: %s", c.name, want, d.Message)
						}
					}
					lines[d.Range.Start.Line+1] = true
				}
				// The record's two fields (line 3) and the named cell (line 5).
				if !lines[3] || !lines[5] {
					t.Fatalf("%s: diagnostics at lines %v, want the cells' lines 3 and 5", c.name, lines)
				}
				// A program with no cell builds for the same processor.
				if err := emit(New().WithSource("plain.oak", atomicFreeProgram).WithTarget(c.tgt).WithCPU(c.cpu)); err != nil {
					t.Fatalf("%s: a program without atomics must build: %v", c.name, err)
				}
				// The default profile's audited opt-out lifts the refusal;
				// the strict profile has none.
				if err := emit(New().WithSource("atomics.oak", atomicExtensionProgram).WithTarget(c.tgt).WithCPU(c.cpu).WithLockedAtomicsAccepted(true)); err != nil {
					t.Fatalf("%s: OAK_ATOMIC_ACCEPT_LOCKED must lift the refusal: %v", c.name, err)
				}
				err = emit(New().WithSource("atomics.oak", atomicExtensionProgram).WithTarget(c.tgt).WithCPU(c.cpu).WithProfile("strict").WithLockedAtomicsAccepted(true))
				if !errors.As(err, &rejected) {
					t.Fatalf("%s: the strict profile has no opt-out, got %v", c.name, err)
				}
			}
			for _, c := range admitted {
				if err := emit(New().WithSource("atomics.oak", atomicExtensionProgram).WithTarget(c.tgt).WithCPU(c.cpu)); err != nil {
					t.Fatalf("%s: must not be refused by Oak: %v", c.name, err)
				}
			}
		})
	}
}

// The refusal and the C compiler agree: for the processors Oak refuses, the
// same C (emitted for a processor with A) fails the C compiler's lock-free
// assertion when compiled without A, and with A it compiles to LR/SC and
// AMO instructions with no reference to libatomic.
func TestE2EAtomicExtensionAgreesWithTheCCompiler(t *testing.T) {
	rv64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}
	code, err := New().WithSource("atomics.oak", atomicExtensionProgram).WithTarget(rv64).WithCPU("generic_rv64+m+a").EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, "atomics.c")
	if err := os.WriteFile(cPath, []byte(code), 0o644); err != nil {
		t.Fatal(err)
	}
	compile := func(cpu string) (string, string, bool) {
		drv, err := toolchain.Resolve(rv64, toolchain.Options{CPU: cpu}, nil, func(string) string { return "" })
		if err != nil || (drv.Kind != "zig" && drv.Kind != "clang") {
			t.Skipf("no zig or clang for %s (%v)", rv64, err)
		}
		sPath := filepath.Join(dir, strings.NewReplacer("+", "_").Replace(cpu)+".s")
		args := append(append([]string{}, drv.Args...), toolchain.SemanticFlags()...)
		args = append(args, "-Wno-parentheses-equality", "-O1", keepPrivateSymbols, "-S", cPath, "-o", sPath)
		out, err := exec.Command(drv.Path, args...).CombinedOutput()
		assembly, _ := os.ReadFile(sPath)
		return string(out), string(assembly), err == nil
	}
	out, _, ok := compile("generic_rv64+m")
	if ok || !strings.Contains(out, "oak_atomic_lock_free_u32") {
		t.Fatalf("without A the C compiler must fail the lock-free assertion (ok=%v):\n%s", ok, out)
	}
	out, assembly, ok := compile("generic_rv64+m+a")
	if !ok {
		t.Fatalf("with A the C must compile:\n%s", out)
	}
	if strings.Contains(assembly, "__atomic_") {
		t.Fatalf("with A no atomic may call libatomic:\n%s", assembly)
	}
	if !strings.Contains(assembly, "amoadd.w") {
		t.Fatalf("with A the fetch-add is an AMO:\n%s", assembly)
	}
}
