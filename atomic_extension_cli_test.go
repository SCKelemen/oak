package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `oak build` for the default freestanding RISC-V processors refuses a
// program with an atomic cell itself, against the cell, naming the A
// extension and the flag that supplies it
// (docs/spec/69-riscv-memory-refinement.md §3). The C compiler is never
// run: the refusal needs no toolchain, and nothing is written.
func TestBuildRefusesAtomicsOnRISCVWithoutA(t *testing.T) {
	dir := t.TempDir()
	program := filepath.Join(dir, "cell.oak")
	source := "package main\n\nflag: Atomic[u32]\n\nmain: (): i32 {\n  atomic_store_release(flag, u32(1))\n  i32_bits_u32(atomic_load_acquire(flag) - u32(1))\n}\n"
	if err := os.WriteFile(program, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("OAK_CC", "")
	t.Setenv("OAK_CFLAGS", "")
	t.Setenv("OAKCPU", "")
	for _, c := range []struct {
		target, processor, fix string
	}{
		{"freestanding/riscv64", "generic_rv64+m (the default for freestanding/riscv64)", "--cpu generic_rv64+m+a"},
		{"freestanding/riscv32", "generic_rv32+m (the default for freestanding/riscv32)", "--cpu generic_rv32+m+a"},
	} {
		out := filepath.Join(dir, "cell.o")
		for _, extra := range [][]string{nil, {"--emit-c"}} {
			args := append([]string{"build", "--target", c.target}, extra...)
			args = append(args, "-o", out, program)
			code, log := oak(t, args...)
			if code == 0 {
				t.Fatalf("oak %s: built; want a refusal\n%s", strings.Join(args, " "), log)
			}
			for _, want := range []string{"OAK-R0402", "cell.oak:3:", "Atomic[u32]", "A extension", c.processor, c.fix} {
				if !strings.Contains(log, want) {
					t.Fatalf("oak %s: the refusal lacks %q:\n%s", strings.Join(args, " "), want, log)
				}
			}
			if strings.Contains(log, "oak_atomic_lock_free") || strings.Contains(log, "negative size") {
				t.Fatalf("oak %s: the C compiler's assertion reached the user:\n%s", strings.Join(args, " "), log)
			}
			if _, err := os.Stat(out); err == nil {
				t.Fatalf("oak %s: wrote %s despite the refusal", strings.Join(args, " "), out)
			}
		}
	}
}
