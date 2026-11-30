package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// A register constructor is an assumption an unsafe block makes
// (docs/spec/96-aarch64-mmio.md section 2), and `oak vet` lists it. The
// review found `oak vet --profile strict` printing "no recorded
// assumptions", status 0, for a program that makes a register from an
// arbitrary address in safe code and writes through it
// (docs/notes/v1-review-2026-11/effects-discipline-memory.md, F8).
func TestVetListsTheAssumptionOfARegisterConstructor(t *testing.T) {
	dir := writeTree(t, map[string]string{
		// The reviewer's program without its forbids clause.
		"safe.oak": `poke: (addr: u64, value: u64): () {
  reg := arm64.mmio_unsafe_rw_u64(addr)
  arm64.mmio_write_rw_u64(reg, value)
}
main: (): i32 {
  poke(u64(4096), u64(42))
  i32(0)
}
`,
		"unsafe.oak": `poke: (addr: u64, value: u64): () {
  unsafe {
    reg := arm64.mmio_unsafe_rw_u64(addr)
    arm64.mmio_write_rw_u64(reg, value)
  }
}
main: (): i32 {
  poke(u64(4096), u64(42))
  i32(0)
}
`,
	})
	safe, inBlock := filepath.Join(dir, "safe.oak"), filepath.Join(dir, "unsafe.oak")
	const clean = "no recorded assumptions"

	// In safe code the constructor is an error under either profile.
	for _, arguments := range [][]string{{"vet", safe}, {"vet", "--profile", "strict", safe}} {
		code, out := oak(t, arguments...)
		if code != 1 || !strings.Contains(out, "error[OAK-F0107]") || !strings.Contains(out, "arm64.mmio_unsafe_rw_u64 makes a register from an address on trust and is admitted only inside an unsafe block") || strings.Contains(out, clean) {
			t.Fatalf("%v: %d\n%s", arguments, code, out)
		}
	}

	// In an unsafe block it is one recorded assumption, which the default
	// profile lists and the strict profile rejects.
	code, out := oak(t, "vet", inBlock)
	if code != 0 || !strings.Contains(out, "warning[OAK-B0123]") || !strings.Contains(out, "machine register contract assumed by arm64.mmio_unsafe_rw_u64") || !strings.Contains(out, "1 recorded assumption(s)") || strings.Contains(out, clean) {
		t.Fatalf("vet: %d\n%s", code, out)
	}
	code, out = oak(t, "vet", "--profile", "strict", inBlock)
	if code != 1 || !strings.Contains(out, "OAK-B0123") || strings.Contains(out, clean) {
		t.Fatalf("vet --profile strict: %d\n%s", code, out)
	}
}
