package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// A register constructor makes typed authority from an address the program
// vouches for: it is admitted only inside an unsafe block, and the block
// records the assumption (docs/spec/96-aarch64-mmio.md section 2). The
// review found one in safe code: the program wrote to an arbitrary address
// and the strict audit recorded nothing (effects-discipline-memory F8).

// The reviewer's program as it was written: the constructor stands in safe
// code, and that is the error, at the call, before any effect is judged.
func TestMmioConstructionOutsideUnsafeIsRejected(t *testing.T) {
	src := `poke: (addr: u64, value: u64): () forbids { Memory.Allocate, Os.Syscall, Memory.MMIOWrite } {
  reg := arm64.mmio_unsafe_rw_u64(addr)
  arm64.mmio_write_rw_u64(reg, value)
}
main: (): i32 {
  poke(u64(4096), u64(42))
  i32(0)
}
`
	_, err := New().WithSource("u01.oak", src).Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "typecheck" {
		t.Fatalf("want a rejection by the type checker, got %v", err)
	}
	if len(rejected.Diagnostics) != 1 {
		t.Fatalf("want one diagnostic, got %v", err)
	}
	d := rejected.Diagnostics[0]
	if d.Code != typechecker.CodeMmioConstructionPlacement {
		t.Errorf("code = %s, want %s", d.Code, typechecker.CodeMmioConstructionPlacement)
	}
	if want := "arm64.mmio_unsafe_rw_u64 makes a register from an address on trust and is admitted only inside an unsafe block"; !strings.Contains(d.Message, want) {
		t.Errorf("message lacks %q: %s", want, d.Message)
	}
	if line := d.Range.Start.Line + 1; line != 2 {
		t.Errorf("reported on line %d, want 2 (the constructor): %s", line, d.PlainText())
	}
}

// Inside an unsafe block each constructor records the assumption it makes
// as OAK-B0123. The strict profile rejects it, `admit OAK-B0123` accepts it
// and leaves it recorded, and admitting another assumption does not.
func TestMmioConstructionRecordsItsAssumption(t *testing.T) {
	const program = `package main

poke: (addr: u64, value: u64): () {
  unsafe {
    reg := arm64.mmio_unsafe_rw_u64(addr)
    arm64.mmio_write_rw_u64(reg, value)
    arm64.mmio_write_rw_u64(reg, value)
  }
}

peek: (addr: u64): u32 {
  value: u32 = 0
  unsafe {
    value = arm64.mmio_read_ro_u32(arm64.mmio_unsafe_ro_u32(addr))
  }
  value
}

main: (): i32 {
  poke(u64(4096), u64(42))
  i32_bits_u32(peek(u64(8192)))
}
`
	model, err := New().WithSource("registers.oak", program).SemanticModel().Get()
	if err != nil {
		t.Fatalf("the default profile records the assumptions and accepts the program: %v", err)
	}
	type recorded struct {
		line  int
		title string
	}
	var got []recorded
	for _, d := range model.Diagnostics {
		if d.Code != "OAK-B0123" {
			continue
		}
		if d.Severity != diagnostic.SeverityWarning {
			t.Errorf("an assumption is a warning, got %v: %s", d.Severity, d.PlainText())
		}
		got = append(got, recorded{d.Range.Start.Line + 1, d.Message})
	}
	want := []recorded{
		{5, "machine register contract assumed by arm64.mmio_unsafe_rw_u64: the address is a read-write u64 device register that the caller may access"},
		{14, "machine register contract assumed by arm64.mmio_unsafe_ro_u32: the address is a read-only u32 device register that the caller may access"},
	}
	if len(got) != len(want) {
		t.Fatalf("want one assumption for each constructor, got %v", got)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Errorf("assumption %d = %+v, want %+v", i, got[i], want[i])
		}
	}

	if _, err := New().WithSource("registers.oak", program).WithProfile("strict").Check().Get(); err == nil || !strings.Contains(err.Error(), "OAK-B0123") {
		t.Fatalf("the strict profile must reject the recorded assumption, got %v", err)
	}

	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/board\noak 0.1.0\nprofile strict\nadmit OAK-B0123\n",
		"main.oak": program,
	})
	var seen []*diagnostic.Diagnostic
	comp := New().WithPackageDir(root).WithDiagnosticSink(func(d *diagnostic.Diagnostic) { seen = append(seen, d) })
	if _, err := comp.Check().Get(); err != nil {
		t.Fatalf("admit OAK-B0123 must let the strict module make its registers: %v", err)
	}
	admitted := 0
	for _, d := range seen {
		if d.Code == "OAK-B0123" && d.Severity == diagnostic.SeverityWarning && strings.Contains(d.PlainText(), "admitted by oak.mod (`admit OAK-B0123`)") {
			admitted++
		}
	}
	if admitted != 2 {
		t.Fatalf("both assumptions stay recorded and are marked admitted, got %d of %v", admitted, seen)
	}

	root = writeModule(t, map[string]string{
		"oak.mod":  "module example.com/board\noak 0.1.0\nprofile strict\nadmit OAK-B0110\n",
		"main.oak": program,
	})
	if _, err := New().WithPackageDir(root).Check().Get(); err == nil || !strings.Contains(err.Error(), "OAK-B0123") {
		t.Fatalf("admit OAK-B0110 must not admit OAK-B0123, got %v", err)
	}
}
