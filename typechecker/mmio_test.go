package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/semir"
)

func checkMmioSource(t *testing.T, source string) []string {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parser errors: %v", errs)
	}
	tc := New(object.NewEnvironment())
	tc.CheckProgram(program)
	return tc.Errors()
}

func requireMmioError(t *testing.T, errs []string, fragment string) {
	t.Helper()
	for _, err := range errs {
		if strings.Contains(err, fragment) {
			return
		}
	}
	t.Fatalf("errors %v do not contain %q", errs, fragment)
}

func TestMmioTypedReadWriteSurface(t *testing.T) {
	errs := checkMmioSource(t, `
package main
fn load(addr: u64) -> u32 {
  value: u32 = 0
  unsafe { value = arm64.mmio_read_rw_u32(arm64.mmio_unsafe_rw_u32(addr)) }
  value
}
fn store(addr: u64, value: u32) -> () {
  unsafe { arm64.mmio_write_rw_u32(arm64.mmio_unsafe_rw_u32(addr), value) }
}
`)
	if len(errs) != 0 {
		t.Fatalf("valid typed MMIO rejected: %v", errs)
	}
}

func TestMmioRejectsWrongAuthority(t *testing.T) {
	errs := checkMmioSource(t, `
package main
fn bad_read(addr: u64) -> u32 {
  value: u32 = 0
  unsafe { value = arm64.mmio_read_rw_u32(arm64.mmio_unsafe_wo_u32(addr)) }
  value
}
fn bad_write(addr: u64, value: u32) -> () {
  unsafe { arm64.mmio_write_rw_u32(arm64.mmio_unsafe_ro_u32(addr), value) }
}
`)
	requireMmioError(t, errs, "expects arm64.MMIO[u32,read-write]")
}

func TestMmioRejectsWrongWidth(t *testing.T) {
	errs := checkMmioSource(t, `
package main
fn bad(addr: u64) -> u32 {
  value: u32 = 0
  unsafe { value = arm64.mmio_read_rw_u32(arm64.mmio_unsafe_rw_u64(addr)) }
  value
}
`)
	requireMmioError(t, errs, "expects arm64.MMIO[u32,read-write]")
}

func TestMmioWriteValueMustMatchWidth(t *testing.T) {
	errs := checkMmioSource(t, `
package main
fn bad(addr: u64, value: u64) -> () {
  unsafe { arm64.mmio_write_rw_u32(arm64.mmio_unsafe_rw_u32(addr), value) }
}
`)
	requireMmioError(t, errs, "expects u32")
}

// A register constructor makes typed authority from an address the program
// vouches for, so each of the twelve is admitted only inside an unsafe
// block (docs/spec/96-aarch64-mmio.md section 2). The review found one in
// safe code writing to an arbitrary address with nothing recorded
// (effects-discipline-memory F8).
func TestMmioConstructionNeedsUnsafe(t *testing.T) {
	constructors := 0
	for _, spec := range semir.Arm64MmioMembers() {
		if spec.Operation != semir.MmioConstruct {
			continue
		}
		constructors++
		call := "arm64." + spec.Member + "(addr)"
		safe := "package main\nfn make(addr: u64) -> () {\n  _ = " + call + "\n}\n"
		outside := checkMmioSource(t, safe)
		requireMmioError(t, outside, "arm64."+spec.Member+" makes a register from an address on trust and is admitted only inside an unsafe block")
		if len(outside) != 1 {
			t.Errorf("%s outside unsafe: want one error, got %v", spec.Member, outside)
		}
		// The refusal has a code of its own, OAK-B0124, beside OAK-B0123
		// for the assumption recorded inside a block. It is not the
		// placement rule of the c forms (OAK-F0107), which also requires
		// a named binding.
		tc := setupTypeChecker(safe)
		tc.CheckProgram(parseProgram(safe))
		if findDiagnosticByCode(tc, CodeMmioConstructionPlacement) == nil || findDiagnosticByCode(tc, CodeForeignBorrowPlacement) != nil {
			t.Errorf("%s outside unsafe: want %s alone, got %v", spec.Member, CodeMmioConstructionPlacement, tc.Diagnostics())
		}
		if inside := checkMmioSource(t, "package main\nfn make(addr: u64) -> () {\n  unsafe { _ = "+call+" }\n}\n"); len(inside) != 0 {
			t.Errorf("%s inside unsafe is rejected: %v", spec.Member, inside)
		}
	}
	if constructors != 12 {
		t.Fatalf("the catalog has %d register constructors, want one for each of three authorities and four widths", constructors)
	}
}

// The block is lexical. A constructor after the block, in a binding beside
// it, or in a function the block calls is outside it, and a nested block
// is inside. Reads and writes through a register need no block of their
// own: the handle cannot leave the one it was made in.
func TestMmioConstructionIsLexicallyInsideUnsafe(t *testing.T) {
	const message = "is admitted only inside an unsafe block"
	for name, source := range map[string]string{
		"after the block": `
package main
fn store(addr: u64, value: u32) -> () {
  unsafe { arm64.mmio_write_rw_u32(arm64.mmio_unsafe_rw_u32(addr), value) }
  arm64.mmio_write_rw_u32(arm64.mmio_unsafe_rw_u32(addr), value)
}
`,
		"a binding": `
package main
fn store(addr: u64, value: u32) -> () {
  reg := arm64.mmio_unsafe_rw_u32(addr)
  unsafe { arm64.mmio_write_rw_u32(reg, value) }
}
`,
		"a function the block calls": `
package main
fn store(addr: u64, value: u32) -> ()
  arm64.mmio_write_rw_u32(arm64.mmio_unsafe_rw_u32(addr), value)
fn caller(addr: u64) -> () {
  unsafe { store(addr, u32(1)) }
}
`,
	} {
		errs := checkMmioSource(t, source)
		if len(errs) != 1 || !strings.Contains(errs[0], message) {
			t.Errorf("%s: want one error that the constructor needs an unsafe block, got %v", name, errs)
		}
	}
	for name, source := range map[string]string{
		"a nested block": `
package main
fn store(addr: u64, value: u32) -> () {
  unsafe { unsafe { arm64.mmio_write_rw_u32(arm64.mmio_unsafe_rw_u32(addr), value) } }
}
`,
		"a register bound and used in the block": `
package main
fn store(addr: u64, value: u32) -> () {
  unsafe {
    reg := arm64.mmio_unsafe_rw_u32(addr)
    arm64.mmio_write_rw_u32(reg, value)
    arm64.mmio_write_rw_u32(reg, value)
  }
}
`,
		"a loop inside the block": `
package main
fn store(addr: u64, value: u32) -> () {
  unsafe {
    i: u32 = 0
    while i < value {
      arm64.mmio_write_rw_u32(arm64.mmio_unsafe_rw_u32(addr), i)
      i = i + 1
    }
  }
}
`,
	} {
		if errs := checkMmioSource(t, source); len(errs) != 0 {
			t.Errorf("%s is rejected: %v", name, errs)
		}
	}
}

// A register has no type that source can write (section 1 of the chapter),
// so it cannot be passed to a function, generic or not, or stored in a
// record: it stays in the block that made it. That is why a read or a
// write needs no block of its own. If a register ever can leave its block,
// these programs are accepted and the rule has to be looked at again.
func TestMmioRegisterCannotLeaveItsBlock(t *testing.T) {
	for name, source := range map[string]string{
		"an argument of a generic function": `
package main
use[T]: (reg: T, value: u32): () {
  arm64.mmio_write_rw_u32(reg, value)
}
store: (addr: u64): () {
  unsafe { use(arm64.mmio_unsafe_rw_u32(addr), u32(1)) }
}
`,
		"the result of a generic function": `
package main
same[T]: (x: T): T = x
store: (addr: u64): () {
  unsafe {
    reg := same(arm64.mmio_unsafe_rw_u32(addr))
    arm64.mmio_write_rw_u32(reg, u32(1))
  }
}
`,
		"a parameter of a function literal": `
package main
store: (addr: u64): () {
  unsafe {
    (fn(reg, value) { arm64.mmio_write_rw_u32(reg, value) })(arm64.mmio_unsafe_rw_u32(addr), u32(1))
  }
}
`,
	} {
		if errs := checkMmioSource(t, source); len(errs) == 0 {
			t.Errorf("%s: a register left the block that made it", name)
		}
	}
}
