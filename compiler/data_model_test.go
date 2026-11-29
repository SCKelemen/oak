package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// A compilation that names no target is one for the host
// (docs/spec/90-backend.md §2a), so it carries the host's data model: the
// widths `oak build` gives the machine-sized types. New defaulted them to 64
// bits, which no target has, and every command that omitted the target —
// oak prove, oak vet, oak doc, oak mod api, the REPL — checked `int` at a
// width the built program does not have.
func TestNewTakesTheHostDataModel(t *testing.T) {
	host := target.Host()
	intBits, ptrBits := host.DataModel()
	options := New().Options()
	if options.Target != host {
		t.Fatalf("New targets %s, want the host %s", options.Target, host)
	}
	if options.IntSize != intBits || options.PtrSize != ptrBits {
		t.Fatalf("New has int %d and ptr %d bits; the host target %s has %d and %d", options.IntSize, options.PtrSize, host, intBits, ptrBits)
	}
	if named := New().WithTarget(host).Options(); named.IntSize != options.IntSize || named.PtrSize != options.PtrSize {
		t.Fatalf("naming the host changed the data model: %d/%d against %d/%d", named.IntSize, named.PtrSize, options.IntSize, options.PtrSize)
	}
}

// WithTarget is the one place that assigns the data model, for every target
// of the supported set.
func TestWithTargetCarriesTheTargetDataModel(t *testing.T) {
	for _, tgt := range target.Supported() {
		intBits, ptrBits := tgt.DataModel()
		options := New().WithTarget(tgt).Options()
		if options.Target != tgt || options.IntSize != intBits || options.PtrSize != ptrBits {
			t.Errorf("%s: int %d, ptr %d bits for target %s; want %d and %d", tgt, options.IntSize, options.PtrSize, options.Target, intBits, ptrBits)
		}
	}
}

// The literal range of `int` is the same whether or not the compilation
// names the host: the first value past the type is rejected and the last
// value in it accepted, by both.
func TestCompilationWithoutATargetChecksIntAtTheHostWidth(t *testing.T) {
	host := target.Host()
	intBits, _ := host.DataModel()
	last := uint64(1)<<(intBits-1) - 1
	program := func(value uint64) string {
		return fmt.Sprintf("main: (): i32 = {\n  x: int = %d\n  0\n}\n", value)
	}
	for name, comp := range map[string]Compilation{"no target": New(), "the host": New().WithTarget(host)} {
		if _, err := comp.WithSource("fits.oak", program(last)).Check().Get(); err != nil {
			t.Errorf("%s: the largest %d-bit int was rejected: %v", name, intBits, err)
		}
		_, err := comp.WithSource("over.oak", program(last+1)).Check().Get()
		if err == nil || !strings.Contains(err.Error(), "OAK-T1501") || !strings.Contains(err.Error(), "does not fit in type int") {
			t.Errorf("%s: %d must not fit a %d-bit int, got %v", name, last+1, intBits, err)
		}
	}
}

// A constant the backend folds through the interpreter keeps the width its
// constructor gives it. `i64(-5000000000)` is checked once without a context
// and once against i64; the first check recorded the negation as an `int`
// one and the second left that record in place, so under the build's 32-bit
// `int` the fold of `next` read base as -705032704 and the program was built
// with the wrong constant.
func TestFoldedConstantKeepsItsConstructorWidth(t *testing.T) {
	const src = `base: i64 = i64(-5000000000)
next: i64 = base + 1
main: (): i32 = next == -4999999999 ? 42 | 1
`
	// Named as `oak build` names it, so the test holds the build's data model
	// whatever a compilation without a target defaults to.
	comp := New().WithSource("fold.oak", src).WithTarget(target.Host())
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(output, "static const i64 next = ((i64)(-4999999999));") {
		t.Fatalf("the folded constant is not -4999999999:\n%s", linesContaining(output, "static const i64"))
	}
	if _, code, abnormal := buildAndRunFrom(t, "fold", comp); abnormal || code != 42 {
		t.Fatalf("compiled result %d (abnormal %v), want 42", code, abnormal)
	}
	if result := interpretChecked(t, src); result != 42 {
		t.Fatalf("interpreted result %d, want 42", result)
	}
}
