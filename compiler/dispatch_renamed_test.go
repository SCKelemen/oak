package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
)

// A dispatch slot names its realization as a string
// (docs/spec/93-simd.md section 6). A function of the root declared under
// the name of a builtin, or with a body under the name of a layout query,
// is compiled under an internal name (compiler/builtin_shadow.go), and the
// slot that names it follows the function. The walk that renames the
// declaration and its uses read identifiers only, so the checker looked
// the slot's spelling up and found nothing: "dispatch: len is not a
// top-level function of this package". Under a builtin's name that was so
// in a single file, and in a package the elaborator renamed the slot. A
// function under a layout query's name has the internal name since it has
// one at all, and without the slot a program the compiler built was
// refused.
func TestDispatchSlotFollowsARenamedRealization(t *testing.T) {
	const program = `double: (x: u32): u32 dispatch { crc: NAME } {
  x + x
}
`
	const realization = `NAME: (x: u32): u32 {
  x + x
}
`
	const entry = `main: (): i32 {
  i32_bits_u32(double(u32(21)))
}
`
	previous := evaluator.Features
	defer func() { evaluator.Features = previous }()
	for _, name := range []string{"size_of", "align_of", "offset_of", "len"} {
		t.Run(name, func(t *testing.T) {
			named := func(text string) string { return strings.ReplaceAll(text, "NAME", name) }
			source := named(program + "\n" + realization + "\n" + entry)
			for _, lane := range nativeLanes {
				emitted, err := New().WithSource("slot.oak", source).WithTarget(lane).EmitC().Get()
				if err != nil {
					t.Fatalf("%s: %v", lane.Arch, err)
				}
				if internalName(emitted) {
					t.Errorf("%s: the emitted C shows an internal name", lane.Arch)
				}
			}
			// The body, and the realization the slot selects.
			for _, features := range []map[string]bool{{}, {"crc": true}} {
				evaluator.Features = features
				if got := interpretChecked(t, source); got != 42 {
					t.Errorf("interpreted with the features %v: %d, want 42", features, got)
				}
			}
			evaluator.Features = previous
			if code, abnormal := buildAndRun(t, "slot_"+name, source); abnormal || code != 42 {
				t.Errorf("built: exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
			// The same in a package of two files, the realization in the
			// other one.
			module := writeModule(t, map[string]string{
				"oak.mod":   "module example.com/slot\noak 0.1.0\n",
				"main.oak":  "package main\n\n" + named(program+"\n"+entry),
				"other.oak": "package main\n\n" + named(realization),
			})
			if got := interpretModule(t, module); got != 42 {
				t.Errorf("the package, interpreted: %d, want 42", got)
			}
			if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(module)); abnormal || code != 42 {
				t.Errorf("the package, built: exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
		})
	}
}
