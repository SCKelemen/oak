package compiler

import (
	"errors"
	"strings"
	"testing"
)

// The spellings the return lowering gives its temporaries contain `__`, and
// no source may write them (docs/spec/83-modules.md section 7): a file that
// compiles alone and binds them is refused at each, by the spelling it
// wrote, as a package is. The same program under names of its own runs in
// both lanes, so what the lowering does with a return among the operands
// of a literal and with one in a loop is still held.
func TestGeneratedReturnNamesAreReservedInSource(t *testing.T) {
	const program = `
OPERAND: i32 = 39
keep: (b: Bool): i32 {
  values := [2]i32{i32(3), b ? { return 11 } | OPERAND}
  values[0] + values[1]
}
loop: (VALUE: i32, DONE: Bool): i32 {
  while DONE { return VALUE }
  9
}
main: (): i32 {
  assert(keep(false) == 42)
  assert(keep(true) == 11)
  assert(loop(42, true) == 42)
  assert(loop(7, false) == 9)
  42
}`
	reserved := []string{"return__operand_1", "return__value", "return__done"}
	source := strings.NewReplacer("OPERAND", reserved[0], "VALUE", reserved[1], "DONE", reserved[2]).Replace(program)
	_, err := New().WithSource("return_names.oak", source).Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "modules" {
		t.Fatalf("a file that binds the lowering's spellings: %v, want the modules phase to refuse it", err)
	}
	for _, name := range reserved {
		found := false
		for _, d := range rejected.Diagnostics {
			if d.Code != CodeReservedIdentifier || d.File != "return_names.oak" {
				t.Fatalf("diagnostic %s in %q: %s", d.Code, d.File, d.Message)
			}
			found = found || strings.Contains(d.Message, `"`+name+`"`)
		}
		if !found {
			t.Errorf("no %s names %s as the source wrote it: %v", CodeReservedIdentifier, name, err)
		}
	}

	source = strings.NewReplacer("OPERAND", "return_operand_1", "VALUE", "return_value", "DONE", "return_done").Replace(program)
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "return_names", source); got != 42 {
		t.Fatalf("compiled program returned %d", got)
	}
}
