package compiler

import (
	"fmt"
	"strings"
	"testing"
)

const armLocalGuardSource = returnPositionPrelude + `
choose: (b: Bool, first: Bool, second: Bool): i32 {
  data := [2]i32{1,6}
  row := Pair {
    left: b ? {
      v := data[:]
      x := mark(v[0])
      first ? { defer _ = mark(7); return mark(x+1) }
      second ? { return mark(x+2) }
      mark(x+3)
    } | mark(5),
    right: b ? {
      v := data[:]
      x := mark(v[1])
      first ? { return mark(x+1) }
      mark(x+2)
    } | mark(9)
  }
  row.left + row.right
}`

func TestReturnGuardLocalLifetimeAndEffects(t *testing.T) {
	var main strings.Builder
	main.WriteString("\nmain: (): i32 {\n")
	for mask := 0; mask < 8; mask++ {
		selected, first, second := mask&1 != 0, mask&2 != 0, mask&4 != 0
		value, trace := 14, 59
		switch {
		case selected && first:
			value, trace = 2, 127
		case selected && second:
			value, trace = 3, 13
		case selected:
			value, trace = 12, 1468
		}
		fmt.Fprintf(&main, "trace=0\nassert(choose(%t,%t,%t)==%d && trace==%d)\n", selected, first, second, value, trace)
	}
	main.WriteString("42\n}")
	source := armLocalGuardSource + main.String()
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "guard_locals", source); got != 42 {
		t.Fatalf("C returned %d", got)
	}
}

// The parameter changes during initialization. A guard read before the
// source initializer would choose the old branch instead.
func TestReturnGuardLocalMutableDiscriminator(t *testing.T) {
	const source = returnPositionPrelude + `
choose: (b: Bool, c: Bool): i32 {
  row:=Pair {left: b ? {
    x := true ? {c=true; mark(1)} | i32(0)
    c ? { return mark(x+1) }
    i32(3)
  } | mark(4), right: i32(5)}
  row.left+row.right
}
main: (): i32 {
  assert(choose(true,false)==2 && trace==12)
  trace=0
  assert(choose(false,false)==9 && trace==4)
  42
}`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "mutable_guard", source); got != 42 {
		t.Fatalf("C returned %d", got)
	}
}

func TestReturnGuardLocalBorrowOrigin(t *testing.T) {
	const source = `Pair: type = struct { left: i32, right: i32 }
choose: (src: []u8, b: Bool, c: Bool): []u8 {
  row:=Pair {left: b ? {
    backing := [2]u8{1,2}
    v := view(&backing)
    c ? { return v }
    i32(v[0])
  } | 4, right: 0}
  src
}`
	checkReturnedMatch(t, source, true)
	checkReturnedMatch(t, strings.Replace(source, "return v", "return src", 1), false)
}
