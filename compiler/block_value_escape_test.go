package compiler

import (
	"strings"
	"testing"
)

// The value of a block may not borrow what the block declares
// (docs/spec/50-borrowing.md section 5). Finding F11 of
// docs/notes/v1-review-2026-11/borrowing-ownership.md: a conditional whose
// arms are blocks, each yielding a view of an array it declares, was
// accepted when its value was read where it stood, and the program read the
// array after its block had ended. The review rated it by the C backend,
// which could not compile the form then. It can now: the second program
// below returned 1 at --opt 0 and 0 at --opt 2.

const blockValueProbeIndex = `main: (): i32 {
  flag: Bool = true
  x: u8 = (flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
    view(&a)
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    view(&b)
  })[0]
  i32(x)
}
`

const blockValueFill = `SEVEN: u32 = 7
fill: (s: [*]u8, v: u8): () {
  i: u32 = 0
  while i < len(s) {
    s[i] = v
    i = i + u32(1)
  }
}
`

// The index is a second conditional whose arm reuses the stack the first
// arm's array stood on.
const blockValueProbeReuse = blockValueFill + `main: (): i32 {
  flag: Bool = SEVEN == u32(7)
  x: u8 = (flag ? {
    a: [256]u8
    fill(span(&a), u8(1))
    view(&a)
  } | {
    b: [256]u8
    fill(span(&b), u8(5))
    view(&b)
  })[flag ? {
    c: [256]u8
    fill(span(&c), u8(9))
    u32(c[SEVEN]) - u32(9) + SEVEN
  } | {
    u32(0)
  }]
  i32(x)
}
`

const blockValueCursor = `Cursor[R]: type = struct { data: View[u8, R], pos: u32 }
open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: 0 }
`

func TestBlockValueEscapeIsRefused(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		locals       []string
	}{
		{"review probe p31: indexed", blockValueProbeIndex, []string{`"a"`, `"b"`}},
		{"indexed past a reused frame", blockValueProbeReuse, []string{`"a"`, `"b"`}},
		{"review probe p34: a field of a record", blockValueCursor + `main: (): i32 {
  flag: Bool = true
  x: u8 = (flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
    open(view(&a))
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    open(view(&b))
  }).data[0]
  i32(x)
}
`, []string{`"a"`, `"b"`}},
		{"review probe p32: stored through", `main: (): i32 {
  flag: Bool = true
  (flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
    span(&a)
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    span(&b)
  })[0] = u8(9)
  1
}
`, []string{`"a"`, `"b"`}},
		{"arms of a match", `Opt: type = Some: u32 | None
main: (): i32 {
  sel: Opt = .Some(u32(1))
  x: u8 = (sel ? | .Some(k) => {
    a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
    view(&a)
  } | .None => {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    view(&b)
  })[0]
  i32(x)
}
`, []string{`"a"`, `"b"`}},
		{"one arm only", `main: (): i32 {
  flag: Bool = true
  keep: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  x: u8 = (flag ? { view(&keep) } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    view(&b)
  })[0]
  i32(x)
}
`, []string{`"b"`}},
		{"a string of the block's bytes", `main: (): i32 {
  flag: Bool = true
  n: u32 = len(flag ? {
    a: [2]u8 = [2]u8{ 104, 105 }
    va: []u8 = view(&a)
    sa: string = str_from_utf8(va)
    sa
  } | {
    "no"
  })
  i32_bits_u32(n)
}
`, []string{`"a"`}},
		{"the initializer of a global", `FLAG: Bool = true
X: u8 = (FLAG ? {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  view(&a)
} | {
  b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  view(&b)
})[0]
main: (): i32 {
  i32(X)
}
`, []string{`"a"`, `"b"`}},
		// The arm is not a block: what its binder holds is what the match
		// inspects, a view of the enclosing block's array. This one exited 2
		// at --opt 0 and 0 at --opt 2.
		{"the payload a match arm binds", `Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
FrameError: type = | Short | Bad
Res[T, E]: type = Good: T | Fail: E
parse[R]: (src: View[u8, R]): Res[Frame[R], FrameError] = len(src) < u32(2) ? { .Fail(.Short) } | { .Good(Frame { kind: u32(src[0]), payload: subslice(src, u32(1), len(src) - u32(1)) }) }
main: (): i32 {
  flag: Bool = true
  keep: [4]u8 = [4]u8{ 9, 9, 9, 9 }
  x: u8 = (flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
    parse(view(&a)) ? | .Good(f) => f.payload | .Fail(e) => view(&keep)
  } | {
    view(&keep)
  })[0]
  i32(x)
}
`, []string{`"a"`}},
		{"an array literal passed to a region-indexed call", `frame[R]: (buf: View[u8, R], at: u32): View[u8, R] = subslice(buf, at, len(buf) - at)
main: (): i32 {
  flag: Bool = true
  x: u8 = (flag ? {
    n: u32 = u32(1)
    frame([1, 2, 3, 4], n)
  } | {
    m: u32 = u32(2)
    frame([5, 6, 7, 8], m)
  })[0]
  i32(x)
}
`, []string{"an array literal"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("block_value.oak", tc.source).Check().Get()
			if err == nil || !strings.Contains(err.Error(), "OAK-B0109") {
				t.Fatalf("expected OAK-B0109, got %v", err)
			}
			for _, local := range tc.locals {
				if !strings.Contains(err.Error(), "the value of this block borrows "+local) {
					t.Errorf("no diagnostic names %s: %v", local, err)
				}
			}
		})
	}
}

// The sound twins: what the value borrows is declared before the
// conditional, a block's own array is read and not lent, or the value is a
// copy. Each is executed in emitted C, by the native backend and in the
// interpreter, and the three must agree.
func TestE2EBlockValueOfOuterStorage(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         int
	}{
		// The control of the reuse probe: the arrays stand outside.
		{"indexed past a reused frame", blockValueFill + `main: (): i32 {
  flag: Bool = SEVEN == u32(7)
  a: [256]u8
  b: [256]u8
  fill(span(&a), u8(42))
  fill(span(&b), u8(5))
  va: []u8 = view(&a)
  vb: []u8 = view(&b)
  x: u8 = (flag ? va | vb)[flag ? {
    c: [256]u8
    fill(span(&c), u8(9))
    u32(c[SEVEN]) - u32(9) + SEVEN
  } | {
    u32(0)
  }]
  i32(x)
}
`, 42},
		{"arms with arrays of their own", `main: (): i32 {
  flag: Bool = true
  a: [4]u8 = [4]u8{ 40, 2, 3, 4 }
  b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  x: u8 = (flag ? {
    junk: [4]u8 = [4]u8{ 9, 9, 9, 2 }
    a[0] = a[0] + junk[3]
    view(&a)
  } | {
    other: [4]u8 = [4]u8{ 9, 9, 9, 9 }
    b[0] = other[0]
    view(&b)
  })[0]
  i32(x)
}
`, 42},
		{"a view bound in the arm", `main: (): i32 {
  flag: Bool = true
  a: [4]u8 = [4]u8{ 1, 42, 3, 4 }
  b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  x: u8 = (flag ? {
    junk: [4]u8 = [4]u8{ 9, 9, 9, 9 }
    v: []u8 = view(&a)
    subslice(v, u32(junk[0]) - u32(8), u32(2))
  } | {
    w: []u8 = view(&b)
    w
  })[0]
  i32(x)
}
`, 42},
		{"a field of a record", blockValueCursor + `main: (): i32 {
  flag: Bool = true
  a: [4]u8 = [4]u8{ 42, 2, 3, 4 }
  b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  x: u8 = (flag ? {
    junk: [4]u8 = [4]u8{ 9, 9, 9, 9 }
    c: Cursor = open(view(&a))
    c
  } | {
    d: Cursor = open(view(&b))
    d
  }).data[0]
  i32(x)
}
`, 42},
		{"a string a function returns", `name: (k: u8): string = k == u8(1) ? { "one" } | { "other" }
main: (): i32 {
  flag: Bool = true
  n: u32 = len(flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
    name(a[0])
  } | {
    "none"
  })
  i32_bits_u32(n) + 39
}
`, 42},
		{"a scalar field copied from the block's array", `Mixed[R]: type = struct { data: View[u8, R], code: u8 }
wrap[R]: (buf: View[u8, R], code: u8): Mixed[R] = Mixed { data: buf, code: code }
main: (): i32 {
  flag: Bool = true
  keep: [4]u8 = [4]u8{ 9, 9, 9, 9 }
  c: u8 = (flag ? {
    a: [4]u8 = [4]u8{ 42, 2, 3, 4 }
    Mixed { data: wrap(view(&keep), u8(1)).data, code: a[0] }
  } | {
    Mixed { data: view(&keep), code: u8(0) }
  }).code
  i32(c)
}
`, 42},
		{"a value nothing uses, last in a loop's body", `main: (): i32 {
  flag: Bool = true
  n: i32 = 0
  while n < 3 {
    n = n + 1
    flag ? {
      a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
      view(&a)
    } | {
      b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
      view(&b)
    }
  }
  n + 39
}
`, 42},
		{"a copy of an element", `main: (): i32 {
  flag: Bool = true
  x: u8 = flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 42, 4 }
    a[2]
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    b[2]
  }
  i32(x)
}
`, 42},
		{"a copy of the array", `main: (): i32 {
  flag: Bool = true
  c: [4]u8 = flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 42, 4 }
    a
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    b
  }
  i32(c[2])
}
`, 42},
	} {
		t.Run(tc.name, func(t *testing.T) {
			compiled, abnormal := buildAndRun(t, "block_value", tc.source)
			if abnormal {
				t.Fatalf("compiled program ended abnormally")
			}
			interpreted := interpretChecked(t, tc.source)
			if int64(compiled) != interpreted || compiled != tc.want {
				t.Fatalf("compiled exit %d, interpreted %d, want %d", compiled, interpreted, tc.want)
			}
			native, abnormal := runNativeLane(t, "block_value", tc.source)
			if abnormal || native != tc.want {
				t.Fatalf("native exit %d (abnormal %v), want %d", native, abnormal, tc.want)
			}
		})
	}
}
