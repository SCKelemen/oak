package compiler

import (
	"strings"
	"testing"
)

// The owner of a view or span written in place (docs/spec/50-borrowing.md
// section 2). Defect D27 of docs/notes/library-language-requests-2026-11.md:
// `find(view(&rs[0].data)[u32(0):u32(4)], u8(3))` was refused with
// OAK-B0109, "cannot establish the backing owner of this view or span",
// while the same program with the view bound to a local first was accepted,
// and so was the whole view without the slice. The call that binds a view
// knew `&s[i].field`; the derivation behind a slice, a subslice or a region
// argument did not, so the two forms of one program got two verdicts.

const inlineViewFind = `find: (src: []u8, needle: u8): u32 {
  i: u32 = 0
  while i < len(src) && src[i] != needle { i = i + 1 }
  i
}
R: type = struct { data: [4]u8, n: u32 }
`

const inlineViewMain = `main: (): i32 {
  r: [1]R
  r[0].data = [1, 2, 3, 4]
  i32_bits_u32(seek(span(&r), u32(0), u32(4), u8(3))) + 40
}
`

// Each program was refused; each is the program its bound form is, so it is
// executed in emitted C, by the native backend and in the interpreter, and
// the three must agree.
func TestE2EInlineViewSliceOwner(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         int
	}{
		{"the reduction", inlineViewFind + `main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  i32_bits_u32(find(view(&rs[0].data)[u32(0):u32(4)], u8(3))) + 40
}
`, 42},
		{"the bound form", inlineViewFind + `main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  v: []u8 = view(&rs[0].data)
  i32_bits_u32(find(v[u32(0):u32(4)], u8(3))) + 40
}
`, 42},
		{"through a span parameter, in a tail call", inlineViewFind + `seek: (reader: [*]R, a: u32, b: u32, delim: u8): u32 = find(view(&reader[0].data)[a:b], delim)
` + inlineViewMain, 42},
		// The callee is handed a view of this frame's own array, so the
		// call is not run in this frame (docs/spec/85-discipline.md §2).
		{"of a local, in a tail call", inlineViewFind + `seek: (reader: [*]R, a: u32, b: u32, delim: u8): u32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  find(view(&rs[0].data)[a:b], delim)
}
` + inlineViewMain, 42},
		{"subslice of the view", inlineViewFind + `seek: (reader: [*]R, a: u32, b: u32, delim: u8): u32 = find(subslice(view(&reader[0].data), a, b), delim)
` + inlineViewMain, 42},
		{"generic record and function", `find: (src: []u8, needle: u8): u32 {
  i: u32 = 0
  while i < len(src) && src[i] != needle { i = i + 1 }
  i
}
R[N: u32]: type = struct { data: [N]u8, n: u32 }
seek[N: u32]: (reader: [*]R[N], a: u32, b: u32, delim: u8): u32 = find(view(&reader[0].data)[a:b], delim)
main: (): i32 {
  r: [1]R[4]
  r[0].data = [1, 2, 3, 4]
  i32_bits_u32(seek(span(&r), u32(0), u32(4), u8(3))) + 40
}
`, 42},
		{"declared", inlineViewFind + `main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 39, 4]
  w: []u8 = view(&rs[0].data)[u32(1):u32(4)]
  i32(w[1]) + 3
}
`, 42},
		{"matched", inlineViewFind + `main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 39, 4]
  view(&rs[0].data)[u32(1):u32(4)] ? | m => i32(m[1]) + 3
}
`, 42},
		{"region argument", inlineViewFind + `frame[Rg]: (buf: View[u8, Rg], at: u32): View[u8, Rg] = subslice(buf, at, len(buf) - at)
main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 39, 4]
  t: []u8 = frame(view(&rs[0].data)[u32(1):u32(4)], u32(1))
  i32(t[0]) + 3
}
`, 42},
		{"writable slice, owner read after the call", `fill: (dst: [*]u8, x: u8): u32 {
  dst[0] = x
  len(dst)
}
R: type = struct { data: [4]u8, n: u32 }
main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  n: u32 = fill(span(&rs[0].data)[u32(1):u32(3)], u8(40))
  i32_bits_u32(n) + i32(rs[0].data[1])
}
`, 42},
		{"owner written after the call", inlineViewFind + `main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  n: u32 = find(view(&rs[0].data)[u32(0):u32(4)], u8(3))
  rs[0].data[0] = 40
  i32_bits_u32(n) + i32(rs[0].data[0])
}
`, 42},
		// `view(s)` lends the span for reading, and so does a slice of it:
		// the two readers overlap (section 2).
		{"a slice of a span's view beside the whole view", `both: (a: []u8, b: []u8): u32 = u32(a[0]) + u32(b[3])
total: (sp: [*]u8): u32 = both(view(sp)[u32(0):u32(2)], view(sp))
main: (): i32 {
  xs: [4]u8 = [2, 0, 0, 40]
  i32_bits_u32(total(span(&xs)))
}
`, 42},
		{"two region results of one span's view", `frame[Rg]: (buf: View[u8, Rg], at: u32): View[u8, Rg] = subslice(buf, at, len(buf) - at)
total: (sp: [*]u8): u32 {
  a: []u8 = frame(view(sp), u32(0))
  b: []u8 = frame(view(sp), u32(3))
  u32(a[0]) + u32(b[0])
}
main: (): i32 {
  xs: [4]u8 = [2, 0, 0, 40]
  i32_bits_u32(total(span(&xs)))
}
`, 42},
		// A literal passed straight to a callee is specialized away
		// (docs/spec/10-syntax.md §3c): the view it captures is lent for
		// the call.
		{"declared, then captured by a literal passed to a callee", inlineViewFind + `apply: (f: (u32) -> u32, x: u32): u32 = f(x)
main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 39, 4]
  w: []u8 = view(&rs[0].data)[u32(1):u32(4)]
  i32_bits_u32(apply(fn(i: u32): u32 = u32(w[i]), u32(1))) + 3
}
`, 42},
	} {
		t.Run(tc.name, func(t *testing.T) {
			compiled, abnormal := buildAndRun(t, "inline_view", tc.source)
			if abnormal {
				t.Fatalf("compiled program ended abnormally")
			}
			interpreted := interpretChecked(t, tc.source)
			if int64(compiled) != interpreted || compiled != tc.want {
				t.Fatalf("compiled exit %d, interpreted %d, want %d", compiled, interpreted, tc.want)
			}
			native, abnormal := runNativeLane(t, "inline_view", tc.source)
			if abnormal || native != tc.want {
				t.Fatalf("native exit %d (abnormal %v), want %d", native, abnormal, tc.want)
			}
		})
	}
}

// The inline form takes the loan the bound form takes, and may not do what
// the bound form may not: the owner is not written or lent for writing
// while the result lives, and the result does not outlive the owner.
func TestInlineViewSliceOwnerIsHeld(t *testing.T) {
	for _, tc := range []struct{ name, source, want string }{
		{"owner written while the declared slice is live", inlineViewFind + `main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  w: []u8 = view(&rs[0].data)[u32(0):u32(4)]
  rs[0].data[2] = 99
  i32(w[2])
}
`, "OAK-B0103"},
		{"owner written in the arm that holds the slice", inlineViewFind + `main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  view(&rs[0].data)[u32(0):u32(4)] ? | m => {
    rs[0].data[2] = 99
    i32(m[2])
  }
}
`, "OAK-B0103"},
		{"span of the owner beside the slice in one call", `clash: (a: []u8, b: [*]u8): u32 {
  b[0] = u8(9)
  u32(a[0])
}
R: type = struct { data: [4]u8, n: u32 }
main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  i32_bits_u32(clash(view(&rs[0].data)[u32(0):u32(4)], span(&rs[0].data)))
}
`, "OAK-B0105"},
		{"returned", inlineViewFind + `leak: (): []u8 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  view(&rs[0].data)[u32(0):u32(4)]
}
main: (): i32 {
  got: []u8 = leak()
  i32(got[2])
}
`, "OAK-B0109"},
		{"returned in the region of another parameter", inlineViewFind + `leak[Rg]: (anchor: View[u8, Rg]): View[u8, Rg] {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  view(&rs[0].data)[u32(0):u32(4)]
}
main: (): i32 {
  keep: [4]u8 = [5, 6, 7, 8]
  got: []u8 = leak(view(&keep))
  i32(got[2])
}
`, "OAK-B0113"},
		{"the value of the block that declares the owner", inlineViewFind + `main: (): i32 {
  keep: [4]u8 = [5, 6, 7, 8]
  flag: Bool = keep[0] == u8(5)
  w: []u8 = flag ? {
    rs: [1]R
    rs[0].data = [1, 2, 3, 4]
    view(&rs[0].data)[u32(0):u32(4)]
  } | {
    view(&keep)
  }
  i32(w[2])
}
`, "OAK-B0109"},
		{"stored in a record of the enclosing block", inlineViewFind + `Cursor[Rg]: type = struct { data: View[u8, Rg], pos: u32 }
main: (): i32 {
  keep: [4]u8 = [5, 6, 7, 8]
  c: Cursor = Cursor { data: view(&keep), pos: u32(0) }
  {
    rs: [1]R
    rs[0].data = [1, 2, 3, 4]
    c.data = view(&rs[0].data)[u32(0):u32(4)]
  }
  i32(c.data[2])
}
`, "OAK-B0109"},
		{"returned in a record", inlineViewFind + `Cursor[Rg]: type = struct { data: View[u8, Rg], pos: u32 }
leak[Rg]: (anchor: View[u8, Rg]): Cursor[Rg] {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  Cursor { data: view(&rs[0].data)[u32(0):u32(4)], pos: u32(0) }
}
main: (): i32 {
  keep: [4]u8 = [5, 6, 7, 8]
  got: Cursor = leak(view(&keep))
  i32(got.data[2])
}
`, "OAK-B0113"},
		{"captured by a literal that is kept", inlineViewFind + `apply: (f: (u32) -> u32, x: u32): u32 = f(x)
main: (): i32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  w: []u8 = view(&rs[0].data)[u32(0):u32(4)]
  g := fn(i: u32): u32 = u32(w[i])
  i32_bits_u32(apply(g, u32(1)) + apply(g, u32(2)))
}
`, "OAK-T0401"},
		{"captured by a literal that is returned", inlineViewFind + `mk: (): (u32) -> u32 {
  rs: [1]R
  rs[0].data = [1, 2, 3, 4]
  w: []u8 = view(&rs[0].data)[u32(0):u32(4)]
  g := fn(i: u32): u32 = u32(w[i])
  g
}
main: (): i32 {
  f: (u32) -> u32 = mk()
  i32_bits_u32(f(u32(2)))
}
`, "OAK-T0401"},
		{"the span written beside a slice of its view", `clash: (a: []u8, b: [*]u8): u32 {
  b[0] = u8(9)
  u32(a[0])
}
total: (sp: [*]u8): u32 = clash(view(sp)[u32(0):u32(2)], sp)
main: (): i32 {
  xs: [4]u8 = [1, 2, 3, 4]
  i32_bits_u32(total(span(&xs)))
}
`, "OAK-B0107"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("inline_view.oak", tc.source).Check().Get()
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected %s, got %v", tc.want, err)
			}
		})
	}
}
