package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// aliasShape is one way a function can write through storage that is not
// syntactically its own parameter (docs/spec/95-extraction.md section 3a).
// Every shape defines
//
//	run: (dst: [*]u8, x: u8): u32
//
// and is driven over the same eight-byte destination. The differential
// requirement is the one the extraction's trust rests on: either the
// extractor refuses the program with a located reason, or the extracted
// definition's result AND the final contents of the destination equal the
// compiled program's and the interpreter's. A shape the extractor accepts
// while its model disagrees is the defect class this test exists to stop.
type aliasShape struct {
	name string
	// source defines run and its helpers.
	source string
	// refused is the text the extractor's error must contain when the shape
	// is outside the modeled subset; empty when the shape must be modeled.
	refused string
	// unchecked marks a shape the Oak front end itself rejects (the borrow
	// checker or the type checker): it documents why the shape cannot reach
	// the extractor, and fails if the front end starts accepting it, so the
	// shape is then classified rather than silently unguarded.
	unchecked bool
	// roots are the extraction roots (run when empty).
	roots []string
	// oakDrive computes `r: u32` from `buf: [8]u8` in the Oak driver, and
	// leanDrive is the matching Lean term of type
	// `Option (UInt32 × Array UInt8)` over NS (the shape's namespace), BUF,
	// X, and FUEL. Both default to the call of run.
	oakDrive  string
	leanDrive string
	// compiledOnly, when set, says why the interpreter is not asked (it
	// has no method dispatch on receivers); the compiled program still is.
	compiledOnly string
}

const aliasFill = `
fill: (s: [*]u8, v: u8): () {
  i: u32 = 0
  while i < len(s) {
    s[i] = v
    i = i + u32(1)
  }
}
`

// aliasShapes is the corpus. Every entry names the storage path the write
// takes; the modeled ones are compared in three realizations, the refused
// ones must be refused.
var aliasShapes = []aliasShape{
	// ---- windows by subslice ----
	{name: "subslice_store", source: `
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(1), u32(2))
  part[0] = x
  u32(part[0])
}`},
	{name: "subslice_call", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(1), u32(2))
  fill(part, x)
  u32(len(part))
}`},
	{name: "subslice_computed_start", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  at: u32 = u32(x) % u32(4)
  part: [*]u8 = subslice(dst, at + u32(1), u32(3))
  at = u32(7)
  fill(part, x)
  at
}`},
	// ---- windows by slice syntax ----
	{name: "slice_store", source: `
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = dst[1:3]
  part[1] = x
  u32(part[1])
}`},
	{name: "slice_call", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = dst[2:5]
  fill(part, x)
  u32(len(part))
}`},
	{name: "slice_open_ends", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  true ? { head: [*]u8 = dst[:2]
    fill(head, x) }
  true ? { tail: [*]u8 = dst[6:]
    fill(tail, x + u8(1)) }
  u32(dst[0]) + u32(dst[7])
}`},
	// ---- span(&local): a caller-owned array ----
	{name: "span_local_bound", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  true ? { s: [*]u8 = span(&local)
    fill(s, x)
    s[3] = x + u8(1) }
  dst[0] = local[0]
  dst[1] = local[3]
  u32(local[1])
}`},
	{name: "span_local_inline", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  fill(span(&local), x)
  dst[0] = local[2]
  u32(local[3])
}`},
	{name: "span_local_window", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  true ? { s: [*]u8 = span(&local)
    w: [*]u8 = subslice(s, u32(1), u32(2))
    fill(w, x) }
  dst[0] = local[0]
  dst[1] = local[1]
  dst[2] = local[2]
  dst[3] = local[3]
  u32(local[2])
}`},
	// ---- a span stored in a local ----
	{name: "span_rebound_whole", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  true ? { other: [*]u8 = dst
    other[0] = x
    fill(other, x + u8(1))
    other[7] = x }
  u32(dst[0]) + u32(dst[7])
}`},
	// ---- through calls ----
	{name: "two_levels", source: aliasFill + `
mid: (s: [*]u8, v: u8): () {
  fill(s, v)
  s[0] = v + u8(1)
}
run: (dst: [*]u8, x: u8): u32 {
  mid(dst, x)
  u32(dst[0])
}`},
	{name: "two_levels_windowed", source: aliasFill + `
mid: (s: [*]u8, v: u8): () {
  inner: [*]u8 = subslice(s, u32(1), u32(2))
  fill(inner, v)
}
run: (dst: [*]u8, x: u8): u32 {
  true ? { outer: [*]u8 = subslice(dst, u32(2), u32(5))
    mid(outer, x) }
  u32(dst[3])
}`},
	{name: "window_inline_subslice_argument", refused: "is outside the extracted subset: it must name its owner", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  fill(subslice(dst, u32(1), u32(2)), x)
  u32(dst[1])
}`},
	{name: "window_inline_slice_argument", refused: "is outside the extracted subset: it must name its owner", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  fill(dst[1:3], x)
  u32(dst[1])
}`},
	// ---- windows of windows ----
	{name: "window_of_window_subslice", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  a: [*]u8 = subslice(dst, u32(1), u32(6))
  b: [*]u8 = subslice(a, u32(2), u32(3))
  fill(b, x)
  true ? { c: [*]u8 = subslice(b, u32(1), u32(1))
    c[0] = x + u8(1) }
  u32(b[1])
}`},
	{name: "window_of_window_mixed", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  a: [*]u8 = dst[1:7]
  b: [*]u8 = subslice(a, u32(1), u32(4))
  c: [*]u8 = b[2:4]
  c[1] = x
  fill(c, x + u8(2))
  u32(len(c))
}`},
	// ---- two windows of one span, live at once ----
	// The borrow checker folds slice bounds but not subslice arguments, so
	// sibling subslice windows are rejected before extraction.
	{name: "sibling_windows_subslice", unchecked: true, source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  local: [8]u8
  r: u32 = 0
  true ? { parent: [*]u8 = span(&local)
    left: [*]u8 = subslice(parent, u32(0), u32(4))
    right: [*]u8 = subslice(parent, u32(4), u32(4))
    left[0] = x
    right[0] = x + u8(1)
    fill(left, x + u8(2))
    right[3] = left[1]
    left[2] = right[0]
    r = u32(left[2]) + u32(right[3]) }
  i: u32 = 0
  while i < u32(8) {
    dst[i] = local[i]
    i = i + u32(1)
  }
  r
}`},
	{name: "sibling_windows_slice", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  local: [8]u8
  r: u32 = 0
  true ? { parent: [*]u8 = span(&local)
    left: [*]u8 = parent[0:4]
    right: [*]u8 = parent[4:8]
    left[0] = x
    right[0] = x + u8(1)
    fill(left, x + u8(2))
    right[3] = left[1]
    left[2] = right[0]
    r = u32(left[2]) + u32(right[3]) }
  i: u32 = 0
  while i < u32(8) {
    dst[i] = local[i]
    i = i + u32(1)
  }
  r
}`},
	// ---- windows under control flow ----
	{name: "window_written_in_loop", source: `
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(2), u32(4))
  i: u32 = 0
  while i < u32(4) {
    part[i] = x + u8_trunc_u32(i)
    i = i + u32(1)
  }
  u32(part[3])
}`},
	{name: "window_declared_in_loop", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  i: u32 = 0
  while i < u32(4) {
    true ? { part: [*]u8 = subslice(dst, i * u32(2), u32(2))
      fill(part, x + u8_trunc_u32(i))
      part[1] = x }
    i = i + u32(1)
  }
  u32(dst[6])
}`},
	{name: "window_in_conditional", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  x > u8(5) ? { part: [*]u8 = subslice(dst, u32(1), u32(2))
    fill(part, x) } | { part2: [*]u8 = subslice(dst, u32(5), u32(2))
    part2[0] = x }
  part3: [*]u8 = subslice(dst, u32(6), u32(2))
  x > u8(5) ? { part3[0] = x + u8(3) } | { part3[1] = x }
  u32(part3[0])
}`},
	{name: "window_in_integer_match", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(3), u32(3))
  u32(x) % u32(3) ?
    | 0 => { part[0] = x }
    | 1 => { fill(part, x) }
    | _ => { part[2] = x + u8(9) }
  u32(part[1])
}`},
	{name: "window_reused_name_in_sibling_blocks", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  true ? { w: [*]u8 = subslice(dst, u32(0), u32(2))
    fill(w, x) }
  true ? { w: [*]u8 = subslice(dst, u32(5), u32(2))
    w[1] = x + u8(1) }
  u32(dst[6])
}`},
	// ---- records holding spans ----
	{name: "record_span_field_local", refused: "holds a writable span in a record, which is outside the extracted subset", source: `
Holder: type = struct { data: [*]u8, n: u32 }
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  true ? { h: Holder = Holder { data: span(&local), n: u32(1) }
    h.data[0] = x }
  dst[0] = local[0]
  u32(local[0])
}`},
	{name: "record_span_field_returned", refused: "holds a writable span in a record, which is outside the extracted subset", source: `
Holder[R]: type = struct { data: Span[u8, R], n: u32 }
hold[R]: (data: Span[u8, R]): Holder[R] = Holder { data: data, n: u32(0) }
poke[R]: (h: Holder[R], v: u8): () { h.data[0] = v }
run: (dst: [*]u8, x: u8): u32 {
  true ? { h: Holder = hold(dst)
    poke(h, x) }
  u32(dst[0])
}`},
	{name: "record_span_parameter", roots: []string{"relay"}, source: `
Holder[R]: type = struct { data: Span[u8, R], n: u32 }
hold[R]: (data: Span[u8, R]): Holder[R] = Holder { data: data, n: u32(0) }
poke[R]: (h: Holder[R], v: u8): () { h.data[1] = v }
relay[R]: (h: Holder[R], v: u8): u32 {
  poke(h, v)
  h.data[2] = v + u8(1)
  u32(h.data[1]) + u32(h.data[2])
}`, oakDrive: `  r: u32 = 0
  true ? { h: Holder = hold(span(&buf))
    r = relay(h, u8(X)) }
`, leanDrive: `(NS.relay { data := BUF, n := 0 } X FUEL).map (fun (v, h) => (v, h.data))`},
	{name: "record_span_field_window", roots: []string{"windowed"}, refused: "is outside the extracted subset: its owner is not tracked", source: aliasFill + `
Holder[R]: type = struct { data: Span[u8, R], n: u32 }
hold[R]: (data: Span[u8, R]): Holder[R] = Holder { data: data, n: u32(0) }
windowed[R]: (h: Holder[R], v: u8): u32 {
  true ? { w: [*]u8 = subslice(h.data, u32(1), u32(2))
    fill(w, v) }
  u32(h.data[1])
}`, oakDrive: `  r: u32 = 0
  true ? { h: Holder = hold(span(&buf))
    r = windowed(h, u8(X)) }
`, leanDrive: `(NS.windowed { data := BUF, n := 0 } X FUEL).map (fun (v, h) => (v, h.data))`},
	{name: "record_span_field_argument", roots: []string{"relayed"}, refused: "is outside the extracted subset: it must name its owner", source: aliasFill + `
Holder[R]: type = struct { data: Span[u8, R], n: u32 }
hold[R]: (data: Span[u8, R]): Holder[R] = Holder { data: data, n: u32(0) }
relayed[R]: (h: Holder[R], v: u8): u32 {
  fill(h.data, v)
  u32(h.data[1])
}`, oakDrive: `  r: u32 = 0
  true ? { h: Holder = hold(span(&buf))
    r = relayed(h, u8(X)) }
`, leanDrive: `(NS.relayed { data := BUF, n := 0 } X FUEL).map (fun (v, h) => (v, h.data))`},
	// ---- a callee that returns a span derived from its argument ----
	{name: "returned_span", refused: "is outside the extracted subset: its owner is not tracked", source: `
pick: (s: [*]u8): [*]u8 = subslice(s, u32(1), u32(2))
run: (dst: [*]u8, x: u8): u32 {
  true ? { p: [*]u8 = pick(dst)
    p[0] = x }
  u32(dst[1])
}`},
	{name: "returned_span_whole", refused: "is outside the extracted subset: its owner is not tracked", source: `
same: (s: [*]u8): [*]u8 = s
run: (dst: [*]u8, x: u8): u32 {
  true ? { p: [*]u8 = same(dst)
    p[0] = x }
  u32(dst[0])
}`},
	// ---- a span chosen between owners ----
	{name: "chosen_span", refused: "is outside the extracted subset: its owner is not tracked", source: `
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  true ? { s: [*]u8 = x > u8(5) ? { subslice(dst, u32(0), u32(2)) } | { subslice(dst, u32(4), u32(2)) }
    s[0] = x }
  u32(dst[0]) + u32(local[0])
}`},
	// ---- generic templates instantiated over spans ----
	{name: "generic_window", source: `
stamp[T]: (s: [*]T, v: T): () {
  w: [*]T = subslice(s, u32(2), u32(2))
  w[1] = v
}
run: (dst: [*]u8, x: u8): u32 {
  stamp[u8](dst, x)
  u32(dst[3])
}`},
	// ---- a call that writes, outside statement position ----
	{name: "call_in_loop_condition", source: `
step: (s: [*]u8, v: u8): Bool {
  s[0] = s[0] + u8(1)
  s[0] < v
}
run: (dst: [*]u8, x: u8): u32 {
  n: u32 = 0
  while step(dst, u8(15)) {
    n = n + u32(1)
  }
  n
}`},
	{name: "call_in_loop_condition_windowed", source: `
step: (s: [*]u8, v: u8): Bool {
  s[0] = s[0] + u8(1)
  s[0] < v
}
run: (dst: [*]u8, x: u8): u32 {
  n: u32 = 0
  part: [*]u8 = subslice(dst, u32(3), u32(2))
  while step(part, u8(19)) {
    n = n + u32(1)
  }
  n
}`},
	{name: "call_in_result_expression", source: `
bump: (s: [*]u8, v: u8): u32 {
  s[0] = v
  u32(s[0])
}
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = dst[2:4]
  bump(part, x)
}`},
	{name: "call_in_value_arm", source: `
bump: (s: [*]u8, v: u8): u32 {
  s[0] = v
  u32(s[0])
}
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(2), u32(2))
  r: u32 = x > u8(5) ? { part[1] = x
    bump(part, x + u8(1)) } | { u32(0) }
  r
}`},
	{name: "call_in_result_value_arm", source: `
bump: (s: [*]u8, v: u8): u32 {
  s[0] = v
  u32(s[0])
}
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(2), u32(2))
  x > u8(5) ? bump(part, x + u8(1)) | u32(0)
}`},
	// ---- one window name over two owners inside one body ----
	{name: "window_name_over_two_owners_in_loop", source: aliasFill + `
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  i: u32 = 0
  while i < u32(2) {
    true ? { w: [*]u8 = subslice(dst, i * u32(3), u32(2))
      fill(w, x + u8_trunc_u32(i)) }
    true ? { s: [*]u8 = span(&local)
      true ? { w: [*]u8 = subslice(s, i, u32(2))
        w[1] = x } }
    i = i + u32(1)
  }
  dst[7] = local[1] + local[2]
  u32(local[2])
}`},
	// ---- package state reached through a span ----
	{name: "global_span_window", source: aliasFill + `
G: [4]u8
run: (dst: [*]u8, x: u8): u32 {
  true ? { s: [*]u8 = span(&G)
    w: [*]u8 = subslice(s, u32(1), u32(2))
    fill(w, x) }
  dst[0] = G[1]
  dst[1] = G[3]
  u32(G[2])
}`, leanDrive: `(NS.run BUF X NS.G_init FUEL).map (fun (v, d, _) => (v, d))`},
	// ---- a method whose receiver precedes a span parameter ----
	{name: "method_span_parameter", compiledOnly: "the interpreter does not bind method receivers", source: `
Tag: type = Live: u8 | Dead
fn (t: Tag) stamp(s: [*]u8, at: u32): u32 {
  v: u8 = t ? | .Live(b) => b | .Dead => u8(0)
  s[at] = v
  w: [*]u8 = subslice(s, at + u32(1), u32(2))
  w[1] = v + u8(1)
  u32(w[1])
}
run: (dst: [*]u8, x: u8): u32 {
  t: Tag = .Live(x)
  t.stamp(dst, u32(2))
}`},
	// ---- a capturing literal: the capture travels as a parameter ----
	{name: "closure_captures_window", source: `
each_index: (visit: (u32) -> (), n: u32): () {
  i: u32 = 0
  while i < n {
    visit(i)
    i = i + u32(1)
  }
}
run: (dst: [*]u8, x: u8): u32 {
  target: [*]u8 = subslice(dst, u32(4), u32(3))
  each_index(fn(i: u32): () { target[i] = x + u8_trunc_u32(i) }, u32(3))
  u32(target[2])
}`},
	// ---- names the translation generates for itself ----
	{name: "user_names_like_generated_ones", source: `
bump: (s: [*]u8, v: u8): u32 {
  s[0] = v
  u32(s[0])
}
run: (dst: [*]u8, x: u8): u32 {
  r1: u32 = u32(5)
  r2: u32 = bump(dst, x)
  r3: u32 = bump(dst, x + u8(1))
  r1 + r2 + r3
}`},
	{name: "user_name_like_window_start", refused: "needs the name part_lo", source: `
run: (dst: [*]u8, x: u8): u32 {
  part_lo: u32 = u32(4)
  part: [*]u8 = subslice(dst, u32(1), u32(2))
  part[0] = x
  part_lo
}`},
	{name: "window_start_calls", refused: "which calls a function", source: `
next: (s: [*]u8): u32 {
  s[0] = s[0] + u8(1)
  u32(s[0]) % u32(4)
}
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  part: [*]u8 = subslice(dst, next(span(&local)), u32(2))
  part[0] = x
  u32(local[0])
}`},
	// ---- shapes the Oak front end rejects, so they cannot be extracted ----
	{name: "owner_read_while_window_live", unchecked: true, source: `
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  s: [*]u8 = span(&local)
  s[0] = x
  dst[0] = local[0]
  u32(s[0])
}`},
	{name: "owner_written_while_window_live", unchecked: true, source: `
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(0), u32(2))
  dst[0] = x
  u32(part[0])
}`},
	{name: "overlapping_windows", unchecked: true, source: `
run: (dst: [*]u8, x: u8): u32 {
  left: [*]u8 = subslice(dst, u32(0), u32(4))
  right: [*]u8 = subslice(dst, u32(2), u32(4))
  left[3] = x
  u32(right[1])
}`},
	{name: "span_rebound", unchecked: true, source: `
run: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(0), u32(2))
  part = subslice(dst, u32(2), u32(2))
  part[0] = x
  u32(part[0])
}`},
	{name: "span_and_view_of_one_owner_as_arguments", unchecked: true, source: `
mix: (s: [*]u8, v: []u8): u32 {
  s[0] = u8(9)
  u32(v[0])
}
run: (dst: [*]u8, x: u8): u32 {
  local: [4]u8
  dst[0] = x
  mix(span(&local), view(&local))
}`},
	{name: "global_viewed_while_callee_writes_it", unchecked: true, source: `
G: [4]u8
peek_after: (v: []u8, x: u8): u32 {
  G[0] = x
  u32(v[0])
}
run: (dst: [*]u8, x: u8): u32 {
  dst[0] = x
  peek_after(view(&G), x)
}`},
	{name: "global_spanned_while_callee_writes_it", unchecked: true, source: `
G: [4]u8
poke: (v: u8): () { G[0] = v }
run: (dst: [*]u8, x: u8): u32 {
  r: u32 = 0
  true ? { s: [*]u8 = span(&G)
    poke(x)
    r = u32(s[0]) }
  dst[0] = G[0]
  r
}`},
	{name: "one_span_as_two_arguments", unchecked: true, source: `
both: (a: [*]u8, b: [*]u8): u32 {
  a[0] = u8(9)
  u32(b[0])
}
run: (dst: [*]u8, x: u8): u32 {
  both(dst, dst)
}`},
}

// aliasInitial is the destination every shape starts from, and aliasX its
// scalar argument.
var aliasInitial = [8]uint8{10, 11, 12, 13, 14, 15, 16, 17}

const aliasX = 77

// aliasOakMain is the driver: it runs the shape and returns 42 when the
// result and every destination byte equal the expected values, else an
// index naming the first difference from the end (100 for the result,
// 1..8 for a byte).
func aliasOakMain(shape aliasShape, result uint32, final [8]uint8) string {
	var b strings.Builder
	b.WriteString("\nmain: (): i32 {\n  buf: [8]u8\n")
	for i, v := range aliasInitial {
		fmt.Fprintf(&b, "  buf[%d] = u8(%d)\n", i, v)
	}
	drive := shape.oakDrive
	if drive == "" {
		drive = "  r: u32 = run(span(&buf), u8(X))\n"
	}
	b.WriteString(strings.ReplaceAll(drive, "X", strconv.Itoa(aliasX)))
	b.WriteString("  code: i32 = 42\n")
	for i, v := range final {
		fmt.Fprintf(&b, "  buf[%d] != u8(%d) ? { code = %d }\n", i, v, i+1)
	}
	fmt.Fprintf(&b, "  r != u32(%d) ? { code = 100 }\n  code\n}\n", result)
	return b.String()
}

// aliasInterpret runs a checked program's main in the evaluator.
func aliasInterpret(t *testing.T, src string) (int64, error) {
	t.Helper()
	model, err := New().WithSource("alias.oak", src).Check().Get()
	if err != nil {
		return 0, err
	}
	env := object.NewEnvironment()
	env.SetArithmeticWidths(model.TypeChecker.ArithmeticType)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if evalErr, ok := result.(*object.Error); ok {
			return 0, fmt.Errorf("interpreter setup: %s", evalErr.Message)
		}
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	integer, ok := result.(*object.Integer)
	if !ok {
		return 0, fmt.Errorf("interpreted main returned %v", result)
	}
	return integer.Value, nil
}

// aliasDescribe names what a driver's exit code says differs.
func aliasDescribe(code int64) string {
	switch {
	case code == 42:
		return "agrees"
	case code == 100:
		return "the result differs"
	case code >= 1 && code <= 8:
		return fmt.Sprintf("destination byte %d differs", code-1)
	}
	return fmt.Sprintf("exit %d", code)
}

// TestLeanAliasDifferential holds the extraction to the compiled program
// and the interpreter on every aliasing shape: a write through a window, a
// rebound span, a callee, a record, or a returned span either reaches the
// owner in the extracted model exactly as it does in the program, or the
// extractor refuses the function. It needs the Lean toolchain; the
// refusals are checked without it.
func TestLeanAliasDifferential(t *testing.T) {
	skipInShort(t)
	type extracted struct {
		shape aliasShape
		lean  string
	}
	var modeled []extracted
	for _, shape := range aliasShapes {
		comp := New().WithSource("alias_"+shape.name+".oak", shape.source+aliasOakMain(shape, 0, aliasInitial))
		if _, err := comp.Check().Get(); err != nil {
			if !shape.unchecked {
				t.Errorf("%s: the front end rejects the shape, so it guards nothing: %v", shape.name, err)
			}
			continue
		}
		if shape.unchecked {
			t.Errorf("%s: the front end now accepts this shape; classify it as modeled or refused", shape.name)
			continue
		}
		roots := shape.roots
		if len(roots) == 0 {
			roots = []string{"run"}
		}
		text, err := New().WithSource("alias_"+shape.name+".oak", shape.source).EmitLeanRoots("Alias."+shape.name, roots).Get()
		if shape.refused != "" {
			if err == nil {
				// Compared below as well, so the report shows what the
				// accepted model computes against the program.
				t.Errorf("%s: the extractor accepted a shape it does not model", shape.name)
				modeled = append(modeled, extracted{shape, text})
			} else if !strings.Contains(err.Error(), shape.refused) {
				t.Errorf("%s: refused, but without the located reason %q: %v", shape.name, shape.refused, err)
			} else {
				t.Logf("%s: refused: %v", shape.name, err)
			}
			continue
		}
		if err != nil {
			t.Errorf("%s: the extractor refused a shape it should model: %v", shape.name, err)
			continue
		}
		modeled = append(modeled, extracted{shape, text})
	}

	lake := findLake()
	if lake == "" {
		t.Skip("lake not found (PATH or ~/.elan/bin); the differential comparison needs the Lean toolchain")
	}
	root, err := filepath.Abs(filepath.Join("..", "spec", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	// One Lean file: every modeled shape under its own namespace, and a
	// main that prints `name result b0 .. b7` per shape.
	var driver strings.Builder
	var mainBody strings.Builder
	initial := make([]string, len(aliasInitial))
	for i, v := range aliasInitial {
		initial[i] = strconv.Itoa(int(v))
	}
	for _, e := range modeled {
		body := e.lean
		// Imports must lead the file; these shapes need none.
		if strings.Contains(body, "\nimport ") {
			t.Fatalf("%s: unexpected import in a core-only extraction", e.shape.name)
		}
		driver.WriteString(body)
		driver.WriteString("\n")
		drive := e.shape.leanDrive
		if drive == "" {
			drive = "NS.run BUF X FUEL"
		}
		drive = strings.NewReplacer(
			"NS", "Alias."+e.shape.name,
			"BUF", "(#["+strings.Join(initial, ", ")+"] : Array UInt8)",
			"X", fmt.Sprintf("(%d : UInt8)", aliasX),
			"FUEL", "100000",
		).Replace(drive)
		fmt.Fprintf(&mainBody, "  IO.println (aliasShow %q (%s))\n", e.shape.name, drive)
	}
	driver.WriteString(`
def aliasShow (name : String) (r : Option (UInt32 × Array UInt8)) : String :=
  match r with
  | some (v, xs) => name ++ " " ++ toString v.toNat ++ String.join (xs.toList.map (fun b => " " ++ toString b.toNat))
  | none => name ++ " none"

def main : IO Unit := do
`)
	driver.WriteString(mainBody.String())
	dir := t.TempDir()
	path := filepath.Join(dir, "AliasDifferential.lean")
	if dump := os.Getenv("OAK_ALIAS_DUMP"); dump != "" {
		_ = os.MkdirAll(dump, 0o755)
		path = filepath.Join(dump, "AliasDifferential.lean")
	}
	if err := os.WriteFile(path, []byte(driver.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	run := exec.Command(lake, "env", "lean", "--run", path)
	run.Dir = root
	out, err := run.CombinedOutput()
	if err != nil {
		t.Fatalf("lean --run: %v\n%s", err, out)
	}
	lines := strings.Split(strings.TrimRight(string(out), "\n"), "\n")
	if len(lines) != len(modeled) {
		t.Fatalf("lean printed %d lines for %d shapes:\n%s", len(lines), len(modeled), out)
	}
	for i, e := range modeled {
		fields := strings.Fields(lines[i])
		if len(fields) != 10 || fields[0] != e.shape.name {
			t.Errorf("%s: the extraction returned no value on a run the program completes: %q", e.shape.name, lines[i])
			continue
		}
		var final [8]uint8
		result, _ := strconv.ParseUint(fields[1], 10, 32)
		for j := range final {
			v, _ := strconv.ParseUint(fields[2+j], 10, 8)
			final[j] = uint8(v)
		}
		// A shape must actually write: an unchanged destination would let
		// a dropped write pass as agreement.
		if final == aliasInitial {
			t.Errorf("%s: the shape leaves the destination unchanged, so it cannot detect a dropped write", e.shape.name)
		}
		// The compiled program and the interpreter are each asked whether
		// they produce exactly what the extraction computed.
		program := e.shape.source + aliasOakMain(e.shape, uint32(result), final)
		_, code, abnormal := buildAndRunOutput(t, "alias_"+e.shape.name, program)
		if abnormal || code != 42 {
			t.Errorf("%s: the compiled program disagrees with the extraction (%s, abnormal=%v); extraction computed %s", e.shape.name, aliasDescribe(int64(code)), abnormal, lines[i])
		}
		if e.shape.compiledOnly != "" {
			continue
		}
		interpreted, err := aliasInterpret(t, program)
		if err != nil {
			t.Errorf("%s: interpreter: %v", e.shape.name, err)
		} else if interpreted != 42 {
			t.Errorf("%s: the interpreter disagrees with the extraction (%s); extraction computed %s", e.shape.name, aliasDescribe(interpreted), lines[i])
		}
	}
}
