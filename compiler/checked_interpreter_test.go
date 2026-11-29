package compiler

import "testing"

// The helpers that interpret a checked program install the checker's types
// (object.Environment.SetCheckedTypes), so a shorthand constructor is a
// value of the sum type the checker resolved it to
// (docs/spec/30-adts-patterns.md section 2), whatever the other sum types
// name their variants. Left to the variant's name the interpreter refuses
// one that two sum types own (`cannot infer unique type for variant`), and
// a program that imports the standard library meets such names as a matter
// of course: several of the prelude's error types have a
// `DestinationTooSmall`, and the rings package's `IntrusivePop.Empty` sits
// beside the prelude's `CollectionError.Empty`.
//
// Here Tray and Slot share `Empty`, and Slot shares `Some` with Opt at
// three instantiations: `Opt[u8]`, whose symbol the checker records, and
// `Opt[[2]u8]` and `Opt[Opt[[2]u8]]`, which have no symbol because `[2]u8`
// has no name. Each constructor must be built as the checker typed it for
// main to return 42.
func TestInterpretCheckedBuildsShorthandOfTheCheckedType(t *testing.T) {
	const src = `
Opt[T]: type = Some: T | None
Tray: type = Empty | Loaded
Slot: type = Empty | Taken | Some

named: (ok: Bool): Opt[u8] = ok ? .Some(u8(28)) | .None
unnamed: (x: u8): Opt[[2]u8] = .Some([2]u8{ x, x })
nested: (x: u8): Opt[Opt[[2]u8]] = .Some(.Some([2]u8{ x, x }))
tray: (): Tray = .Empty
slot: (): Slot = .Empty
taken: (): Slot = .Some

main: (): i32 {
  t: Tray = tray()
  s: Slot = slot()
  a: i32 = t == .Empty ? 1 | 0
  b: i32 = s == .Empty ? 1 | 0
  c: i32 = taken() == .Some ? 1 | 0
  d: i32 = unnamed(u8(10)) ? | .Some(items) => i32(items[1]) | .None => 0
  e: i32 = nested(u8(1)) ? | .Some(inner) => (inner ? | .Some(items) => i32(items[0]) | .None => 0) | .None => 0
  named(true) ? | .Some(v) => i32(v) + a + b + c + d + e | .None => 0
}
`
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("main() = %d, want 42", got)
	}
}
