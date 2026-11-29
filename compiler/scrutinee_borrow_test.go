package compiler

import (
	"strings"
	"testing"
)

// Borrows carried by the value a match inspects (docs/spec/50-borrowing.md
// section 8c, increment 7). The result of a region-indexed call keeps its
// argument's owner borrowed while a match inspects it, and `try` is such a
// match around the rest of its block (docs/spec/10-syntax.md section 2d).
// Finding F5 of docs/notes/v1-review-2026-11/borrowing-ownership.md: both
// forms were accepted with the owner written while the view lived, and the
// compiled program read the write through the read-only view.

const scrutineeFrames = `Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
FrameError: type = | Short | Bad
Res[T, E]: type = Good: T | Fail: E
parse[R]: (src: View[u8, R]): Res[Frame[R], FrameError] = len(src) < u32(2) ? { .Fail(.Short) } | { .Good(Frame { kind: u32(src[0]), payload: subslice(src, u32(1), len(src) - u32(1)) }) }
`

// `try` reads the propagation pair from the return type as spelled, so a
// local Result serves without the library.
const scrutineeTryFrames = `Result[T, E]: type = Ok: T | Err: E
Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
FrameError: type = | Short | Bad
parse[R]: (src: View[u8, R]): Result[Frame[R], FrameError] = len(src) < u32(2) ? { .Err(.Short) } | { .Ok(Frame { kind: u32(src[0]), payload: subslice(src, u32(1), len(src) - u32(1)) }) }
`

const scrutineeTails = `Res[T, E]: type = Good: T | Fail: E
Tail[R]: type = struct { rest: Span[u8, R] }
FrameError: type = | Short | Bad
tail[R]: (buf: Span[u8, R]): Res[Tail[R], FrameError] = len(buf) < u32(2) ? { .Fail(.Short) } | { .Good(Tail { rest: subslice(buf, u32(1), len(buf) - u32(1)) }) }
`

const scrutineeTryMain = `main: (): i32 {
  delta() ? | .Ok(n) => i32_bits_u32(n) | .Err(e) => 0
}
`

// The reviewer's two programs, as written (probes p35.oak and p41b.oak).
// Each returned 97 when it was accepted: the view read the 99 the owner
// was given.
const scrutineeProbeMatch = scrutineeFrames + `
main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  parse(view(&data)) ? | .Good(f) => {
    before: u8 = f.payload[0]
    s: [*]u8 = span(&data)
    s[1] = 99
    i32(f.payload[0]) - i32(before)
  } | .Fail(e) => 0
}
`

const scrutineeProbeTry = `import(std)
Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
FrameError: type = | Short | Bad
parse[R]: (src: View[u8, R]): Result[Frame[R], FrameError] = len(src) < u32(2) ? { .Err(.Short) } | { .Ok(Frame { kind: u32(src[0]), payload: subslice(src, u32(1), len(src) - u32(1)) }) }
delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  f: Frame = try parse(view(&data))
  before: u8 = f.payload[0]
  data[1] = 99
  .Ok(u32(f.payload[0]) - u32(before))
}
main: (): i32 {
  delta() ? | .Ok(n) => i32_bits_u32(n) | .Err(e) => 0
}
`

func TestScrutineeBorrowIsLiveInTheArms(t *testing.T) {
	for _, tc := range []struct{ name, source, want string }{
		{"review probe: span of the owner in the arm", scrutineeProbeMatch, "OAK-B0105"},
		{"review probe: owner written after try", scrutineeProbeTry, "OAK-B0103"},
		{"span of the owner after try", scrutineeTryFrames + `delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  f: Frame = try parse(view(&data))
  s: [*]u8 = span(&data)
  s[1] = 99
  .Ok(u32(f.payload[0]))
}
` + scrutineeTryMain, "OAK-B0105"},
		{"try in a tail arm", scrutineeTryFrames + `delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  data[0] == u8(1) ? {
    f: Frame = try parse(view(&data))
    data[1] = 99
    .Ok(u32(f.payload[0]))
  } | {
    .Ok(u32(0))
  }
}
` + scrutineeTryMain, "OAK-B0103"},
		{"second try over the first payload", scrutineeTryFrames + `delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  f: Frame = try parse(view(&data))
  g: Frame = try parse(f.payload)
  data[2] = 99
  .Ok(u32(g.payload[0]))
}
` + scrutineeTryMain, "OAK-B0103"},
		{"discarded try still holds its operand", scrutineeTryFrames + `delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  _ = try parse(view(&data))
  data[1] = 99
  .Ok(u32(data[1]))
}
` + scrutineeTryMain, "OAK-B0103"},
		{"nested match over the payload", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  parse(view(&data)) ? | .Good(f) => (parse(f.payload) ? | .Good(g) => {
    before: u8 = g.payload[0]
    data[2] = 99
    i32(g.payload[0]) - i32(before)
  } | .Fail(e) => 0) | .Fail(e) => 0
}
`, "OAK-B0103"},
		{"catch-all binder", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  parse(view(&data)) ? | whole => {
    data[1] = 99
    whole ? | .Good(f) => i32(f.payload[0]) | .Fail(e) => 0
  }
}
`, "OAK-B0103"},
		// `_` in a pattern is a binding like any other: the arm reads it.
		{"payload bound to an underscore", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  parse(view(&data)) ? | .Good(_) => {
    before: u8 = _.payload[0]
    data[1] = 99
    i32(_.payload[0]) - i32(before)
  } | .Fail(e) => 0
}
`, "OAK-B0103"},
		{"payload bound in a while condition", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  seen: i32 = 0
  rounds: u32 = 0
  while (parse(view(&data)) ? | .Good(f) => {
    before: u8 = f.payload[0]
    data[1] = 99
    seen = i32(f.payload[0]) - i32(before)
    rounds < u32(1)
  } | .Fail(e) => false) {
    rounds = rounds + u32(1)
  }
  seen
}
`, "OAK-B0103"},
		{"match as an operand", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  n: i32 = 0 + (parse(view(&data)) ? | .Good(f) => {
    before: u8 = f.payload[0]
    data[1] = 99
    i32(f.payload[0]) - i32(before)
  } | .Fail(e) => 0)
  n
}
`, "OAK-B0103"},
		{"view of the owner beside a payload span", scrutineeTails + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  tail(span(&data)) ? | .Good(t) => {
    v: []u8 = view(&data)
    before: u8 = v[1]
    t.rest[0] = 99
    i32(v[1]) - i32(before)
  } | .Fail(e) => 0
}
`, "OAK-B0104"},
		{"span argument used beside the payload it lent", scrutineeTails + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  s: [*]u8 = span(&data)
  tail(s) ? | .Good(t) => {
    s[1] = 7
    t.rest[0] = 99
    i32(s[1])
  } | .Fail(e) => 0
}
`, "OAK-B0107"},
		{"conditional whose arms are calls returning borrows", scrutineeFrames + `pick: (flag: Bool): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  (flag ? parse(view(&a)) | parse(view(&b))) ? | .Good(f) => {
    before: u8 = f.payload[0]
    a[1] = 99
    i32(f.payload[0]) - i32(before)
  } | .Fail(e) => 0
}
main: (): i32 { pick(true) }
`, "OAK-B0109"},
		{"block arms ending in the call", scrutineeFrames + `main: (): i32 {
  flag: Bool = true
  (flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
    parse(view(&a))
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    parse(view(&b))
  }) ? | .Good(f) => i32(f.payload[0]) | .Fail(e) => 0
}
`, "OAK-B0109"},
		{"variant literal", `Got: type = Hit: []u8 | Miss
main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  Got.Hit(view(&data)) ? | .Hit(v) => {
    before: u8 = v[1]
    data[1] = 99
    i32(v[1]) - i32(before)
  } | .Miss => 0
}
`, "OAK-B0109"},
		// The callee's spelling does not matter: uniform call syntax, a
		// generic instance, an operator definition, a derived decoder.
		{"uniform call syntax", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  view(&data).parse() ? | .Good(f) => {
    before: u8 = f.payload[0]
    data[1] = 99
    i32(f.payload[0]) - i32(before)
  } | .Fail(e) => 0
}
`, "OAK-B0103"},
		{"generic region function", `Res[T, E]: type = Good: T | Fail: E
FrameError: type = | Short | Bad
Tagged[T, R]: type = struct { tag: T, payload: View[u8, R] }
tagged[T, R]: (tag: T, src: View[u8, R]): Res[Tagged[T, R], FrameError] = len(src) < u32(2) ? { .Fail(.Short) } | { .Good(Tagged { tag: tag, payload: src }) }
main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  tagged(u32(7), view(&data)) ? | .Good(f) => {
    before: u8 = f.payload[1]
    data[1] = 99
    i32(f.payload[1]) - i32(before)
  } | .Fail(e) => 0
}
`, "OAK-B0103"},
		{"operator definition", `Cursor[R]: type = struct { data: View[u8, R], pos: u32 }
open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: u32(0) }
operator(+) advance[R]: (c: Cursor[R], n: u32): Cursor[R] = Cursor { data: c.data, pos: c.pos + n }
main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  (open(view(&data)) + u32(1)) ? | d => {
    before: u8 = d.data[1]
    data[1] = 99
    i32(d.data[1]) - i32(before)
  }
}
`, "OAK-B0103"},
		{"derived decoder with a view field", `import(std)
Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
main: (): i32 {
  input: [4]u8 = [4]u8{ 123, 125, 32, 32 }
  decode[Frame, Json](view(&input)) ? | .Ok(f) => {
    input[0] = 9
    i32(f.payload[0])
  } | .Err(e) => 0
}
`, "OAK-B0103"},
		// With a Buffer owner the same shape freed the memory under the view.
		{"buffer handed back in the arm", scrutineeFrames + `malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")
main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  r: i32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    r = parse(view(&b)) ? | .Good(f) => {
      free(c.disown(b))
      i32(f.payload[0])
    } | .Fail(e) => 0
  }
  r
}
`, `buffer "b" cannot be handed back while borrow "f.payload" is live`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("scrutinee.oak", tc.source).Check().Get()
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected %s, got %v", tc.want, err)
			}
			if strings.Contains(err.Error(), "$scrutinee") {
				t.Errorf("diagnostic exposed the temporary's private name: %v", err)
			}
		})
	}
}

// `try` propagates only from a block whose value is the function's result,
// so an operand position never reaches the borrow checker.
func TestTryInAnOperandIsRefusedBeforeBorrowChecking(t *testing.T) {
	const source = scrutineeTryFrames + `kind[R]: (f: Frame[R]): u32 = f.kind
delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  k: u32 = kind(try parse(view(&data)))
  data[1] = 99
  .Ok(k)
}
` + scrutineeTryMain
	_, err := New().WithSource("scrutinee.oak", source).Check().Get()
	if err == nil || !strings.Contains(err.Error(), CodeTryShape) {
		t.Fatalf("expected %s, got %v", CodeTryShape, err)
	}
}

// The accepted variants: the same programs without the conflicting write,
// or with it after the match has ended. The borrow checker is in the
// trusted base of every extraction, so each is executed in emitted C and
// in the interpreter and the two must agree.
func TestE2EScrutineeBorrowEndsWithTheMatch(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         int
	}{
		{"match without the write", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 40, 3, 4 }
  parse(view(&data)) ? | .Good(f) => {
    before: u8 = f.payload[0]
    i32(f.payload[0]) + i32(before) - 38
  } | .Fail(e) => 0
}
`, 42},
		{"owner written after the match", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  n: i32 = parse(view(&data)) ? | .Good(f) => i32(f.payload[0]) | .Fail(e) => 0
  data[1] = 40
  n + i32(data[1])
}
`, 42},
		{"try without the write", scrutineeTryFrames + `delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 21, 3, 4 }
  f: Frame = try parse(view(&data))
  before: u8 = f.payload[0]
  .Ok(u32(f.payload[0]) + u32(before))
}
` + scrutineeTryMain, 42},
		{"owner written after the function that tried returns", scrutineeTryFrames + `head: (src: []u8): Result[u8, FrameError] {
  f: Frame = try parse(src)
  .Ok(f.payload[0])
}
delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  before: u8 = try head(view(&data))
  data[1] = 40
  after: u8 = try head(view(&data))
  .Ok(u32(before) + u32(after))
}
` + scrutineeTryMain, 42},
		{"nested match over the payload", scrutineeFrames + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 42, 4 }
  parse(view(&data)) ? | .Good(f) => (parse(f.payload) ? | .Good(g) => i32(g.payload[0]) | .Fail(e) => 0) | .Fail(e) => 0
}
`, 42},
		{"payload passed on and rebound in the arm", scrutineeFrames + `first: (v: []u8): u8 = v[0]
main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 20, 22, 4 }
  parse(view(&data)) ? | .Good(f) => {
    rest: []u8 = subslice(f.payload, u32(1), u32(2))
    i32(first(f.payload)) + i32(rest[0])
  } | .Fail(e) => 0
}
`, 42},
		{"payload span written, owner read after the match", scrutineeTails + `main: (): i32 {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  n: i32 = tail(span(&data)) ? | .Good(t) => {
    t.rest[0] = 40
    i32(t.rest[1])
  } | .Fail(e) => 0
  n + i32(data[1]) - 1
}
`, 42},
	} {
		t.Run(tc.name, func(t *testing.T) {
			compiled, abnormal := buildAndRun(t, "scrutinee", tc.source)
			if abnormal {
				t.Fatalf("compiled program ended abnormally")
			}
			interpreted := interpretChecked(t, tc.source)
			if int64(compiled) != interpreted || compiled != tc.want {
				t.Fatalf("compiled exit %d, interpreted %d, want %d", compiled, interpreted, tc.want)
			}
		})
	}
}
