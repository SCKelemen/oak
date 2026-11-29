package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
)

func TestE2EBorrowF3IndirectCallableRejectedAndNonBorrowAccepted(t *testing.T) {
	const ringPrelude = `Ring: type = struct { slots: [4]u8, n: u32 }
run[R]: (s: Span[Ring, R], v: []u8): View[u8, R] = view(&s[0].slots)
`
	rejected := []struct {
		name string
		src  string
		code string
	}{
		{
			name: "f03 launder through function parameter",
			src: ringPrelude + `
launder: (v: []u8, g: ([*]Ring, []u8) -> []u8): []u8 {
  local: [1]Ring = [1]Ring{ Ring { slots: [4]u8{ 41, 42, 43, 44 }, n: 0 } }
  g(span(&local), v)
}
main: (): i32 {
  data: [4]u8 = [4]u8{ 10, 20, 30, 40 }
  r: []u8 = launder(view(&data), run)
  i32(r[0])
}`,
			code: "OAK-B0113",
		},
		{
			name: "local view bound from indirect call",
			src: `Ring: type = struct { slots: [4]u8, n: u32 }
use_g: (v: []u8, g: ([*]Ring, []u8) -> []u8): u8 {
  local: [1]Ring = [1]Ring{ Ring { slots: [4]u8{ 41, 42, 43, 44 }, n: 0 } }
  r: []u8 = g(span(&local), v)
  local[0].slots[0] = u8(99)
  r[0]
}
main: (): i32 = 0`,
			code: "OAK-B0109",
		},
		{
			name: "local function variable returning view",
			src: `id: (v: []u8): []u8 = v
launder: (v: []u8): []u8 {
  g: ([]u8) -> []u8 = id
  g(v)
}
main: (): i32 = 0`,
			code: "OAK-B0113",
		},
		{
			name: "match payload shadowing top-level function",
			src: `Ring: type = struct { slots: [4]u8, n: u32 }
Wrap: type = Fn: ([*]Ring, []u8) -> []u8
id: (v: []u8): []u8 = v
launder: (v: []u8, w: Wrap): []u8 {
  local: [1]Ring = [1]Ring{ Ring { slots: [4]u8{ 41, 42, 43, 44 }, n: 0 } }
  w ? | .Fn(id) => id(span(&local), v)
}
main: (): i32 = 0`,
			code: "OAK-B0113",
		},
	}
	for _, tc := range rejected {
		t.Run("reject/"+tc.name, func(t *testing.T) {
			_, err := New().WithSource("f03.oak", tc.src).Check().Get()
			if err == nil || !strings.Contains(err.Error(), tc.code) {
				t.Fatalf("expected %s, got %v", tc.code, err)
			}
		})
	}

	positive := ringPrelude + `
sum_first: (v: []u8): u32 = len(v) == u32(0) ? u32(0) | u32(v[0])
apply_view: (v: []u8, f: ([]u8) -> u32): u32 = f(v)
add_one: (x: u8): u8 = x + u8(1)
pick_first: (buf: []u8, f: (u8) -> u8): []u8 {
  len(buf) == u32(0) ? buf | {
    _ = f(buf[0])
    subslice(buf, u32(0), u32(1))
  }
}
main: (): i32 {
  data: [4]u8 = [4]u8{ 10, 20, 30, 40 }
  rings: [1]Ring = [1]Ring{ Ring { slots: [4]u8{ 22, 0, 0, 0 }, n: 0 } }
  a: u32 = apply_view(view(&data), sum_first)
  b: []u8 = pick_first(view(&data), add_one)
  c: []u8 = run(span(&rings), view(&data))
  i32_bits_u32(a + u32(b[0]) + u32(c[0]))
}`
	code, abnormal := buildAndRun(t, "f03_positive", positive)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

func TestE2EBufferCustodyLoopAndConditional(t *testing.T) {
	const ffi = `malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")
`
	for _, tc := range []struct{ name, src string }{
		{
			name: "disown in loop",
			src: ffi + `main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      free(c.disown(b))
      i = i + u32(1)
    }
  }
  0
}`,
		},
		{
			name: "span then disown in loop",
			src: ffi + `main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  r: i32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      true ? {
        s: [*]u8 = span(&b)
        s[0] = u8(1)
        r = r + i32(s[0])
      }
      free(c.disown(b))
      i = i + u32(1)
    }
  }
  r
}`,
		},
	} {
		t.Run("reject/"+tc.name, func(t *testing.T) {
			_, err := New().WithSource("buf_bad.oak", tc.src).Check().Get()
			if err == nil || !strings.Contains(err.Error(), "OAK-B0111") {
				t.Fatalf("expected OAK-B0111, got %v", err)
			}
		})
	}

	positive := ffi + `
release: (flag: Bool): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    flag ? { free(c.disown(b)) } | { free(c.disown(b)) }
  }
  21
}
fresh_loop: (): i32 {
  i: u32 = 0
  acc: i32 = 0
  unsafe {
    while i < u32(2) {
      p: c.Ptr = malloc(c.Size(u32(64)))
      b: Buffer[u8] = c.own[u8](p, u32(64))
      acc = acc + 10
      i == u32(1) ? {
        acc = acc + 1
        free(c.disown(b))
        break
      } | {}
      free(c.disown(b))
      i = i + u32(1)
    }
  }
  acc
}
main: (): i32 = release(true) + fresh_loop()
`
	code, abnormal := buildAndRun(t, "buf_custody_ok", positive)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

func TestE2EExtentsSoundnessCheckedAndElided(t *testing.T) {
	checked := []struct {
		name       string
		ident      string
		src        string
		wantHelper string
		forbid     string
	}{
		{
			name:  "mutated length alias in loop",
			ident: "poke",
			src: `poke: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  t: u32 = 0
  while i < n {
    t = t + u32(v[i])
    i = i + u32(1)
    n = n + u32(1)
  }
  t
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  i32_bits_u32(poke(view(&a)))
}`,
			wantHelper: "oak_view_index_u8( ",
			forbid:     ".base[ ",
		},
		{
			name:  "while ok over Bool bound via length alias",
			ident: "poke",
			src: `poke: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  ok: Bool = i < n
  t: u32 = 0
  while ok {
    t = t + u32(v[i])
    i = i + u32(1)
    i == u32(8) ? { ok = false }
  }
  t
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  i32_bits_u32(poke(view(&a)))
}`,
			wantHelper: "oak_view_index_u8( ",
			forbid:     ".base[ ",
		},
		{
			name:  "conjunction mutates index on right",
			ident: "peek",
			src: `peek: (v: []u8): u8 {
  i: u32 = 0
  (i < len(v) && (true ? { i = u32(6); true } | false)) ? v[i] | u8(0)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  i32(peek(view(&a)))
}`,
			wantHelper: "oak_view_index_u8( ",
			forbid:     ".base[ ",
		},
		{
			name:  "conjunction overwrites Bool binding on left",
			ident: "peek",
			src: `peek: (v: []u8): u8 {
  i: u32 = 6
  ok: Bool = i < len(v)
  ((true ? { ok = true; true } | false) && ok) ? v[i] | u8(0)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  i32(peek(view(&a)))
}`,
			wantHelper: "oak_view_index_u8( ",
			forbid:     ".base[ ",
		},
		{
			name:  "global index mutated by call in non-block arm",
			ident: "main",
			src: `IDX: u32 = 0
spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))
bump: (): u32 {
  IDX = u32(6) + spin(u32(2))
  u32(0)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  IDX < u32(4) ? i32_bits_u32(bump() + u32(a[IDX])) | 0
}`,
			wantHelper: "oak_0index( ",
			forbid:     "a.v[ ",
		},
		{
			name:  "signed midpoint wraps to positive out-of-range index",
			ident: "peek",
			src: `peek: (lo: i8): u8 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  hi: i8 = i8(4)
  lo < hi ? {
    mid: i8 = lo + (hi - lo) / i8(2)
    mid >= i8(0) ? a[mid] | u8(0)
  } | u8(0)
}
main: (): i32 {
  i32(peek(i8(-128)))
}`,
			wantHelper: "oak_0index( ",
			forbid:     "a.v[ ",
		},
	}

	for _, tc := range checked {
		t.Run("checked/"+tc.name, func(t *testing.T) {
			output, err := New().WithSource("elision_checked.oak", tc.src).EmitC().Get()
			if err != nil {
				t.Fatalf("emit C failed: %v", err)
			}
			marker := "// @identifier: " + tc.ident + "\n"
			start := strings.Index(output, marker)
			if start < 0 {
				t.Fatalf("function %q marker not found in emitted C:\n%s", tc.ident, output)
			}
			rest := output[start+len(marker):]
			if end := strings.Index(rest, "\n}\n"); end >= 0 {
				rest = rest[:end+2]
			}
			if !strings.Contains(rest, tc.wantHelper) {
				t.Fatalf("expected checked helper %q in %s:\n%s", tc.wantHelper, tc.ident, rest)
			}
			if strings.Contains(rest, tc.forbid) {
				t.Fatalf("found unchecked access %q in %s:\n%s", tc.forbid, tc.ident, rest)
			}
			// Verify the checked program also traps out of bounds in the interpreter.
			model, err := New().WithSource("elision_checked.oak", tc.src).Check().Get()
			if err != nil {
				t.Fatalf("check failed: %v", err)
			}
			env := object.NewEnvironment()
			env.SetCheckedTypes(model.TypeChecker)
			evaluator.Eval(model.Tree.Root, env)
			mainFn, ok := env.Get("main")
			if !ok {
				t.Fatalf("main not loaded in interpreter")
			}
			res := evaluator.Apply(mainFn, nil)
			errObj, isErr := res.(*object.Error)
			if !isErr || !strings.Contains(errObj.Message, "out of bounds") {
				t.Fatalf("expected interpreter out-of-bounds trap, got %T (%v)", res, res)
			}
		})
	}

	// Positive controls: sound length alias, invariant Bool binding, binary
	// search, and non-negative signed midpoint still elide checks and run.
	positive := `
sum_alias: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  t: u32 = 0
  while i < n {
    t = t + u32(v[i])
    i = i + u32(1)
  }
  t
}
signed_mid: (lo: i32): u8 {
  a: [4]u8 = [4]u8{ 2, 10, 20, 32 }
  hi: i32 = 4
  lo >= 0 && lo < hi ? {
    mid: i32 = lo + (hi - lo) / 2
    mid >= 0 ? a[mid] | u8(0)
  } | u8(0)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 16 }
  i32_bits_u32(sum_alias(view(&a)) + u32(signed_mid(0)))
}`
	output, err := New().WithSource("elision_ok.oak", positive).EmitC().Get()
	if err != nil {
		t.Fatalf("emit C failed: %v", err)
	}
	if strings.Contains(output, "oak_view_index_u8( ") || strings.Contains(output, "oak_0index( ") {
		t.Fatalf("sound accesses remained checked:\n%s", output)
	}
	code, abnormal := buildAndRun(t, "elision_ok", positive)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}
