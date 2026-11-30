package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/discipline"
)

// End-to-end soundness tests for discipline (F10, F11, F12) and effect body
// contracts (F9) from docs/notes/v1-review-2026-11/effects-discipline-memory.md.

func strictMustReject(t *testing.T, name, src, wantCode string) string {
	t.Helper()
	_, err := New().WithProfile("strict").WithSource(name+".oak", src).Check().Get()
	if err == nil {
		t.Fatalf("%s: strict check succeeded; want %s", name, wantCode)
	}
	if !strings.Contains(err.Error(), wantCode) {
		t.Fatalf("%s: want %s, got: %v", name, wantCode, err)
	}
	return err.Error()
}

// F10: --profile strict must reject every loop that can wrap, miss its
// advance, mutate its counter/bound indirectly, or read a mutable global
// across a call.
func TestE2EDisciplineF10RejectsNonTerminatingLoops(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "l02_inclusive_u8_max",
			src: `main: (): i32 {
  i: u8 = u8(0)
  while i <= u8(255) {
    i = i + u8(1)
  }
  i32(0)
}
`,
		},
		{
			name: "l03_u8_step_wrap",
			src: `main: (): i32 {
  i: u8 = u8(0)
  while i < u8(255) {
    i = i + u8(2)
  }
  i32(0)
}
`,
		},
		{
			name: "l12_inclusive_i8_max",
			src: `main: (): i32 {
  i: i8 = i8(0)
  while i <= i8(127) {
    i = i + i8(1)
  }
  i32(0)
}
`,
		},
		{
			name: "l13_variable_inclusive_step2",
			src: `spin: (n: u32): u32 {
  i: u32 = u32(0)
  while i <= n {
    i = i + u32(2)
  }
  i
}
main: (): i32 = i32_bits_u32(spin(u32(4)))
`,
		},
		{
			name: "variable_inclusive_step1",
			src: `spin: (n: u32): u32 {
  i: u32 = u32(0)
  while i <= n {
    i = i + u32(1)
  }
  i
}
main: (): i32 = i32_bits_u32(spin(u32(4)))
`,
		},
		{
			name: "variable_strict_step2_wrap",
			src: `spin: (n: u32): u32 {
  i: u32 = u32(0)
  while i < n {
    i = i + u32(2)
  }
  i
}
main: (): i32 = i32_bits_u32(spin(u32(4)))
`,
		},
		{
			name: "l06_advance_in_inner_loop",
			src: `spin: (n: u32): u32 {
  i: u32 = u32(0)
  while i < n {
    j: u32 = u32(0)
    while j < u32(0) {
      i = i + u32(1)
      j = j + u32(1)
    }
  }
  i
}
main: (): i32 = i32_bits_u32(spin(u32(4)))
`,
		},
		{
			name: "advance_in_conditional_branch",
			src: `spin: (n: u32, flag: Bool): u32 {
  i: u32 = u32(0)
  while i < n {
    flag ? { i = i + u32(1) } | { }
  }
  i
}
main: (): i32 = i32_bits_u32(spin(u32(4), false))
`,
		},
		{
			name: "counter_reset_in_branch",
			src: `spin: (flag: Bool): u32 {
  i: u32 = u32(0)
  while i < u32(10) {
    flag ? { i = u32(0) } | { }
    i = i + u32(1)
  }
  i
}
main: (): i32 = i32_bits_u32(spin(true))
`,
		},
		{
			name: "l05b_global_counter_reset_by_callee",
			src: `I: u32 = u32(0)
reset: (): () {
  I = u32(0)
}
main: (): i32 {
  I = u32(0)
  while I < u32(10) {
    reset()
    I = I + u32(1)
  }
  i32(0)
}
`,
		},
		{
			name: "l04b_global_bound_raised_by_callee",
			src: `LIMIT: u32 = u32(4)
bump: (): () {
  LIMIT = LIMIT + u32(1)
}
main: (): i32 {
  i: u32 = u32(0)
  while i < LIMIT {
    bump()
    i = i + u32(1)
  }
  i32(0)
}
`,
		},
		{
			name: "not_equal_step2",
			src: `spin: (n: u32): u32 {
  i: u32 = u32(0)
  while i != n {
    i = i + u32(2)
  }
  i
}
main: (): i32 = i32_bits_u32(spin(u32(3)))
`,
		},
		{
			name: "wrong_step_direction",
			src: `spin: (n: u32): u32 {
  i: u32 = n
  while i > u32(0) {
    i = i + u32(1)
  }
  i
}
main: (): i32 = i32_bits_u32(spin(u32(3)))
`,
		},
		{
			name: "counter_aliased_through_span",
			src: `reset: (p: [*]u32): () { p[0] = u32(0) }
main: (): i32 {
  i: [1]u32 = [u32(0)]
  while i[0] < u32(4) {
    reset(span(&i))
    i[0] = i[0] + u32(1)
  }
  i32(0)
}
`,
		},
		{
			name: "bound_aliased_through_span",
			src: `raise: (p: [*]u32): () { p[0] = p[0] + u32(1) }
main: (): i32 {
  n: [1]u32 = [u32(4)]
  i: u32 = u32(0)
  while i < n[0] {
    raise(span(&n))
    i = i + u32(1)
  }
  i32(0)
}
`,
		},
		{
			name: "inferred_u8_inclusive_max",
			src: `main: (): i32 {
  i := u8(0)
  while i <= u8(255) {
    i = i + u8(1)
  }
  i32(0)
}
`,
		},
	}

	for _, tt := range cases {
		t.Run(tt.name, func(t *testing.T) {
			strictMustReject(t, tt.name, tt.src, string(discipline.CodeUnboundedLoop))
		})
	}
}

// F11: --profile strict must examine loops in every expression position.
func TestE2EDisciplineF11RejectsLoopsInExpressionPositions(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "l10_loop_in_literal_arg",
			src: `apply: (f: (u32) -> u32, x: u32): u32 = f(x)
main: (): i32 {
  i32_bits_u32(apply(fn(x: u32): u32 {
    k: u32 = x
    while true { k = k + u32(1) }
    k
  }, u32(1)))
}
`,
		},
		{
			name: "l15_loop_in_conditional_call_arg",
			src: `id: (x: u32): u32 = x
main: (): i32 {
  i32_bits_u32(id(true ? { while true { }; u32(1) } | u32(0)))
}
`,
		},
		{
			name: "l16_loop_in_record_field",
			src: `S: type = struct { x: u32 }
main: (): i32 {
  s: S = S { x: true ? { while true { }; u32(1) } | u32(0) }
  i32_bits_u32(s.x)
}
`,
		},
		{
			name: "loop_in_match_scrutinee",
			src: `main: (): i32 {
  (true ? { while true { }; true } | false) ? i32(1) | i32(0)
}
`,
		},
		{
			name: "loop_in_variant_payload",
			src: `Box: type = Full: u32 | Empty
main: (): i32 {
  b: Box = Box.Full(true ? { while true { }; u32(1) } | u32(0))
  b ? | .Full(v) => i32_bits_u32(v) | .Empty => i32(0)
}
`,
		},
		{
			name: "loop_in_array_literal",
			src: `main: (): i32 {
  xs: [1]u32 = [true ? { while true { }; u32(1) } | u32(0)]
  i32_bits_u32(xs[0])
}
`,
		},
		{
			name: "loop_in_var_initializer",
			src: `main: (): i32 {
  x: u32 = (true ? { while true { }; u32(1) } | u32(0))
  i32_bits_u32(x)
}
`,
		},
	}

	for _, tt := range cases {
		t.Run(tt.name, func(t *testing.T) {
			strictMustReject(t, tt.name, tt.src, string(discipline.CodeUnboundedLoop))
		})
	}
}

// F12: stack recursion through variant payloads, methods, function literals,
// and function values (parameters, locals, record fields, variant payloads,
// globals) must be rejected.
func TestE2EDisciplineF12RejectsIndirectAndHiddenRecursion(t *testing.T) {
	stackCases := []struct {
		name string
		src  string
	}{
		{
			name: "r03_variant_payload_recursion",
			src: `Box: type = Full: u32 | Empty
open: (b: Box): u32 = b ?
  | .Full(v) => v
  | .Empty => u32(0)
rec: (n: u32): Box = n == u32(0) ? Box.Empty | Box.Full(open(rec(n - u32(1))) + u32(1))
main: (): i32 = i32_bits_u32(open(rec(u32(5))) & u32(0))
`,
		},
		{
			name: "r02_indirect_through_param",
			src: `apply: (f: (u32) -> u32, x: u32): u32 = f(x)
rec: (n: u32): u32 = n == u32(0) ? u32(0) | apply(rec, n - u32(1))
main: (): i32 = i32_bits_u32(rec(u32(5)))
`,
		},
		{
			name: "indirect_through_local",
			src: `rec: (n: u32): u32 {
  f := rec
  n == u32(0) ? u32(0) | f(n - u32(1))
}
main: (): i32 = i32_bits_u32(rec(u32(5)))
`,
		},
		{
			name: "indirect_through_record_field",
			src: `Step: type = struct { run: (u32) -> u32 }
exec: (s: Step, n: u32): u32 {
  f := s.run
  f(n)
}
rec: (n: u32): u32 = n == u32(0) ? u32(0) | exec(Step { run: rec }, n - u32(1))
main: (): i32 = i32_bits_u32(rec(u32(5)))
`,
		},
		{
			name: "indirect_through_variant_payload",
			src: `Holder: type = Has: ((u32) -> u32) | Nope
call_h: (h: Holder, n: u32): u32 = h ?
  | .Has(f) => f(n)
  | .Nope => u32(0)
rec: (n: u32): u32 = n == u32(0) ? u32(0) | call_h(Holder.Has(rec), n - u32(1))
main: (): i32 = i32_bits_u32(rec(u32(5)))
`,
		},
		{
			name: "r04_method_stack_recursion",
			src: `Dev: type = A | B
fn (d: Dev) loop(n: u32): u32 = n == u32(0) ? u32(0) | u32(1) + d.loop(n - u32(1))
main: (): i32 = i32_bits_u32(Dev.A.loop(u32(5)))
`,
		},
		{
			name: "mutual_method_recursion",
			src: `A: type = One | Two
B: type = One | Two
fn (a: A) m(n: u32): u32 = n == u32(0) ? u32(0) | u32(1) + B.One.m(n - u32(1))
fn (b: B) m(n: u32): u32 = n == u32(0) ? u32(0) | u32(1) + A.One.m(n - u32(1))
main: (): i32 = i32_bits_u32(A.One.m(u32(5)))
`,
		},
		{
			name: "r05_invoked_literal_recursion",
			src: `rec: (n: u32): u32 = n == u32(0) ? u32(0) | (fn(x: u32): u32 = rec(x))(n - u32(1))
main: (): i32 = i32_bits_u32(rec(u32(5)))
`,
		},
		{
			name: "passed_literal_recursion",
			src: `apply: (f: (u32) -> u32, x: u32): u32 = f(x)
rec: (n: u32): u32 = n == u32(0) ? u32(0) | apply(fn(x: u32): u32 = rec(x), n - u32(1))
main: (): i32 = i32_bits_u32(rec(u32(5)))
`,
		},
	}

	for _, tt := range stackCases {
		t.Run(tt.name, func(t *testing.T) {
			strictMustReject(t, tt.name, tt.src, string(discipline.CodeStackRecursion))
		})
	}

	t.Run("r04_method_tail_recursion_rejected_in_strict", func(t *testing.T) {
		src := `Dev: type = A | B
fn (d: Dev) loop(n: u32): u32 = n == u32(0) ? u32(0) | d.loop(n - u32(1))
main: (): i32 = i32_bits_u32(Dev.A.loop(u32(5)))
`
		strictMustReject(t, "method_tail", src, string(discipline.CodeTailRecursionObligation))
	})
}

// Positive strict-profile checks: valid tight bounded loops, acyclic
// higher-order calls, and acyclic methods continue to build and run cleanly.
func TestE2EDisciplineStrictAcceptsSoundPrograms(t *testing.T) {
	src := `
LIMIT: u32 = u32(6)

Dev: type = Uart | Null
inc: (x: u32): u32 = x + u32(1)
apply: (f: (u32) -> u32, x: u32): u32 = f(x)
fn (d: Dev) bump(x: u32): u32 = apply(inc, x)

sum_tight: (n: u32): u32 {
  acc: u32 = u32(0)
  i: u32 = u32(0)
  while i < n {
    acc = acc + u32(1)
    i = i + u32(1)
  }
  j: u8 = u8(0)
  while j <= u8(10) {
    j = j + u8(2)
  }
  k: u32 = u32(0)
  while k < LIMIT {
    acc = Dev.Uart.bump(acc)
    k = k + u32(1)
  }
  acc + u32(j)
}

main: (): i32 {
  // sum_tight(24): 24 + 6 = 30, j ends at 12 => 42.
  i32_bits_u32(sum_tight(u32(24)))
}
`
	code, abnormal := buildAndRunStrict(t, "discipline_sound_valid", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
}

// F9: an `effects { ... }` clause on a function with an Oak body is checked
// as an upper bound against every effect reachable from the body.
func TestE2EEffectsF9BodyDeclaredEffectsAreChecked(t *testing.T) {
	const prelude = `sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")
ext_unknown: (ch: c.Int): c.Int = c.extern("putchar")
pure: (ch: c.Int): c.Int = ch
`
	for _, tt := range []struct {
		name string
		body string
		code string
		want string
	}{
		{
			name: "p90_empty_effects_calls_effectful_extern",
			body: `quiet: (ch: c.Int): c.Int effects { } = sys(ch)
main: (): i32 = i32(quiet(c.Int(33)))
`,
			code: CodeEffectBody,
			want: "quiet declares effects { }, but reaches Os.Syscall, which sys performs: quiet -> sys",
		},
		{
			name: "transitive_effect_outside_declared_clause",
			body: `mid: (ch: c.Int): c.Int = sys(ch)
alloc_only: (ch: c.Int): c.Int effects { Memory.Allocate } = mid(ch)
main: (): i32 = i32(alloc_only(c.Int(33)))
`,
			code: CodeEffectBody,
			want: "alloc_only declares effects { Memory.Allocate }, but reaches Os.Syscall, which sys performs: alloc_only -> mid -> sys",
		},
		{
			name: "rowed_callback_exceeds_declared_effects",
			body: `run: (f: (c.Int) -> c.Int effects { Os.Syscall }, ch: c.Int): c.Int effects { } = f(ch)
main: (): i32 = i32(run(sys, c.Int(33)))
`,
			code: CodeEffectBody,
			want: "run declares effects { }, but reaches Os.Syscall, which run may perform through the function value f: run",
		},
		{
			name: "unrowed_callback_unknown_under_declared_effects",
			body: `run: (f: (c.Int) -> c.Int, ch: c.Int): c.Int effects { } = f(ch)
main: (): i32 = i32(run(pure, c.Int(33)))
`,
			code: CodeEffectUnknown,
			want: "run declares effects { }, but the compiler cannot know the effects of a call through the function value f (run)",
		},
		{
			name: "undeclared_extern_unknown_under_declared_effects",
			body: `quiet: (ch: c.Int): c.Int effects { } = ext_unknown(ch)
main: (): i32 = i32(quiet(c.Int(33)))
`,
			code: CodeEffectUnknown,
			want: "quiet declares effects { }, but the compiler cannot know the effects of an extern ext_unknown (quiet -> ext_unknown)",
		},
		{
			name: "method_body_exceeds_declared_effects",
			body: `Dev: type = Uart | Null
fn (d: Dev) quiet(ch: c.Int): c.Int effects { } = sys(ch)
main: (): i32 = i32(Dev.Uart.quiet(c.Int(33)))
`,
			code: CodeEffectBody,
			want: "Dev::quiet declares effects { }, but reaches Os.Syscall, which sys performs: Dev::quiet -> sys",
		},
		{
			name: "generic_body_exceeds_declared_effects",
			body: `gquiet[T]: (x: T, ch: c.Int): c.Int effects { } = sys(ch)
main: (): i32 = i32(gquiet(u32(1), c.Int(33)))
`,
			code: CodeEffectBody,
			want: "gquiet[u32] declares effects { }, but reaches Os.Syscall, which sys performs: gquiet[u32] -> sys",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			msg := checkError(t, tt.name, prelude+tt.body, tt.code)
			if !strings.Contains(msg, tt.want) {
				t.Fatalf("want %q in diagnostic:\n%s", tt.want, msg)
			}
		})
	}

	// Positive cases: declared upper bound covers every reachable effect.
	valid := prelude + `
wrapper: (ch: c.Int): c.Int effects { Os.Syscall } = sys(ch)
superset: (ch: c.Int): c.Int effects { Os.Syscall, Memory.Allocate } = wrapper(ch)
pure_fn: (x: u32): u32 effects { } = x + u32(1)
rowed_ok: (f: (u32) -> u32 effects { }, x: u32): u32 effects { } = f(x)
main: (): i32 = i32_bits_u32(rowed_ok(pure_fn, u32(41)))
`
	code, abnormal := buildAndRun(t, "effects_f9_valid", valid)
	if abnormal || code != 42 {
		t.Fatalf("valid declared effects program: exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
}
