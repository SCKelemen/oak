package compiler

import (
	"context"
	"os"
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

func runWithSanitizers(t *testing.T, name, src string, ccFlags ...string) (exitCode int, abnormal bool) {
	t.Helper()
	sanitizers, err := toolchain.ParseSanitizers("address,undefined")
	if err != nil {
		t.Fatalf("ParseSanitizers: %v", err)
	}
	if err := sanitizers.Check(target.Host()); err != nil {
		t.Skipf("sanitizers unavailable on host: %v", err)
	}
	flags := append([]string{"-g"}, sanitizers.CompileFlags(target.Host())...)
	flags = append(flags, ccFlags...)
	binPath := buildE2EBinary(t, name, New().WithSource(name+".oak", src), flags...)

	ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
	defer cancel()
	run := exec.CommandContext(ctx, binPath)
	run.Env = sanitizers.Environment(target.Host(), os.Environ())
	var stderr strings.Builder
	run.Stderr = &stderr
	err = run.Run()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("sanitizer run %s timed out", name)
	}
	for _, line := range strings.Split(stderr.String(), "\n") {
		if runtime, reported := toolchain.ReportedBy(line); reported {
			t.Fatalf("%s sanitizer error:\n%s", runtime, stderr.String())
		}
	}
	if err == nil {
		return 0, false
	}
	if exitErr, ok := err.(*exec.ExitError); ok {
		if exitErr.ExitCode() >= 0 {
			return exitErr.ExitCode(), false
		}
		return -1, true
	}
	t.Fatalf("failed to run %s: %v", name, err)
	return 0, false
}

// TestE2ETailRecF5AllOptLevelsAndSanitizers verifies the optimizer F5 / effects
// F13 reproducer across --opt 0, 1, 2, 3 and under ASan+UBSan (-O0 with
// -fno-optimize-sibling-calls), plus interpreter agreement on a smaller count.
func TestE2ETailRecF5AllOptLevelsAndSanitizers(t *testing.T) {
	const deepSrc = `
count: (n: u32, acc: u32): u32 = n == u32(0) ? acc | count(n - u32(1), acc + u32(1))
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`
	const smallSrc = `
count: (n: u32, acc: u32): u32 = n == u32(0) ? acc | count(n - u32(1), acc + u32(1))
main: (): u32 { count(u32(200), u32(0)) & u32(127) }
`
	// Verify no OAK-D0102 obligation is recorded and C lowers to a loop.
	cSrc, err := New().WithSource("f5.oak", deepSrc).WithProfile("strict").EmitC().Get()
	if err != nil {
		t.Fatalf("strict EmitC failed: %v", err)
	}
	if !strings.Contains(cSrc, "while (1)") || strings.Contains(cSrc, "return oak_count(") {
		t.Fatalf("expected direct self-tail loop lowering in C:\n%s", cSrc)
	}

	for _, opt := range []string{"-O0", "-O1", "-O2", "-O3"} {
		t.Run("cc_"+opt, func(t *testing.T) {
			_, code, abnormal := buildAndRunOutput(t, "f5_"+opt[1:], deepSrc, opt)
			if abnormal || code != 64 {
				t.Fatalf("%s: exit = (%d, abnormal=%v), want 64", opt, code, abnormal)
			}
		})
	}

	t.Run("asan_ubsan_O0", func(t *testing.T) {
		code, abnormal := runWithSanitizers(t, "f5_san", deepSrc, "-O0")
		if abnormal || code != 64 {
			t.Fatalf("asan+ubsan -O0: exit = (%d, abnormal=%v), want 64", code, abnormal)
		}
	})

	t.Run("interpreter_agrees", func(t *testing.T) {
		got := interpretChecked(t, smallSrc)
		if got != 72 {
			t.Fatalf("interpreter got %d, want 72", got)
		}
		_, code, abnormal := buildAndRunOutput(t, "f5_small", smallSrc, "-O0")
		if abnormal || int64(code) != got {
			t.Fatalf("compiled -O0 exit=(%d, abnormal=%v), interpreter=%d", code, abnormal, got)
		}
	})
}

// TestE2ETailRecGeneralShapes verifies guaranteed direct self-tail-call
// elimination at -O0, -O2, under ASan+UBSan, and in agreement with the
// interpreter across every supported Oak function/control-flow shape.
func TestE2ETailRecGeneralShapes(t *testing.T) {
	cases := []struct {
		name     string
		deepSrc  string
		smallSrc string
		wantDeep int
	}{
		{
			name: "bool_match_underscore",
			deepSrc: `
count: (n: u32, acc: u32): u32 = n == u32(0) ? | true => acc | _ => count(n - u32(1), acc + u32(1))
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
count: (n: u32, acc: u32): u32 = n == u32(0) ? | true => acc | _ => count(n - u32(1), acc + u32(1))
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "bool_match_named_catchall",
			deepSrc: `
count: (n: u32, acc: u32): u32 = n == u32(0) ? | true => acc | rem => count(n - u32(1), acc + u32(1))
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
count: (n: u32, acc: u32): u32 = n == u32(0) ? | true => acc | rem => count(n - u32(1), acc + u32(1))
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "block_body_with_locals",
			deepSrc: `
count: (n: u32, acc: u32): u32 {
  next: u32 = n - u32(1)
  n == u32(0) ? acc | count(next, acc + u32(1))
}
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
count: (n: u32, acc: u32): u32 {
  next: u32 = n - u32(1)
  n == u32(0) ? acc | count(next, acc + u32(1))
}
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "early_return_base_case",
			deepSrc: `
count: (n: u32, acc: u32): u32 {
  n == u32(0) ? { return acc }
  count(n - u32(1), acc + u32(1))
}
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
count: (n: u32, acc: u32): u32 {
  n == u32(0) ? { return acc }
  count(n - u32(1), acc + u32(1))
}
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "early_return_tail_call",
			deepSrc: `
count: (n: u32, acc: u32): u32 {
  n > u32(0) ? { return count(n - u32(1), acc + u32(1)) }
  acc
}
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
count: (n: u32, acc: u32): u32 {
  n > u32(0) ? { return count(n - u32(1), acc + u32(1)) }
  acc
}
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "nonident_scalar_scrutinee",
			deepSrc: `
count: (n: u32, acc: u32): u32 = (n & u32(1)) ?
  | 0 => { n == u32(0) ? acc | count(n - u32(1), acc + u32(1)) }
  | _ => count(n - u32(1), acc + u32(1))
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
count: (n: u32, acc: u32): u32 = (n & u32(1)) ?
  | 0 => { n == u32(0) ? acc | count(n - u32(1), acc + u32(1)) }
  | _ => count(n - u32(1), acc + u32(1))
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "nonident_adt_call_scrutinee",
			deepSrc: `
Step: type = | Done | More: u32
step: (n: u32): Step = n == u32(0) ? .Done | .More(n - u32(1))
count: (n: u32, acc: u32): u32 = step(n) ?
  | .Done => acc
  | .More(k) => count(k, acc + u32(1))
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
Step: type = | Done | More: u32
step: (n: u32): Step = n == u32(0) ? .Done | .More(n - u32(1))
count: (n: u32, acc: u32): u32 = step(n) ?
  | .Done => acc
  | .More(k) => count(k, acc + u32(1))
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "record_field_scrutinee",
			deepSrc: `
State: type = struct { n: u32, acc: u32 }
run: (s: State): u32 = s.n ?
  | 0 => s.acc
  | _ => run(State { n: s.n - u32(1), acc: s.acc + u32(1) })
main: (): u32 { run(State { n: u32(3000000), acc: u32(0) }) & u32(127) }
`,
			smallSrc: `
State: type = struct { n: u32, acc: u32 }
run: (s: State): u32 = s.n ?
  | 0 => s.acc
  | _ => run(State { n: s.n - u32(1), acc: s.acc + u32(1) })
main: (): u32 { run(State { n: u32(150), acc: u32(0) }) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "braced_tail_call_in_match_arm",
			deepSrc: `
count: (n: u32, acc: u32): u32 = n ?
  | 0 => acc
  | _ => { count(n - u32(1), acc + u32(1)) }
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
count: (n: u32, acc: u32): u32 = n ?
  | 0 => acc
  | _ => { count(n - u32(1), acc + u32(1)) }
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "payload_shadows_parameter",
			deepSrc: `
Step: type = | Done | More: u32
step: (n: u32): Step = n == u32(0) ? .Done | .More(n - u32(1))
count: (n: u32, acc: u32): u32 = step(n) ?
  | .Done => acc
  | .More(n) => count(n, acc + u32(1))
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
Step: type = | Done | More: u32
step: (n: u32): Step = n == u32(0) ? .Done | .More(n - u32(1))
count: (n: u32, acc: u32): u32 = step(n) ?
  | .Done => acc
  | .More(n) => count(n, acc + u32(1))
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "void_unit_tail_loop",
			deepSrc: `
fill: (n: u32, out: [*]u32): () = n == u32(0) ? { out[0] = out[0] & u32(127) } | {
  out[0] = out[0] + u32(1)
  fill(n - u32(1), out)
}
main: (): u32 {
  acc: [1]u32 = [1]u32{ u32(0) }
  fill(u32(3000000), span(&acc))
  acc[0]
}
`,
			smallSrc: `
fill: (n: u32, out: [*]u32): () = n == u32(0) ? { out[0] = out[0] & u32(127) } | {
  out[0] = out[0] + u32(1)
  fill(n - u32(1), out)
}
main: (): u32 {
  acc: [1]u32 = [1]u32{ u32(0) }
  fill(u32(150), span(&acc))
  acc[0]
}
`,
			wantDeep: 64,
		},
		{
			name: "string_match_tail_loop",
			deepSrc: `
tag: (n: u32): string = n == u32(0) ? "stop" | "x"
count: (n: u32, acc: u32): u32 = tag(n) ?
  | "stop" => acc
  | other => count(n - u32(1), acc + len(other))
main: (): u32 { count(u32(500000), u32(0)) & u32(127) }
`,
			smallSrc: `
tag: (n: u32): string = n == u32(0) ? "stop" | "x"
count: (n: u32, acc: u32): u32 = tag(n) ?
  | "stop" => acc
  | other => count(n - u32(1), acc + len(other))
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 500000 & 127,
		},
		{
			name: "nested_block_and_match_tail_loop",
			deepSrc: `
count: (n: u32, acc: u32): u32 {
  n == u32(0) ? acc | {
    half: u32 = n & u32(1)
    half == u32(0) ? { count(n - u32(1), acc + u32(1)) } | {
      next: u32 = n - u32(1)
      count(next, acc + u32(1))
    }
  }
}
main: (): u32 { count(u32(3000000), u32(0)) & u32(127) }
`,
			smallSrc: `
count: (n: u32, acc: u32): u32 {
  n == u32(0) ? acc | {
    half: u32 = n & u32(1)
    half == u32(0) ? { count(n - u32(1), acc + u32(1)) } | {
      next: u32 = n - u32(1)
      count(next, acc + u32(1))
    }
  }
}
main: (): u32 { count(u32(150), u32(0)) & u32(127) }
`,
			wantDeep: 64,
		},
		{
			name: "void_mutual_trampoline",
			deepSrc: `
even_fill: (n: u32, out: [*]u32): () = n == u32(0) ? { out[0] = u32(42) } | odd_fill(n - u32(1), out)
odd_fill: (n: u32, out: [*]u32): () = n == u32(0) ? { out[0] = u32(1) } | even_fill(n - u32(1), out)
main: (): u32 {
  acc: [1]u32 = [1]u32{ u32(0) }
  even_fill(u32(500000), span(&acc))
  acc[0]
}
`,
			smallSrc: `
even_fill: (n: u32, out: [*]u32): () = n == u32(0) ? { out[0] = u32(42) } | odd_fill(n - u32(1), out)
odd_fill: (n: u32, out: [*]u32): () = n == u32(0) ? { out[0] = u32(1) } | even_fill(n - u32(1), out)
main: (): u32 {
  acc: [1]u32 = [1]u32{ u32(0) }
  even_fill(u32(100), span(&acc))
  acc[0]
}
`,
			wantDeep: 42,
		},
		{
			name: "inner_defer_before_tail_call",
			deepSrc: `
ticks: u32 = 0
count: (n: u32, acc: u32): u32 {
  {
    defer ticks = ticks + u32(1)
    _ = u32(0)
  }
  n == u32(0) ? acc | count(n - u32(1), acc + u32(1))
}
main: (): u32 {
  r: u32 = count(u32(500000), u32(0))
  r == u32(500000) && ticks == u32(500001) ? u32(42) | u32(1)
}
`,
			smallSrc: `
ticks: u32 = 0
count: (n: u32, acc: u32): u32 {
  {
    defer ticks = ticks + u32(1)
    _ = u32(0)
  }
  n == u32(0) ? acc | count(n - u32(1), acc + u32(1))
}
main: (): u32 {
  r: u32 = count(u32(50), u32(0))
  r == u32(50) && ticks == u32(51) ? u32(42) | u32(1)
}
`,
			wantDeep: 42,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Strict profile confirms no OAK-D0102 obligation remains.
			if _, err := New().WithSource(tc.name+".oak", tc.deepSrc).WithProfile("strict").EmitC().Get(); err != nil {
				t.Fatalf("strict EmitC failed: %v", err)
			}
			for _, opt := range []string{"-O0", "-O2"} {
				_, code, abnormal := buildAndRunOutput(t, tc.name+"_"+opt[1:], tc.deepSrc, opt)
				if abnormal || code != tc.wantDeep {
					t.Fatalf("%s: exit = (%d, abnormal=%v), want %d", opt, code, abnormal, tc.wantDeep)
				}
			}
			code, abnormal := runWithSanitizers(t, tc.name+"_san", tc.deepSrc, "-O0")
			if abnormal || code != tc.wantDeep {
				t.Fatalf("asan+ubsan -O0: exit = (%d, abnormal=%v), want %d", code, abnormal, tc.wantDeep)
			}

			wantSmall := interpretChecked(t, tc.smallSrc)
			_, smallCode, smallAbn := buildAndRunOutput(t, tc.name+"_small", tc.smallSrc, "-O0")
			if smallAbn || int64(smallCode) != wantSmall {
				t.Fatalf("small -O0 exit=(%d, abnormal=%v), interpreter=%d", smallCode, smallAbn, wantSmall)
			}
		})
	}
}

// TestE2ETailRecBorrowAndDeferSafety checks that tail calls borrowing storage
// from the current stack frame are NOT loop-lowered (so they preserve exact
// values without stack-use-after-scope under ASan+UBSan and agree with the
// interpreter), and that a function-level defer prevents stack-free tail calls.
func TestE2ETailRecBorrowAndDeferSafety(t *testing.T) {
	borrowCases := map[string]string{
		"view_of_local": `
walk: (v: []u32, n: u32): u32 {
  local: [1]u32 = [1]u32{ n }
  n == u32(0) ? v[u32(0)] | walk(view(&local), n - u32(1))
}
main: (): u32 {
  init: [1]u32 = [1]u32{ u32(99) }
  walk(view(&init), u32(5))
}
`,
		"span_of_local": `
walk: (s: [*]u32, n: u32): u32 {
  local: [1]u32 = [1]u32{ n }
  n == u32(0) ? s[u32(0)] | walk(span(&local), n - u32(1))
}
main: (): u32 {
  init: [1]u32 = [1]u32{ u32(99) }
  walk(span(&init), u32(5))
}
`,
		"slice_of_local": `
walk: (v: []u32, n: u32): u32 {
  local: [2]u32 = [2]u32{ n, n + u32(10) }
  n == u32(0) ? v[u32(0)] | walk(local[0:1], n - u32(1))
}
main: (): u32 {
  init: [1]u32 = [1]u32{ u32(99) }
  walk(view(&init), u32(5))
}
`,
		"indirect_local_view": `
walk: (v: []u32, n: u32): u32 {
  local: [1]u32 = [1]u32{ n }
  w: []u32 = view(&local)
  n == u32(0) ? v[u32(0)] | walk(w, n - u32(1))
}
main: (): u32 {
  init: [1]u32 = [1]u32{ u32(99) }
  walk(view(&init), u32(5))
}
`,
		"view_compound_literal": `
walk: (v: []u32, n: u32): u32 {
  n == u32(0) ? v[u32(0)] | walk([]u32{ n }, n - u32(1))
}
main: (): u32 {
  init: [1]u32 = [1]u32{ u32(99) }
  walk(view(&init), u32(5))
}
`,
	}

	for name, src := range borrowCases {
		t.Run(name, func(t *testing.T) {
			want := interpretChecked(t, src)
			if want != 1 {
				t.Fatalf("interpreter = %d, want 1", want)
			}
			for _, opt := range []string{"-O0", "-O2"} {
				_, code, abnormal := buildAndRunOutput(t, "borrow_"+name+"_"+opt[1:], src, opt)
				if abnormal || int64(code) != want {
					t.Fatalf("%s: exit = (%d, abnormal=%v), want %d", opt, code, abnormal, want)
				}
			}
			code, abnormal := runWithSanitizers(t, "borrow_"+name+"_san", src, "-O0")
			if abnormal || int64(code) != want {
				t.Fatalf("asan+ubsan -O0: exit = (%d, abnormal=%v), want %d", code, abnormal, want)
			}
		})
	}

	// A function-level defer runs after the recursive call, so the call is not
	// in tail position and discipline rejects it as OAK-D0101.
	t.Run("outer_defer_not_tail", func(t *testing.T) {
		src := `
g: u32 = 0
count: (n: u32, acc: u32): u32 {
  defer g = g + u32(1)
  n == u32(0) ? acc | count(n - u32(1), acc + u32(1))
}
main: (): u32 = count(u32(5), u32(0))
`
		_, err := New().WithSource("defer_tail.oak", src).EmitC().Get()
		if err == nil || !strings.Contains(err.Error(), string(discipline.CodeStackRecursion)) {
			t.Fatalf("expected %s for outer defer with recursion, got: %v", discipline.CodeStackRecursion, err)
		}
	})
}
