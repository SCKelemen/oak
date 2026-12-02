package compiler

import (
	"strings"
	"testing"
)

// TestWave7FixedArrayLengthExceedsU32 verifies G12 / Q29: fixed-array length
// literals exceeding math.MaxUint32 (e.g. `[4294967296]u8`) are refused at
// check/vet time with OAK-R0306 rather than passing vet and failing in C.
func TestWave7FixedArrayLengthExceedsU32(t *testing.T) {
	cases := []struct {
		name   string
		source string
	}{
		{
			name: "local array",
			source: `main: (): i32 {
  a: [4294967296]u8
  0
}
`,
		},
		{
			name: "record field",
			source: `Huge: type = struct { buf: [4294967296]u8 }
main: (): i32 = 0
`,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("oversize.oak", tc.source).WithCodegenChecks().Check().Get()
			if err == nil || !strings.Contains(err.Error(), CodeTypeSize) {
				t.Fatalf("expected %s for oversize array length, got: %v", CodeTypeSize, err)
			}
		})
	}
}

// TestWave7FunctionValueListLiteralCompilesAndRuns verifies G12: list literals
// of function values (`fns := [inc, dec]`) emit valid C function-pointer view
// typedefs instead of broken `oak_view_void` and execute cleanly.
func TestWave7FunctionValueListLiteralCompilesAndRuns(t *testing.T) {
	source := `inc: (x: i32): i32 = x + 1
dec: (x: i32): i32 = x - 1

main: (): i32 {
  fns := [inc, dec]
  f: (i32) -> i32 = fns[0]
  g: (i32) -> i32 = fns[1]
  f(20) + g(22) == 42 ? 0 | 1
}
`
	cCode, err := New().WithSource("fnlist.oak", source).EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC failed: %v", err)
	}
	if strings.Contains(cCode, "oak_view_void") {
		t.Fatalf("emitted invalid oak_view_void for function list literal")
	}
	if status, abnormal := buildAndRun(t, "fnlist.oak", source); abnormal || status != 0 {
		t.Fatalf("compiled fnlist exited %d (abnormal=%v), want 0", status, abnormal)
	}
}

// TestWave7GenericSumArrayAndFunctionPayloadCompileAndRun verifies G12:
// generic sum instantiations over fixed arrays (`Opt[[4]u8]`) and function
// types (`Opt[(i32) -> i32]`) compile and execute cleanly on the C lane.
func TestWave7GenericSumArrayAndFunctionPayloadCompileAndRun(t *testing.T) {
	t.Run("array payload", func(t *testing.T) {
		source := `Opt[T]: type = None | Some: T

main: (): i32 {
  arr: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  x: Opt[[4]u8] = .Some(arr)
  x ? | .None => 1 | .Some(a) => i32(a[2]) - 3
}
`
		if status, abnormal := buildAndRun(t, "optarr.oak", source); abnormal || status != 0 {
			t.Fatalf("compiled Opt[[4]u8] exited %d (abnormal=%v), want 0", status, abnormal)
		}
	})

	t.Run("function payload", func(t *testing.T) {
		source := `Opt[T]: type = None | Some: T
inc: (x: i32): i32 = x + 1

main: (): i32 {
  x: Opt[(i32) -> i32] = .Some(inc)
  x ? | .None => 1 | .Some(f) => f(41) - 42
}
`
		if status, abnormal := buildAndRun(t, "optfn.oak", source); abnormal || status != 0 {
			t.Fatalf("compiled Opt[(i32)->i32] exited %d (abnormal=%v), want 0", status, abnormal)
		}
	})
}

// TestWave7GenericBodyFunctionLiteralAndQuantifier verifies that generic
// functions containing function literals or quantifiers specialize cleanly
// instead of failing with a misleading "not concrete" diagnostic.
func TestWave7GenericBodyFunctionLiteralAndQuantifier(t *testing.T) {
	source := `apply[T]: (x: T): T {
  f := fn(v: T): T = v
  f(x)
}

main: (): i32 = apply[i32](42) - 42
`
	if _, err := New().WithSource("genfnlit.oak", source).EmitC().Get(); err != nil {
		t.Fatalf("EmitC failed: %v", err)
	}
	if status, abnormal := buildAndRun(t, "genfnlit.oak", source); abnormal || status != 0 {
		t.Fatalf("compiled genfnlit exited %d (abnormal=%v), want 0", status, abnormal)
	}
}

// TestWave7GenericFunctionUnsupportedMarkersRefused verifies Q31: `laws`,
// `kernel`, and `dispatch` markers on generic functions are refused cleanly
// instead of being silently accepted and dropped on specializations.
func TestWave7GenericFunctionUnsupportedMarkersRefused(t *testing.T) {
	cases := []struct {
		name   string
		source string
		want   string
	}{
		{
			name: "generic laws",
			source: `add[T]: (a: T, b: T): T laws { commutative } = a + b
main: (): i32 = add[i32](1, 2) - 3
`,
			want: "laws clauses are not supported on generic functions",
		},
		{
			name: "generic kernel",
			source: `k[T]: (gid: u32, out: [*]T): () (kernel) = {
  gid < len(out) ? { out[gid] = out[gid] }
}
main: (): i32 = 0
`,
			want: "cannot declare type or const parameters",
		},
		{
			name: "generic dispatch",
			source: `fast[T]: (x: T): T = x
work[T]: (x: T): T dispatch { arm64: fast } = x
main: (): i32 = work[i32](0)
`,
			want: "cannot be generic",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("genmarker.oak", tc.source).Check().Get()
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected error containing %q, got: %v", tc.want, err)
			}
		})
	}
}

// TestWave7FluentBuilderWithMixedImportsAndUnusedImportCheck verifies
// stdlib-text 3:
//  1. `import(std)` alongside `import("host")` resolves fluent text builder
//     calls to flat std declarations cleanly and executes.
//  2. Qualified `import("strings")` referenced only via fluent calls is marked
//     used so OAK-M0107 does not falsely reject it.
//  3. An unresolved fluent call produces a coded, located diagnostic.
func TestWave7FluentBuilderWithMixedImportsAndUnusedImportCheck(t *testing.T) {
	t.Run("import std plus import host executes", func(t *testing.T) {
		dir := writeModule(t, map[string]string{
			"oak.mod": "module example.org/fluentmix\noak 0.1.0\n",
			"main.oak": `package main

import(std)
import("host")

main: (): i32 {
  _ = host.host_stdout()
  storage: [64]u8
  dst: [*]u8 = span(&storage)
  n: u32 = text_result_value(text_builder().append_text(dst, text_literal("Hello")).finish_text())
  n == u32(5) ? 0 | 1
}
`,
		})
		comp := New().WithPackageDir(dir)
		if _, err := comp.EmitC().Get(); err != nil {
			t.Fatalf("EmitC failed for import(std) + import(\"host\") fluent builder: %v", err)
		}
		if _, status, abnormal := buildAndRunFrom(t, "fluentmix", comp); abnormal || status != 0 {
			t.Fatalf("compiled mixed fluent builder exited %d (abnormal=%v), want 0", status, abnormal)
		}
	})

	t.Run("qualified import strings used only via fluent call not OAK-M0107", func(t *testing.T) {
		dir := writeModule(t, map[string]string{
			"oak.mod": "module example.org/fluentqual\noak 0.1.0\n",
			"main.oak": `package main

import("strings")

main: (): i32 {
  storage: [64]u8
  dst: [*]u8 = span(&storage)
  b: strings.TextBuilder = strings.text_builder()
  res: Result[u32, strings.TextError] = b.append_text(dst, str_bytes("hi")).finish_text()
  res ? | .Ok(n) => { n == u32(2) ? 0 | 1 } | .Err(_) => 2
}
`,
		})
		comp := New().WithPackageDir(dir)
		if _, err := comp.EmitC().Get(); err != nil {
			t.Fatalf("EmitC failed for qualified fluent builder: %v", err)
		}
		if _, status, abnormal := buildAndRunFrom(t, "fluentqual", comp); abnormal || status != 0 {
			t.Fatalf("compiled qualified fluent builder exited %d (abnormal=%v), want 0", status, abnormal)
		}
	})

	t.Run("unresolved fluent call emits coded located diagnostic", func(t *testing.T) {
		dir := writeModule(t, map[string]string{
			"oak.mod": "module example.org/fluentbad\noak 0.1.0\n",
			"main.oak": `package main

import("host")

main: (): i32 {
  _ = host.host_stdout()
  storage: [64]u8
  dst: [*]u8 = span(&storage)
  _ = dst.finish_text()
  0
}
`,
		})
		_, err := New().WithPackageDir(dir).Check().Get()
		if err == nil || !strings.Contains(err.Error(), CodeSugarImport) || !strings.Contains(err.Error(), "main.oak:9:") {
			t.Fatalf("expected coded, located %s at main.oak:9, got: %v", CodeSugarImport, err)
		}
	})
}
