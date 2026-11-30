package compiler

import (
	"context"
	"encoding/base64"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/wasmtest"
)

// A match on a sum type has no C expression: its arms need tag guards and
// payload bindings, which are declarations. In value position inside a
// larger expression — an argument of `assert`, an operand, the right side
// of `&&`, a `while` condition, an index — the C backend used to write the
// placeholder `( /* match expression */ )`, which the C compiler rejected
// without naming the Oak source. The sequencing pass now evaluates such a
// match (and a block that carries statements ahead of its value) in
// statement form into a temporary ahead of the statement that holds it
// (codegen/sequence.go; docs/spec/90-backend.md "Evaluation order").
//
// The sweep below crosses every expression context with every value-match
// shape. Each generated program must either build and agree with the
// interpreter, or be refused with a located Oak error: the C compiler never
// sees a program it rejects.

// matchValueShape is a u32 expression whose value is 7, built from the
// locals of matchValuePrelude. calls is the number of times one evaluation
// of the expression bumps the global `calls`: the scrutinee and the selected
// arm run exactly once, and no other arm runs.
type matchValueShape struct {
	name  string
	expr  string
	calls int
}

var matchValueShapes = []matchValueShape{
	{"payload", "(n ? | .Ok(v) => v | .Err(e) => e + u32(100))", 0},
	// The scrutinee is a call: evaluated exactly once, whatever the arms.
	{"call scrutinee", "(mk(u32(7)) ? | .Ok(v) => v | .Err(e) => e + u32(100))", 1},
	// The payload binder reuses the name of a local the context reads after
	// the match: inside the arm the name is the payload, after it the local.
	{"binder shadows local", "(n ? | .Ok(k) => k | .Err(k) => k + u32(100))", 0},
	{"unit variants and catch-all", "(c ? | .Red => u32(1) | _ => u32(7))", 0},
	{"block arm", "(n ? | .Ok(v) => {\n    t: u32 = v + u32(1)\n    t - u32(1)\n  } | .Err(e) => e)", 0},
	{"nested match arm", "(n ? | .Ok(v) => (m ? | .Ok(w) => v + w - w | .Err(w) => w) | .Err(e) => e)", 0},
	{"record payload", "(pr ? | .Got(p) => p.a + p.b | .Bad(e) => e)", 0},
	// Only the selected arm runs, once.
	{"effectful arms", "(n ? | .Ok(v) => tick(v) | .Err(e) => tick(e) + tick(e))", 1},
	// The same statement form serves a Bool or scalar match whose arm is a
	// block with statements.
	{"Bool match with block arm", "(flag ? {\n    q: u32 = u32(6)\n    q + u32(1)\n  } | { u32(0) })", 0},
	{"scalar match with block arm", "(s ? | 3 => {\n    z: u32 = u32(6)\n    z + u32(1)\n  } | _ => u32(0))", 0},
}

// matchValueContext is the body of a function `(): Bool` that uses the shape
// ($M) in one expression context and ends in a Bool `ok`. evals is how many
// times the context evaluates the shape. extra holds top-level declarations
// the context needs ($K is the context's index).
type matchValueContext struct {
	name  string
	body  string
	evals int
	extra string
}

var matchValueContexts = []matchValueContext{
	{"assert argument", "assert($M == u32(7))\n  ok: Bool = k == u32(3)", 1, ""},
	{"call argument", "r: u32 = pick2(k, $M) + k\n  ok: Bool = r == u32(10)", 1, ""},
	{"first call argument", "r: u32 = sub2($M, k)\n  ok: Bool = r == u32(4)", 1, ""},
	{"argument of a non-inlined call", "r: u32 = slow2(k, $M) + k\n  ok: Bool = r == u32(10)", 1, ""},
	{"conversion argument", "r: u64 = u64($M) + u64(k)\n  ok: Bool = r == u64(10)", 1, ""},
	{"operand", "r: u32 = k * u32(10) + $M + k\n  ok: Bool = r == u32(40)", 1, ""},
	{"assignment operand", "r: u32 = u32(0)\n  r = $M + k\n  ok: Bool = r == u32(10)", 1, ""},
	{"&& right operand, taken", "r: Bool = k == u32(3) && $M == u32(7)\n  ok: Bool = r", 1, ""},
	{"&& right operand, skipped", "r: Bool = k == u32(4) && $M == u32(7)\n  ok: Bool = !r", 0, ""},
	{"|| right operand, taken", "r: Bool = k == u32(4) || $M == u32(7)\n  ok: Bool = r", 1, ""},
	{"|| right operand, skipped", "r: Bool = k == u32(3) || $M == u32(8)\n  ok: Bool = r", 0, ""},
	{"while condition", "i: u32 = u32(0)\n  while i < $M {\n    i = i + u32(1)\n  }\n  ok: Bool = i == u32(7) && k == u32(3)", 8, ""},
	{"array index", "xs: [8]u32 = [u32(0), u32(10), u32(20), u32(30), u32(40), u32(50), u32(60), u32(70)]\n  r: u32 = xs[$M] + k\n  ok: Bool = r == u32(73)", 1, ""},
	{"stored element", "xs: [8]u32 = [u32(0), u32(10), u32(20), u32(30), u32(40), u32(50), u32(60), u32(70)]\n  xs[k] = $M\n  ok: Bool = xs[3] == u32(7)", 1, ""},
	{"store index", "xs: [8]u32 = [u32(0), u32(10), u32(20), u32(30), u32(40), u32(50), u32(60), u32(70)]\n  xs[$M] = k\n  ok: Bool = xs[7] == u32(3)", 1, ""},
	{"record field initializer", "p2: P = P { a: $M, b: k }\n  ok: Bool = p2.a + p2.b == u32(10)", 1, ""},
	{"field store", "p2: P = P { a: u32(0), b: u32(0) }\n  p2.a = $M + k\n  ok: Bool = p2.a == u32(10)", 1, ""},
	{"variant payload", "w2: R = .Ok($M + k)\n  r: u32 = w2 ? | .Ok(a) => a | .Err(b) => b\n  ok: Bool = r == u32(10)", 1, ""},
	{"array literal element", "ys: [2]u32 = [$M, k]\n  ok: Bool = ys[0] + ys[1] == u32(10)", 1, ""},
	{"scalar match scrutinee", "r: u32 = $M ? | 7 => k | _ => u32(0)\n  ok: Bool = r == u32(3)", 1, ""},
	{"value condition", "r: u32 = $M == u32(7) ? k | u32(0)\n  ok: Bool = r == u32(3)", 1, ""},
	{"statement condition", "r: u32 = u32(0)\n  $M == u32(7) ? { r = k } | { r = u32(9) }\n  ok: Bool = r == u32(3)", 1, ""},
	{"arm of an operand match", "r: u32 = (m ? | .Ok(a) => a + $M | .Err(b) => b) + k\n  ok: Bool = r == u32(15)", 1, ""},
	{"quantifier body", "r: Bool = forall (b: Bool) { $M == u32(7) || b }\n  ok: Bool = r && k == u32(3)", 2, ""},
	{"discarded call", "_ = pick2(k, $M)\n  ok: Bool = k == u32(3)", 1, ""},
	{"unsafe block", "r: u32 = u32(0)\n  unsafe {\n    r = $M + k\n  }\n  ok: Bool = r == u32(10)", 1, ""},
	{"theorem body", "ok: Bool = thm$K(u8(1)) && k == u32(3)", 1,
		"thm$K: theorem (x: u8) {\n$P  $M == u32(7) && k == u32(3) && x == x\n}\n"},
	{"returned operand", "ok: Bool = ret$K() == u32(10)", 1,
		"ret$K: (): u32 {\n$P  $M + k\n}\n"},
	{"tail call argument", "ok: Bool = loop$K(u32(2), u32(0)) == u32(14)", 2,
		"loop$K: (i: u32, acc: u32): u32 {\n$P  i ? | 0 => acc | _ => loop$K(i - u32(1), acc + $M)\n}\n"},
}

// The helpers that count are not inlinable (each holds a loop), so the C the
// backend sequences is the C under test, not the source inliner's.
const matchValueDeclarations = `
R: type = | Ok: u32 | Err: u32
C: type = Red | Green | Blue
P: type = struct { a: u32, b: u32 }
PR: type = | Got: P | Bad: u32

calls: u32 = 0

bump: (): () {
  i: u32 = u32(0)
  while i < u32(1) {
    calls = calls + u32(1)
    i = i + u32(1)
  }
}

mk: (x: u32): R {
  bump()
  x == u32(0) ? .Err(x) | .Ok(x)
}

tick: (x: u32): u32 {
  bump()
  x
}

pick2: (a: u32, b: u32): u32 = b
sub2: (a: u32, b: u32): u32 = a - b
slow2: (a: u32, b: u32): u32 {
  i: u32 = u32(0)
  while i < a {
    i = i + u32(1)
  }
  b + i - a
}
`

const matchValuePrelude = `  n: R = .Ok(u32(7))
  m: R = .Ok(u32(5))
  c: C = .Blue
  pr: PR = .Got(P { a: u32(3), b: u32(4) })
  flag: Bool = true
  s: u32 = u32(3)
  k: u32 = u32(3)
`

// matchValueProgram builds a program whose main returns 42 when every listed
// context holds for the shape, and otherwise 1 plus the index (into
// contexts) of the first that fails.
func matchValueProgram(shape matchValueShape, contexts []matchValueContext) string {
	var b strings.Builder
	b.WriteString(matchValueDeclarations)
	for i, context := range contexts {
		index := fmt.Sprint(i)
		replace := strings.NewReplacer("$M", shape.expr, "$K", index, "$P", matchValuePrelude)
		if context.extra != "" {
			b.WriteString("\n" + replace.Replace(context.extra))
		}
		fmt.Fprintf(&b, "\nctx%s: (): Bool {\n%s  before: u32 = calls\n  %s\n  ok && calls - before == u32(%d)\n}\n",
			index, matchValuePrelude, replace.Replace(context.body), shape.calls*context.evals)
	}
	b.WriteString("\nmain: (): i32 {\n  failed: i32 = 0\n")
	for i := len(contexts) - 1; i >= 0; i-- {
		fmt.Fprintf(&b, "  ctx%d() ? { } | { failed = %d }\n", i, i+1)
	}
	b.WriteString("  failed == 0 ? 42 | failed\n}\n")
	return b.String()
}

var locatedBackendError = regexp.MustCompile(`^codegen: \d+:\d+: `)

func TestE2EMatchValuePositionSweep(t *testing.T) {
	for _, shape := range matchValueShapes {
		t.Run(shape.name, func(t *testing.T) {
			// Every combination is emitted on its own first, so a refusal
			// or a failure names its context.
			var admitted []matchValueContext
			for _, context := range matchValueContexts {
				src := matchValueProgram(shape, []matchValueContext{context})
				if _, err := New().WithSource("sweep.oak", src).EmitC().Get(); err != nil {
					if !locatedBackendError.MatchString(err.Error()) {
						t.Errorf("%s: not a located backend refusal: %v\n%s", context.name, err, src)
					} else {
						t.Errorf("%s: refused, though this context has a statement position: %v", context.name, err)
					}
					continue
				}
				admitted = append(admitted, context)
			}
			if len(admitted) == 0 {
				return
			}
			src := matchValueProgram(shape, admitted)
			if got := interpretChecked(t, src); got != 42 {
				t.Errorf("interpreted: context %q fails (main returned %d)", contextName(admitted, got), got)
			}
			for _, opt := range []string{"-O0", "-O2"} {
				_, code, abnormal := buildAndRunOutput(t, "match_value_sweep", src, opt)
				if abnormal || code != 42 {
					t.Errorf("C backend %s: context %q fails (exit = %d, abnormal = %v)", opt, contextName(admitted, int64(code)), code, abnormal)
				}
			}
		})
	}
}

func contextName(contexts []matchValueContext, failed int64) string {
	if failed >= 1 && int(failed) <= len(contexts) {
		return contexts[failed-1].name
	}
	return "?"
}

// The reported program: a match on a sum type as the argument of `assert`.
// And the members of the class written out, each agreeing across the
// interpreter, the C backend at two optimization levels, the native AArch64
// lane and Core Wasm where those admit the program.
func TestE2EMatchValuePositionAgreement(t *testing.T) {
	const result = "R: type = | Ok: u32 | Err: u32\n"
	cases := []struct {
		name string
		src  string
		wasm bool
	}{
		{"assert argument", result + `
make: (x: u32): R = .Ok(x)

main: (): i32 {
  assert(make(u32(32)) ? | .Ok(value) => value == u32(32) | .Err(reason) => false)
  42
}
`, true},
		{"two call arguments", result + `
add: (a: u32, b: u32): u32 = a + b * u32(2)

main: (): i32 {
  n: R = .Ok(u32(40))
  m: R = .Err(u32(1))
  i32_bits_u32(add(n ? | .Ok(v) => v | .Err(e) => u32(0), m ? | .Ok(v) => v | .Err(e) => e))
}
`, true},
		{"operand and returned operand", result + `
f: (n: R): u32 = (n ? | .Ok(v) => v | .Err(e) => u32(0)) + u32(1)

main: (): i32 {
  n: R = .Ok(u32(40))
  r: u32 = (n ? | .Ok(v) => v | .Err(e) => u32(0)) + u32(2)
  i32_bits_u32(r + f(.Err(u32(9))) - u32(1))
}
`, true},
		{"array index and builtin argument", result + `
main: (): i32 {
  xs: [4]u32 = [u32(1), u32(2), u32(42), u32(4)]
  n: R = .Ok(u32(2))
  i32_bits_u32(xs[n ? | .Ok(v) => v | .Err(e) => u32(0)])
}
`, true},
		{"condition of a branch and of a loop", result + `
main: (): i32 {
  n: R = .Ok(u32(42))
  i: u32 = u32(0)
  while i < (n ? | .Ok(v) => v | .Err(e) => u32(0)) {
    i = i + u32(1)
  }
  (n ? | .Ok(v) => v == i | .Err(e) => false) ? 42 | 1
}
`, true},
		{"match as the scrutinee of a match", result + `
main: (): i32 {
  n: R = .Ok(u32(3))
  r: u32 = (n ? | .Ok(v) => v | .Err(e) => u32(0)) ? | 3 => u32(42) | _ => u32(1)
  i32_bits_u32(r)
}
`, true},
		{"variant payload, record field, array element", result + `
P: type = struct { a: u32, b: u32 }

main: (): i32 {
  n: R = .Ok(u32(20))
  w: R = .Ok(n ? | .Ok(v) => v + u32(1) | .Err(e) => u32(0))
  p: P = P { a: w ? | .Ok(v) => v | .Err(e) => u32(0), b: u32(1) }
  xs: [2]u32 = [n ? | .Ok(v) => v | .Err(e) => u32(0), u32(0)]
  i32_bits_u32(p.a + p.b + xs[0])
}
`, true},
		{"theorem body", result + `
wrap: (x: u32): R = .Ok(x)

wrap_ok: theorem (x: u8) = (wrap(u32(x)) ? | .Ok(v) => v == u32(x) | .Err(e) => false) && true

main: (): i32 = wrap_ok(u8(3)) ? 42 | 1
`, true},
		// Short-circuit order: the right operand's scrutinee runs only when
		// the left operand lets it, once.
		{"short-circuit operands", result + `
calls: u32 = 0

make: (x: u32): R {
  i: u32 = u32(0)
  while i < u32(1) {
    calls = calls + u32(1)
    i = i + u32(1)
  }
  .Ok(x)
}

main: (): i32 {
  no: Bool = false
  yes: Bool = true
  a: Bool = no && (make(u32(1)) ? | .Ok(v) => v == u32(1) | .Err(e) => false)
  b: Bool = yes && (make(u32(2)) ? | .Ok(v) => v == u32(2) | .Err(e) => false)
  c: Bool = yes || (make(u32(3)) ? | .Ok(v) => v == u32(3) | .Err(e) => false)
  d: Bool = no || (make(u32(4)) ? | .Ok(v) => v == u32(4) | .Err(e) => false)
  (!a && b && c && d && calls == u32(2)) ? 42 | 1
}
`, false},
		// The match is evaluated between its siblings, left to right; its
		// scrutinee and its selected arm run once each.
		{"sibling order and single evaluation", result + `
trace: u32 = 0

note: (d: u32): u32 {
  i: u32 = u32(0)
  while i < u32(1) {
    trace = trace * u32(10) + d
    i = i + u32(1)
  }
  d
}

mk: (d: u32): R {
  _ = note(d)
  .Ok(d)
}

add3: (a: u32, b: u32, c: u32): u32 {
  i: u32 = u32(0)
  while i < u32(1) {
    i = i + u32(1)
  }
  a + b + c + i - u32(1)
}

main: (): i32 {
  r: u32 = add3(note(u32(1)), mk(u32(2)) ? | .Ok(v) => note(u32(3)) | .Err(e) => note(u32(9)) + note(u32(9)), note(u32(4)))
  (r == u32(8) && trace == u32(1234)) ? 42 | 1
}
`, false},
		// A variable named bare ahead of a block that assigns it is read
		// before the block runs.
		{"operand read before a block arm writes it", `
main: (): i32 {
  x: u32 = u32(40)
  c: Bool = true
  r: u32 = x + (c ? {
    x = u32(100)
    u32(2)
  } | { u32(0) })
  i32_bits_u32(r + x - u32(100))
}
`, false},
		// A scalar match with a `_` arm whose arms need sequencing: the
		// statement form used to sequence the same match again without end
		// (a stack overflow in the compiler).
		{"scalar match with a wildcard arm and effectful arms", `
calls: u32 = 0

f: (x: u32): u32 {
  i: u32 = u32(0)
  while i < u32(1) {
    calls = calls + u32(1)
    i = i + u32(1)
  }
  x
}

main: (): i32 {
  x: u32 = u32(2)
  r: u32 = u32(1) + (x ? | 2 => f(u32(20)) + f(u32(20)) | _ => f(u32(0)))
  (r == u32(41) && calls == u32(2)) ? 42 | 1
}
`, false},
		// A match whose value is a generic instantiation: the temporary
		// takes the monomorphized type.
		{"generic sum-type value", `
Opt[T]: type =
  | Some: T
  | None

get: (o: Opt[u32]): u32 = o ? | .Some(v) => v | .None => u32(0)
some: (x: u32): Opt[u32] = .Some(x)
none: (): Opt[u32] = .None

main: (): i32 {
  o: Opt[u32] = .Some(u32(41))
  i32_bits_u32(get(o ? | .Some(v) => some(v + u32(1)) | .None => none()))
}
`, false},
		// A quantifier's body is evaluated once per assignment of its
		// binders, in the loop.
		{"quantifier bodies", result + `
wrap: (x: u32): R = .Ok(x)

main: (): i32 {
  all: Bool = forall (x: u8) { wrap(u32(x)) ? | .Ok(v) => v == u32(x) | .Err(e) => false }
  some: Bool = exists (x: u8) { (wrap(u32(x)) ? | .Ok(v) => v | .Err(e) => u32(0)) == u32(200) }
  block: Bool = forall (x: u8) {
    y: u8 = x
    y == x
  }
  (all && some && block) ? 42 | 1
}
`, false},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			if got := interpretChecked(t, c.src); got != 42 {
				t.Errorf("interpreted: %d, want 42", got)
			}
			for _, opt := range []string{"-O0", "-O2"} {
				if _, code, abnormal := buildAndRunOutput(t, "match_value", c.src, opt); abnormal || code != 42 {
					t.Errorf("C backend %s: exit = (%d, abnormal=%v), want 42", opt, code, abnormal)
				}
			}
			if reason := matchValueNativeRefusals[c.name]; reason != "" {
				t.Logf("native lane not run: %s", reason)
			} else if runtime.GOARCH == "arm64" {
				// The native lane lowers what its subset reaches and leaves
				// the rest to the C backend; either way the program agrees.
				if code, abnormal := runNativeLane(t, "match_value_native", c.src); abnormal || code != 42 {
					t.Errorf("native lane: exit = (%d, abnormal=%v), want 42", code, abnormal)
				}
			}
			if c.wasm {
				t.Run("wasm", func(t *testing.T) {
					runWasmMain(t, "match_value", c.src)
				})
			}
		})
	}
}

// runWasmMain emits src for Core Wasm and requires its exported main to
// return 42 in an independent engine.
func runWasmMain(t *testing.T, name, src string) {
	t.Helper()
	engine := wasmtest.Require(t)
	module, err := New().WithSource(name+".oak", src).EmitWasm().Get()
	if err != nil {
		t.Fatalf("Core Wasm: %v", err)
	}
	script := `const bytes=Uint8Array.from(atob(typeof Deno!=="undefined"?Deno.args[0]:process.argv[1]),c=>c.charCodeAt(0));
const instance=new WebAssembly.Instance(new WebAssembly.Module(bytes),{});
const got=instance.exports.main();
if(got!==42)throw Error("main returned "+got);`
	if out, err := engine.Command(t.Context(), script, base64.StdEncoding.EncodeToString(module.Bytes)).CombinedOutput(); err != nil {
		t.Fatalf("Core Wasm: %v\n%s", err, out)
	}
}

// matchValueNativeRefusals names the agreement cases the native lane does
// not build today, each a refusal by its own translation validation rather
// than a wrong program.
var matchValueNativeRefusals = map[string]string{
	"operand read before a block arm writes it": "the native lowering runs the block arm before it reads the earlier operand; its verifier reports the disagreement with the Oak body and the build stops",
}

// runNativeLane builds src with the native backend lowering the bodies its
// subset reaches (the C backend keeps the rest) and runs it. A program with
// no natively lowered body has no companion object to link.
func runNativeLane(t *testing.T, name, src string) (exitCode int, abnormal bool) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	native, err := New().WithSource(name+".oak", src).WithNativeBodies().WithNativeAsm().EmitNative(HostObjectFormat()).Get()
	if err != nil {
		t.Fatalf("native lane: %v", err)
	}
	dir := t.TempDir()
	cPath, binPath := filepath.Join(dir, name+".c"), filepath.Join(dir, name)
	if err := os.WriteFile(cPath, []byte(native.C), 0o644); err != nil {
		t.Fatal(err)
	}
	args := []string{"-std=c99", "-O1", "-ffp-contract=off", "-o", binPath, cPath}
	if len(native.Object) != 0 {
		objPath := filepath.Join(dir, name+"_asm.o")
		if err := os.WriteFile(objPath, native.Object, 0o644); err != nil {
			t.Fatal(err)
		}
		args = append(args, objPath)
	}
	if combined, err := exec.Command(cc, append(args, "-lm")...).CombinedOutput(); err != nil {
		t.Fatalf("native lane: cc failed: %v\n%s", err, combined)
	}
	ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
	defer cancel()
	err = exec.CommandContext(ctx, binPath).Run()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("native lane: %s did not finish within %s", name, runDeadline)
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
	t.Fatalf("native lane: failed to run %s: %v", name, err)
	return 0, false
}

// What the backend cannot lower is refused at the match, by line and column,
// before any C is compiled.
func TestMatchValuePositionRefusalIsLocated(t *testing.T) {
	src := `
Res: type = Ok: i32 | Err: i32
Opt[T]: type =
  | Some: T
  | None

main: (): i32 {
  w: Opt[Res] = .Some(.Ok(41))
  (w ? .Some(.Ok(v)) => v | .Some(.Err(e)) => e + 1 | .None => 0) + 1
}
`
	// A binding under a nested variant is refused before the backend runs,
	// with a code, at the binding (compiler/match_lowering.go).
	_, err := New().WithSource("nested.oak", src).EmitC().Get()
	if err == nil || !strings.Contains(err.Error(), "error["+CodeMatchShapeNotLowered+"]: 9:18: ") || !strings.Contains(err.Error(), "nests a pattern inside a payload") {
		t.Fatalf("EmitC = %v, want the located nested-payload refusal", err)
	}
}

// An index inside an assigned field path was the last value position this
// file knew to be refused ("no statement position"). The C backend has
// since learned it: the receiver of a nested store is sequenced before the
// index and the value (the nested-store order of codegen/codegen.go, held
// by e2e_nested_store_order_test.go), so the program is lowered, and the
// store lands in the element the match selects.
func TestMatchInAssignedFieldPathIsLowered(t *testing.T) {
	src := `
R: type = | Ok: u32 | Err: u32
P: type = struct { a: u32, b: u32 }

main: (): i32 {
  n: R = .Ok(u32(1))
  ps: [2]P = [P { a: u32(0), b: u32(0) }, P { a: u32(0), b: u32(0) }]
  ps[n ? | .Ok(v) => v | .Err(e) => u32(0)].a = u32(42)
  i32_bits_u32(ps[1].a) + i32_bits_u32(ps[0].a)
}
`
	if _, err := New().WithSource("path.oak", src).EmitC().Get(); err != nil {
		t.Fatalf("EmitC = %v, want the store through a matched index lowered", err)
	}
	if got := interpretChecked(t, src); got != 42 {
		t.Errorf("interpreted: main returned %d, want 42", got)
	}
	for _, opt := range []string{"-O0", "-O2"} {
		_, code, abnormal := buildAndRunOutput(t, "match_field_path", src, opt)
		if abnormal || code != 42 {
			t.Errorf("C backend %s: exit = %d, abnormal = %v, want 42", opt, code, abnormal)
		}
	}
}
