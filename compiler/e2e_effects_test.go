package compiler

import (
	"fmt"
	"strings"
	"testing"
)

func effectError(t *testing.T, name, src, code string) string {
	t.Helper()
	_, err := New().WithSource(name+".oak", src).EmitC().Get()
	if err == nil {
		t.Fatalf("%s: compiled; want %s", name, code)
	}
	if !strings.Contains(err.Error(), code) {
		t.Fatalf("%s: want %s, got %v", name, code, err)
	}
	return err.Error()
}

func TestE2EForbidsHoldsOnAPureChain(t *testing.T) {
	src := `
leaf: (x: u32): u32 = x + u32(1)
mid: (x: u32): u32 = leaf(x) * u32(2)
hot: (x: u32): u32 forbids { Memory.Allocate, Os.Syscall } = mid(x)
main: (): i32 {
  v: u32 = hot(u32(20))
  i32_bits_u32(v)
}
`
	code, abnormal := buildAndRun(t, "forbids_pure", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestForbidsReachedTransitivelyNamesThePath(t *testing.T) {
	src := `
grow: (n: u32): u32 effects { Memory.Allocate } = n
mid: (n: u32): u32 = grow(n)
hot: (n: u32): u32 forbids { Memory.Allocate } = mid(n)
main: (): i32 = i32_bits_u32(hot(u32(1)))
`
	msg := effectError(t, "forbids_path", src, CodeEffectForbidden)
	if !strings.Contains(msg, "hot -> mid -> grow") {
		t.Fatalf("path missing: %s", msg)
	}
}

func TestForbidsAndEffectsContradict(t *testing.T) {
	src := `
f: (): () effects { Thread.Block } forbids { Thread.Block } = {}
main: (): i32 = 0
`
	effectError(t, "forbids_contradiction", src, CodeEffectContradiction)
}

func TestForbidsFailsClosedOnUndeclaredExtern(t *testing.T) {
	src := `
c_malloc: (n: c.UInt64): c.UInt64 = c.extern("malloc")
hot: (): u64 forbids { Memory.Allocate } = u64(c_malloc(c.UInt64(u64(8))))
main: (): i32 = 0
`
	msg := effectError(t, "forbids_extern", src, CodeEffectUnknown)
	if !strings.Contains(msg, "c_malloc") {
		t.Fatalf("extern not named: %s", msg)
	}
	declared := `
c_malloc: (n: c.UInt64): c.UInt64 effects { Memory.Allocate } = c.extern("malloc")
hot: (): u64 forbids { Memory.Allocate } = u64(c_malloc(c.UInt64(u64(8))))
main: (): i32 = 0
`
	effectError(t, "forbids_extern_declared", declared, CodeEffectForbidden)
	pure := `
c_abs: (n: c.Int32): c.Int32 effects { } = c.extern("abs")
hot: (): i32 forbids { Memory.Allocate, Os.Syscall } = i32(c_abs(c.Int32(i32(-3))))
main: (): i32 = 0
`
	if _, err := New().WithSource("forbids_extern_pure.oak", pure).EmitC().Get(); err != nil {
		t.Fatalf("an extern asserting no effects must satisfy forbids: %v", err)
	}
}

func TestForbidsFailsClosedOnFunctionValues(t *testing.T) {
	src := `
apply: (f: (u32) -> u32, x: u32): u32 forbids { Memory.Allocate } = f(x)
main: (): i32 = 0
`
	effectError(t, "forbids_value", src, CodeEffectUnknown)
}

func TestEffectClausesRoundTripInSyntax(t *testing.T) {
	src := `
f: (x: u32): u32 effects { Memory.Allocate } forbids { Os.Syscall } = x
main: (): i32 = 0
`
	tree, err := New().WithSource("clauses.oak", src).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	printed := tree.Root.String()
	for _, want := range []string{"effects { Memory.Allocate }", "forbids { Os.Syscall }"} {
		if !strings.Contains(printed, want) {
			t.Fatalf("printed syntax lacks %q: %s", want, printed)
		}
	}
	twice := "f: (): () forbids { A.B } forbids { A.C } = {}\nmain: (): i32 = 0"
	if _, err := New().WithSource("twice.oak", twice).Parse().Get(); err == nil {
		t.Fatalf("two forbids clauses must be rejected")
	}
}

func TestGenericEffectClausesSurviveSpecialization(t *testing.T) {
	for _, test := range []struct {
		name, source, path string
	}{
		{"declared", `
grow[T]: (x: T): T effects { Memory.Allocate } = x
hot: (x: u32): u32 forbids { Memory.Allocate } = grow(x)
main: (): i32 = i32_bits_u32(hot(u32(1)))`, "hot -> grow[u32]"},
		{"forbidden", `
grow[T]: (x: T): T effects { Memory.Allocate } = x
hot[T]: (x: T): T forbids { Memory.Allocate } = grow(x)
main: (): i32 = i32_bits_u32(hot(u32(1)))`, "hot[u32] -> grow[u32]"},
	} {
		t.Run(test.name, func(t *testing.T) {
			msg := effectError(t, "generic_"+test.name, test.source, CodeEffectForbidden)
			if !strings.Contains(msg, test.path) {
				t.Fatalf("missing specialization path %q in %s", test.path, msg)
			}
		})
	}
}

func BenchmarkEffectCheckDeepChain(b *testing.B) {
	var source strings.Builder
	source.WriteString("hot: (): u32 forbids { Memory.Allocate, Host.Read, Thread.Block } = step0()\n")
	for i := 0; i < 255; i++ {
		fmt.Fprintf(&source, "step%d: (): u32 = step%d()\n", i, i+1)
	}
	source.WriteString("step255: (): u32 = u32(1)\n")
	tree, err := New().WithSource("chain.oak", source.String()).Parse().Get()
	if err != nil {
		b.Fatal(err)
	}
	b.ReportAllocs()
	for b.Loop() {
		if diags := analyzeEffects(tree.Root, nil, false, nil); len(diags) != 0 {
			b.Fatal(diags)
		}
	}
}

func TestForbidsReportsKnownAndUnknownPaths(t *testing.T) {
	const source = `
read: (x: u32): u32 effects { Host.Read } = x
via: (x: u32): u32 = read(x)
foreign: (x: c.UInt32): c.UInt32 = c.extern("external_input")
hot: (x: u32): u32 forbids { Host.Read } = via(x) + read(x) + u32(foreign(c.UInt32(x)))
main: (): i32 = 0
`
	message := effectError(t, "mixed_effect_paths", source, CodeEffectForbidden)
	for _, want := range []string{"hot -> read", CodeEffectUnknown, "hot -> foreign"} {
		if !strings.Contains(message, want) {
			t.Fatalf("missing %q in %s", want, message)
		}
	}
}

func TestReceiverMethodEffects(t *testing.T) {
	const types = `
Counter: type = Small | Large
Other: type = First | Second
grow: (n: u32): u32 effects { Memory.Allocate } = n
`
	for _, test := range []struct{ name, decls, code, want string }{
		{"method_body", `
fn (c: Counter) next(): u32 forbids { Memory.Allocate } = grow(u32(1))
`, CodeEffectForbidden, "Counter::next -> grow"},
		{"contradiction", `
fn (c: Counter) next(): u32 effects { Host.Read } forbids { Host.Read } = u32(0)
`, CodeEffectContradiction, "Counter::next declares Host.Read"},
		{"transitive_method", `
fn (o: Other) next(): u32 effects { Host.Read } = u32(0)
fn (c: Counter) next(): u32 = Other.First.next()
run: (c: Counter): u32 forbids { Host.Read } = c.next()
`, CodeEffectForbidden, "run -> Counter::next -> Other::next"},
		{"receiver_expression", `
make: (): Counter effects { Host.Read } = .Small
fn (c: Counter) next(): u32 = u32(42)
run: (): u32 forbids { Host.Read } = make().next()
`, CodeEffectForbidden, "run -> make"},
		{"callback_argument", `
fn (c: Counter) apply(n: u32, f: (u32) -> u32 effects { }): u32 = f(n)
run: (c: Counter): u32 = c.apply(u32(1), grow)
`, CodeEffectRow, "parameter f of Counter::apply"},
	} {
		t.Run(test.name, func(t *testing.T) {
			msg := effectError(t, test.name, types+test.decls+"\nmain: (): u32 = 0", test.code)
			if !strings.Contains(msg, test.want) {
				t.Fatalf("missing %q in %s", test.want, msg)
			}
		})
	}
	// Only the method selected for Counter is reached, even when an
	// unrelated receiver and a free function use the same member name.
	source := types + `
fn (c: Counter) next(): u32 = u32(42)
fn (s: Counter) ctz_u32(n: u32): u32 = n + u32(2)
fn (o: Other) next(): u32 effects { Host.Read } = u32(7)
next: (): u32 effects { Host.Read } = u32(3)
run: (c: Counter): u32 forbids { Host.Read } = c.next()
main: (): u32 {
  simd: Counter = .Small
  assert(simd.ctz_u32(u32(40)) == u32(42))
  run(simd)
}
`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreted method returned %d", got)
	}
	code, abnormal := buildAndRun(t, "pure_receiver_method", source)
	if abnormal || code != 42 {
		t.Fatalf("pure method exited (%d, abnormal=%v)", code, abnormal)
	}
}
