package compiler

import (
	"strings"
	"testing"
)

func TestE2ECallableFormsAgree(t *testing.T) {
	const canonical = `
add: (x, y: i32): i32 effects { } forbids { Memory.Allocate } = x + y
identity[T]: (x: T): T effects { } = x
main: (): i32 = identity(add(20, 22))
`
	legacy := strings.ReplaceAll(canonical, "add: (", "fn add(")
	legacy = strings.ReplaceAll(legacy, "identity[T]: (", "fn [T] identity(")
	for name, source := range map[string]string{"declaration": canonical, "fn": legacy} {
		t.Run(name, func(t *testing.T) {
			code, abnormal := buildAndRun(t, name, source)
			if abnormal || code != 42 {
				t.Fatalf("exit=(%d,%v)", code, abnormal)
			}
		})
	}
}

func TestE2EContextualNamesRemainCallable(t *testing.T) {
	source := `
operator: (x: i32): () = { assert(x == 42) }
export: (name: string): () = { assert(name == "ok") }
main: (): i32 = { operator(42); export("ok"); 42 }
`
	code, abnormal := buildAndRun(t, "contextual_calls", source)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestE2ELegacyCallableContextualBodies(t *testing.T) {
	source := `fn a(effects: i32): i32 effects
fn b(forbids: i32): i32 forbids
fn c(laws: i32): i32 laws
fn d(dispatch: i32): i32 dispatch
main: (): i32 = a(b(c(d(42))))
`
	code, abnormal := buildAndRun(t, "bare_contextual", source)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestE2ELoweredContainerNamesRemainCallable(t *testing.T) {
	const topLevel = `
core_index: (xs: []u8, i: u32): u8 {
  j: u32 = 0
  while j < u32(1) { j = j + 1 }
  7
}
core_len: (xs: []u8): u32 {
  j: u32 = 0
  while j < u32(1) { j = j + 1 }
  8
}
core_slice: (xs: []u8, lo: u32, hi: u32): u32 {
  j: u32 = 0
  while j < u32(1) { j = j + 1 }
  9
}
main: (): i32 {
  a: [3]u8 = [10, 15, 3]
  v: []u8 = view(&a)
  s: []u8 = v[1:]
  i32_bits_u32(u32(core_index(v, 1)) + core_len(v) + core_slice(v, 1, 2) + u32(s[0]) + len(v))
}
`
	const callback = `
choose: (v: []u8, lo: u32, hi: u32): u32 = u32(40)
run: (core_slice: ([]u8, u32, u32) -> u32, v: []u8): u32 {
  s: []u8 = v[1:]
  core_slice(v, 0, 1) + u32(s[0])
}
main: (): i32 { a: [2]u8 = [7,2]; i32_bits_u32(run(choose, view(&a))) }
`
	for name, src := range map[string]string{"package_names": topLevel, "callback_name": callback} {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, name, src); abnormal || code != 42 {
				t.Fatalf("exit=(%d,%v), want 42", code, abnormal)
			}
		})
	}
}
