package compiler

import (
	"strings"
	"testing"
)

// A function that returns an instance of a generic sum type gives one
// answer in the interpreter and in the compiled program. The interpreter
// here is set up as `oak prove` and the REPL set it up, with the checker
// installed (interpretChecked), so each constructor is a value of the
// declaration the checker names for its instantiation
// (docs/spec/30-adts-patterns.md section 1a).
//
// The program is the one prove/generic_instances_test.go states its
// theorems over, with a main: the prelude's Option and Result, the latter
// over an error type the package declares, a template of the package's own
// at two argument types, and one instantiation built three ways (the
// resolved shorthand, the qualified form, and the Result a checked
// conversion returns). Instantiations whose symbols share a spelling are
// TestGenericTypeSpecializationIdentity's.
func TestGenericSumInstancesAgreeWithTheCompiledProgram(t *testing.T) {
	src := strings.TrimSpace(`
import(std)

ParseError: type = Empty | TooLong

Pair[T]: type = Both: T | Neither

find: (x: u8): Option[u32] = x < u8(128) ? .Some(u32(x)) | .None

parse: (x: u8): Result[u32, ParseError] = x == u8(0) ? .Err(.Empty) | .Ok(u32(x))

narrow: (x: u8): Pair[u8] = x == u8(0) ? .Neither | .Both(x)

wide: (x: u8): Pair[u32] = x == u8(0) ? .Neither | .Both(u32(x))

half: (x: u8): Result[u32, ParseError] {
  value: u32 = try parse(x)
  .Ok(value / u32(2))
}

qualified: (x: u8): Option[u32] = Option.Some(u32(x))

converted: (x: u8): Result[u8, Overflow] = u8_checked_u32(u32(x))

literal: (x: u8): Result[u8, Overflow] = .Ok(x)

main: (): i32 {
  a: i32 = find(u8(7)) ? | .Some(at) => i32_bits_u32(at) | .None => 100
  b: i32 = find(u8(200)) ? | .Some(at) => 100 | .None => 1
  c: i32 = parse(u8(9)) ? | .Ok(value) => i32_bits_u32(value) | .Err(reason) => 100
  d: i32 = parse(u8(0)) ? | .Ok(value) => 100 | .Err(reason) => (reason == .Empty ? 2 | 100)
  e: i32 = narrow(u8(3)) ? | .Both(value) => i32(value) | .Neither => 100
  f: i32 = wide(u8(4)) ? | .Both(value) => i32_bits_u32(value) | .Neither => 100
  g: i32 = half(u8(8)) ? | .Ok(value) => i32_bits_u32(value) | .Err(reason) => 100
  h: i32 = qualified(u8(5)) ? | .Some(at) => i32_bits_u32(at) | .None => 100
  i: i32 = converted(u8(6)) ? | .Ok(value) => i32(value) | .Err(reason) => 100
  j: i32 = literal(u8(1)) ? | .Ok(value) => i32(value) | .Err(reason) => 100
  a + b + c + d + e + f + g + h + i + j
}`)
	const want = 42
	if got := interpretChecked(t, src); got != want {
		t.Errorf("interpreter: %d, want %d", got, want)
	}
	if got := buildAndReturn(t, "generic_instances", src); got != want {
		t.Errorf("C: %d, want %d", got, want)
	}
}
