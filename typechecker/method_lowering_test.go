package typechecker

import (
	"strings"
	"testing"
)

// methodLoweringDeclarations are the lines every case below starts with. A
// case's own source starts on line 6.
const methodLoweringDeclarations = "S: type = | A | B: u32\n" +
	"P: type = struct { n: u32 }\n" +
	"Box[X]: type = struct { n: X }\n" +
	"Opt[X]: type = | Some: X | None\n" +
	"Small: type = u32 where value < u32(100)\n"

// unloweredMethodCases are the methods the C backend had no function for.
// `oak vet` accepted every one; a build stopped in the C compiler, or in
// the emitter, or called another method than the one a session calls
// (docs/spec/90-backend.md section 13, library request D50).
var unloweredMethodCases = []struct {
	name, source string
	line, column int // 1-based
	message      string
}{
	{"view receiver", "fn (v: []u8) get() -> u32 = len(v)\nmain: (): i32 = 0\n", 6, 14,
		"the method get is declared for the receiver type []u8, which is not the name of a declared type"},
	{"array receiver", "fn (v: [4]u8) get() -> u32 = u32(v[0])\nmain: (): i32 = 0\n", 6, 15,
		"the method get is declared for the receiver type [4]u8, which is not the name of a declared type"},
	{"span receiver", "fn (v: [*]u8) get() -> u32 = len(v)\nmain: (): i32 = 0\n", 6, 15,
		"the method get is declared for the receiver type [*]u8, which is not the name of a declared type"},
	{"instance of a generic record", "fn (v: Box[u8]) get() -> u8 = v.n\nmain: (): i32 = 0\n", 6, 17,
		"the method get is declared for the receiver type Box[u8], which is not the name of a declared type"},
	{"instance of a generic sum type", "fn (v: Opt[u8]) get() -> u32 = u32(1)\nmain: (): i32 = 0\n", 6, 17,
		"the method get is declared for the receiver type Opt[u8], which is not the name of a declared type"},
	{"function type receiver", "fn (v: (u32) -> u32) get() -> u32 = v(u32(1))\nmain: (): i32 = 0\n", 6, 22,
		"the method get is declared for the receiver type (u32) -> u32, which is not the name of a declared type"},
	{"unit receiver", "fn (v: ()) get() -> u32 = u32(1)\nmain: (): i32 = 0\n", 6, 12,
		"the method get is declared for the receiver type (), which is not the name of a declared type"},
	{"generic method", "fn [K] (v: S) keep(k: K) -> K = k\nmain: (): i32 = 0\n", 6, 15,
		"the method keep declares a type parameter"},
	{"generic method of a view", "fn [K] (v: []K) get() -> u32 = len(v)\nmain: (): i32 = 0\n", 6, 17,
		"the method get declares a type parameter"},
	{"generic method inside a body", "main: (): i32 {\n  fn [K] (v: []K) get() -> u32 = len(v)\n  0\n}\n", 7, 19,
		"the method get declares a type parameter"},
	{"method of a body that a call names", "main: (): i32 {\n  fn (v: S) get() -> u32 = u32(2)\n  s: S = .A\n  i32_bits_u32(s.get())\n}\n", 7, 13,
		"the method get of S is declared inside a body, and a call names it"},
	{"method of a body beside the package's", "fn (v: S) get() -> u32 = u32(40)\nmain: (): i32 {\n  fn (v: S) get() -> u32 = u32(2)\n  s: S = .A\n  i32_bits_u32(s.get())\n}\n", 8, 13,
		"the method get of S is declared inside a body, and a call names it"},
	{"method of a body called in a function of the body", "fn (v: S) get() -> u32 = u32(40)\nmain: (): i32 {\n  fn (v: S) get() -> u32 = u32(2)\n  inner: (): u32 {\n    s: S = .A\n    s.get()\n  }\n  i32_bits_u32(inner())\n}\n", 8, 13,
		"the method get of S is declared inside a body, and a call names it"},
	{"method of an arm", "fn (v: S) get() -> u32 = u32(40)\npick: (flag: Bool): u32 {\n  s: S = .A\n  flag ? {\n    fn (v: S) get() -> u32 = u32(2)\n    s.get()\n  } | {\n    s.get()\n  }\n}\nmain: (): i32 = i32_bits_u32(pick(true))\n", 10, 15,
		"the method get of S is declared inside a body, and a call names it"},
}

// TestUnloweredMethodIsRefusedForTheCompiledLanes holds each declaration
// to one diagnostic at the method's name,
// marked as a restriction of the compiled lanes, and to nothing on a check
// that generates no code.
func TestUnloweredMethodIsRefusedForTheCompiledLanes(t *testing.T) {
	for _, tt := range unloweredMethodCases {
		t.Run(tt.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, methodLoweringDeclarations+tt.source, true)
			found := diagnosticsWithCode(tc, CodeMethodNotLowered)
			if len(found) != 1 {
				t.Fatalf("want one %s, got %d: %v", CodeMethodNotLowered, len(found), tc.Errors())
			}
			d := found[0]
			if !strings.HasPrefix(d.Title, tt.message) {
				t.Errorf("the diagnostic says %q, want it to begin %q", d.Title, tt.message)
			}
			if line, column := int(d.Range.Start.Line)+1, int(d.Range.Start.Character)+1; line != tt.line || column != tt.column {
				t.Errorf("reported at %d:%d, want %d:%d", line, column, tt.line, tt.column)
			}
			if !tc.CompiledLaneRefusal(d) {
				t.Errorf("%q is not marked as a restriction of the compiled lanes", d.Title)
			}
			if errors := tc.Errors(); len(errors) != 1 {
				t.Errorf("the restriction is not the only error: %v", errors)
			}
			free := checkInferredArgumentSource(t, methodLoweringDeclarations+tt.source, false)
			if errors := free.Errors(); len(errors) != 0 {
				t.Errorf("a check that generates no code refuses the method: %v", errors)
			}
		})
	}
}

// TestLoweredMethodIsAccepted holds the judgment to the methods a build
// has a function for, and to the ones nothing calls, which built as
// functions that nothing reaches: a method of the package for a named
// type, a method of a body that no call names, and a call that the
// package's method takes because the body's is not in scope where the
// call stands.
func TestLoweredMethodIsAccepted(t *testing.T) {
	cases := []struct{ name, source string }{
		{"sum type", "fn (v: S) get() -> u32 = u32(42)\nmain: (): i32 {\n  s: S = .A\n  i32_bits_u32(s.get())\n}\n"},
		{"primitive type", "fn (v: u32) twice() -> u32 = v + v\nmain: (): i32 = 0\n"},
		{"string", "fn (v: string) size() -> u32 = len(v)\nmain: (): i32 = 0\n"},
		{"record", "fn (v: P) get() -> u32 = v.n\nmain: (): i32 = 0\n"},
		{"refinement", "fn (v: Small) get() -> u32 = v\nmain: (): i32 = 0\n"},
		{"method of a body that nothing calls", "main: (): i32 {\n  fn (v: S) get() -> u32 = u32(2)\n  0\n}\n"},
		{"method of a body for a view that nothing can call", "main: (): i32 {\n  fn (v: []u8) get() -> u32 = len(v)\n  0\n}\n"},
		{"method of a body declared after the call", "fn (v: S) get() -> u32 = u32(40)\nmain: (): i32 {\n  s: S = .A\n  r: u32 = s.get()\n  fn (v: S) get() -> u32 = u32(2)\n  i32_bits_u32(r)\n}\n"},
		{"method of a block called after the block", "fn (v: S) get() -> u32 = u32(40)\nmain: (): i32 {\n  s: S = .A\n  {\n    fn (v: S) get() -> u32 = u32(2)\n  }\n  i32_bits_u32(s.get())\n}\n"},
		{"method of a body called from another function", "fn (v: S) get() -> u32 = u32(40)\ndeclares: (): u32 {\n  fn (v: S) get() -> u32 = u32(2)\n  u32(0)\n}\nmain: (): i32 {\n  s: S = .A\n  i32_bits_u32(declares() + s.get())\n}\n"},
	}
	for _, tt := range cases {
		tc := checkInferredArgumentSource(t, methodLoweringDeclarations+tt.source, true)
		if errors := tc.Errors(); len(errors) != 0 {
			t.Errorf("%s: the method is refused: %v", tt.name, errors)
		}
	}
}
