package compiler

import (
	"strings"
	"testing"
)

// A package-level generic function that reads or writes package-level state
// specializes at every type it is called with (docs/spec/25-type-inference.md
// section 7). A global's type is declared or comes from its constant
// initializer, so no specialization reaches it at a type that depends on
// the template's parameters. Before the fix, naming a global (a constant
// counted) or calling a helper that wrote one fixed the template's type at
// its first call: "cannot reuse authority at incompatible type".
const templateCaptureLibrary = `package p
pub probe[T]: (x: T, f: (T) -> T effects { }, eq: (T, T) -> Bool effects { }, id: u32): u32 = record(eq(f(x), x), id)
pub bumped[T]: (x: T): T {
  hits = hits + STEP
  x
}
record: (ok: Bool, id: u32): u32 {
  hits = hits + STEP
  ok ? { id } | { u32(0) }
}
pub total: (): u32 = hits
hits: u32 = 0
STEP: u32 = 1
`

// The template is declared before the helper and the globals it reaches:
// package scope is order-independent here as elsewhere.
const templateCaptureMain = `package main
import("example.com/hello/p")
Pt: type = struct { x: u32 }
idu: (x: u64): u64 effects { } = x
equ: (a: u64, b: u64): Bool effects { } = a == b
idp: (x: Pt): Pt effects { } = x
eqp: (a: Pt, b: Pt): Bool effects { } = a.x == b.x
main: (): i32 {
  ids: u32 = p.probe(u64(3), idu, equ, u32(1)) + p.probe(Pt { x: 1 }, idp, eqp, u32(2))
  same: Bool = p.bumped(u64(7)) == u64(7) && p.bumped(Pt { x: 9 }).x == u32(9) && p.bumped(true)
  ids == u32(3) && same && p.total() == u32(5) ? { 42 } | { 1 }
}
`

func TestTemplateSpecializesOverPackageState(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  helloManifest,
		"p/p.oak":  templateCaptureLibrary,
		"main.oak": templateCaptureMain,
	})
	if got, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || got != 42 {
		t.Fatalf("template over package state returned %d abnormal %v", got, abnormal)
	}
}

// Within one package as well, reading a constant or writing a global does
// not fix a template's type.
func TestTemplateSpecializesOverGlobalsInOnePackage(t *testing.T) {
	src := `
scaled[T]: (x: T, n: u32): u32 {
  calls = calls + u32(1)
  n * FACTOR
}
calls: u32 = 0
FACTOR: u32 = 3
main: (): i32 {
  r: u32 = scaled(u64(1), u32(2)) + scaled(true, u32(4))
  r == u32(18) && calls == u32(2) ? { 42 } | { 1 }
}
`
	if code, abnormal := buildAndRun(t, "template_globals", src); abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

// An unsafe assumption still fixes the template's type, in its own body or
// in a package-level function it calls: the restriction follows calls.
func TestTemplateUnsafeEvidenceStillFixesItsType(t *testing.T) {
	for name, src := range map[string]string{
		"own body": `
probe[T]: (x: T): T {
  unsafe { }
  x
}
`,
		"through a helper": `
assume: (): () {
  unsafe { }
}
probe[T]: (x: T): T {
  assume()
  x
}
`,
		"through a template": `
inner[T]: (x: T): T {
  unsafe { }
  x
}
probe[T]: (x: T): T = inner(x)
`,
	} {
		t.Run(name, func(t *testing.T) {
			full := src + `main: (): i32 {
  probe(u64(1)) == u64(1) && probe(true) ? { 42 } | { 1 }
}
`
			_, err := New().WithSource("main.oak", full).Check().Get()
			if err == nil || !strings.Contains(err.Error(), "cannot reuse authority at incompatible type") {
				t.Fatalf("got %v, want the second specialization rejected", err)
			}
		})
	}
}
