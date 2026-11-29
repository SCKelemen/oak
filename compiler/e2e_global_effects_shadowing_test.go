package compiler

import (
	"strings"
	"testing"
)

// A binding of a function in another package may share its name with a
// root global: the root package forbids shadowing, but a library's
// parameter or local named `storage` is not the root's `storage`. The
// global-effects summary (borrowchecker/global_effects.go) once counted
// such names as the global, so a caller holding spans of its own globals
// could not pass them to the standard rings: "owner "storage" cannot be
// used while writable access is active".
const shadowingLibrary = `package ring

import(std)

pub Cursor: type = struct { tail: Atomic[u32], seen: u32 }

pub push: (cursor: [*]Cursor, storage: [*]u32, item: u32): Bool {
  t: u32 = atomic_load_relaxed(cursor[0].tail)
  cursor[0].seen = t
  storage[t & u32(1)] = item
  atomic_store_release(cursor[0].tail, t + u32(1))
  true
}

pub first: (values: [*]u32): u32 {
  storage: u32 = values[0]
  storage
}

pub pick: (x: Option[u32], values: [*]u32): u32 {
  x ? | .Some(storage) => storage + values[0] | .None => u32(0)
}
`

const shadowingMain = `package main

import(std)
import("example.com/hello/ring")

cursor: [1]ring.Cursor
storage: [2]u32

main: (): i32 {
  c: [*]ring.Cursor = span(&cursor)
  s: [*]u32 = span(&storage)
  pushed: Bool = ring.push(c, s, u32(5))
  head: u32 = ring.first(s)
  two: Option[u32] = .Some(u32(2))
  both: u32 = ring.pick(two, s)
  pushed && head == u32(5) && both == u32(7) ? 42 | 1
}
`

func TestLibraryBindingsNamedLikeRootGlobals(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":       helloManifest,
		"ring/ring.oak": shadowingLibrary,
		"main.oak":      shadowingMain,
	})
	if got, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || got != 42 {
		t.Fatalf("exit=(%d,%v)", got, abnormal)
	}
}

// The root's own function that writes the global is still a conflict with
// the caller's live span of it.
func TestRootGlobalWriteUnderSpanStillConflicts(t *testing.T) {
	src := `storage: [2]u32

bump: (): () {
  storage[0] = storage[0] + u32(1)
}

main: (): i32 {
  s: [*]u32 = span(&storage)
  bump()
  s[1] = u32(1)
  0
}
`
	_, err := New().WithSource("main.oak", src).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "OAK-B0102") {
		t.Fatalf("got %v, want OAK-B0102 for the write under the live span", err)
	}
}
