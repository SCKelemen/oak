package compiler

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"
)

func TestLeanDirectWritableWindow(t *testing.T) {
	const source = `
r1: u32 = 2
Limits: type = struct { start: u32, count: u32 }
clear: (dst: [*]u32): () {
  i: u32 = 0
  while i < len(dst) {
    dst[i] = u32(0)
    i = i + u32(1)
  }
}
direct: (dst: [*]u32, lim: Limits): () {
  clear(subslice(dst, lim.start, lim.count))
}
named: (dst: [*]u32, lim: Limits): () {
  sub: [*]u32 = subslice(dst, lim.start, lim.count)
  clear(sub)
}
inside: (dst: [*]u32): () {
  parent: [*]u32 = subslice(dst, u32(1), u32(5))
  i: u32 = 0
  while i < u32(2) {
    true ? { clear(subslice(parent, i + u32(1), r1)) }
    i = i + u32(1)
  }
}
main: (): i32 {
  a: [7]u32 = [7]u32{10, 11, 12, 13, 14, 15, 16}
  inside(span(&a))
  a[0]==10 && a[1]==11 && a[2]==0 && a[3]==0 && a[4]==0 && a[5]==15 && a[6]==16 ? 42 | 1
}
`
	if code, abnormal := buildAndRun(t, "direct_window", source); abnormal || code != 42 {
		t.Fatalf("compiled exit=(%d,%v), want 42", code, abnormal)
	}
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d, want 42", got)
	}
	extracted, err := New().WithSource("direct_window.oak", source).
		EmitLeanRoots("Oak.DirectWindow", []string{"direct", "named", "inside"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	lake := findLake()
	if lake == "" {
		t.Skip("lake not found (PATH or ~/.elan/bin)")
	}
	// The production emitter's two functions have definitionally equal
	// results for every array, pair of bounds, and fuel, including failure.
	driver := extracted + `
open Oak.DirectWindow
example (a : Array UInt32) (bounds : Limits) (fuel : Nat) :
    direct a bounds fuel = named a bounds fuel := rfl
example : inside #[10,11,12,13,14,15,16] 8 = some ((), #[10,11,0,0,0,15,16]) := by decide
`
	path := filepath.Join(t.TempDir(), "DirectWindow.lean")
	if err := os.WriteFile(path, []byte(driver), 0o644); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, lake, "env", "lean", path)
	cmd.Dir = filepath.Join("..", "spec", "lean")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("kernel check: %v\n%s\n%s", err, out, driver)
	}
}
