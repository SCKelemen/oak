package compiler

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestGenericTypeSpecializationIdentity(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         int64
	}{
		{"two sums", `
A: type = First | Last
B: type = Early | Late
Label[P,Q]: type = Small: u8 | None
Label_A[T]: type = Large: u16 | Missing
one: (): Label[A,B] = .Small(u8(4))
two: (): Label_A[B] = .Large(u16(6))
main: (): i32 {
  first: Label[A,B] = one()
  second: Label_A[B] = two()
  a: i32 = first ? | .Small(n) => i32(n) | .None => 0
  b: i32 = second ? | .Large(n) => i32(n) | .Missing => 0
  a + b
}`, 10},
		{"two records", `
A: type = First | Last
B: type = Early | Late
Row[P,Q]: type = struct { small: u8 }
Row_A[T]: type = struct { large: u16 }
main: (): i32 {
  x: Row[A,B]
  y: Row_A[B]
  x.small = u8(4)
  y.large = u16(6)
  i32(x.small) + i32(y.large)
}`, 10},
		{"sum argument", `
Wrap[T]: type = Item: T | Empty
identity[T]: (x: T): T = x
main: (): i32 {
  a: Wrap[u8] = .Item(u8(8))
  b: Wrap[u8] = identity[Wrap[u8]](a)
  b ? | .Item(n) => i32(n) | .Empty => 0
}`, 8},
		{"nominal and sum", `
Wrap[T]: type = Item: T | Empty
Wrap_u8: type = Local | Other
sum: (): Wrap[u8] = .Item(u8(5))
local: (): Wrap_u8 = .Local
main: (): i32 {
  a: Wrap[u8] = sum()
  b: Wrap_u8 = local()
  n: i32 = a ? | .Item(x) => i32(x) | .Empty => 0
  n + (b == .Local ? 3 | 0)
}`, 8},
		{"type and function", `
A: type = First | Last
B: type = Early | Late
Label[P,Q]: type = Small: u8 | None
Label_A[T]: (): u8 = u8(6)
one: (): Label[A,B] = .Small(u8(4))
main: (): i32 {
  value: Label[A,B] = one()
  amount: i32 = value ? | .Small(x) => i32(x) | .None => 0
  amount + i32(Label_A[B]())
}`, 10},
		{"two refinement templates", `
Under[L: u8,H: u8]: type = u8 where value < L
Under_4[H: u8]: type = u8 where value < H
main: (): i32 {
  a: Under[4,8] = Under[4,8](u8(2))
  b: Under_4[8] = Under_4[8](u8(6))
  i32(u8(a) + u8(b))
}`, 8},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := strings.TrimSpace(tc.source)
			if got := interpretChecked(t, src); got != tc.want {
				t.Errorf("interpreter: %d, want %d", got, tc.want)
			}
			if got := buildAndReturn(t, "generic_type_identity", src); got != tc.want {
				t.Errorf("C: %d, want %d", got, tc.want)
			}
		})
	}
}

func TestGenericProjectionUsesSpecializationSymbols(t *testing.T) {
	const source = `
A: type = First | Last
B: type = Early | Late
Label[P,Q]: type = Small: u8 | None
Label_A[T]: type = Large: u16 | Missing
one: (): Label[A,B] = .Small(u8(4))
two: (): Label_A[B] = .Large(u16(6))
first: (): u8 = one() ? | .Small(n) => n | .None => u8(0)
second: (): u16 = two() ? | .Large(n) => n | .Missing => u16(0)
`
	projection, err := New().WithSource("generic_projection.oak", source).
		EmitLeanRoots("Oak.GenericOwners", []string{"first", "second"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	lake := findLake()
	if lake == "" {
		t.Skip("lake unavailable")
	}
	// The two different constructor domains and their projected payloads
	// must elaborate in Lean under the symbols chosen by the frontend.
	path := filepath.Join(t.TempDir(), "GenericOwners.lean")
	driver := projection + `
open Oak.GenericOwners
example : first 4 = some 4 := by decide
example : second 4 = some 6 := by decide
`
	if err := os.WriteFile(path, []byte(driver), 0644); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, lake, "env", "lean", path)
	cmd.Dir = filepath.Join("..", "spec", "lean")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean: %v\n%s\n%s", err, out, driver)
	}
}
