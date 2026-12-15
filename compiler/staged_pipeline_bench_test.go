package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

// stagedBenchSource is a fixed, self-contained program for measuring the
// compiler's public pipeline stages on the same input. Each stage includes
// the stages before it, so adjacent results show what that stage adds.
const stagedBenchSource = `Point: type = struct { x: i64, y: i64 }

distance_sq: (a: Point, b: Point): i64 {
  dx: i64 = a.x - b.x
  dy: i64 = a.y - b.y
  dx * dx + dy * dy
}

sum_to: (n: u32): u64 {
  total: u64 = 0
  i: u32 = 0
  while i < n {
    total = total + u64(i)
    i = i + u32(1)
  }
  total
}

classify: (x: i64): i64 = x < 0 ? 0 - 1 | x > 0 ? 1 | 0

main: (): i32 {
  p: Point = Point { x: 3, y: 4 }
  q: Point = Point { x: 0, y: 0 }
  d: i64 = distance_sq(p, q)
  s: u64 = sum_to(u32(100))
  c: i64 = classify(d - i64(25))
  d == i64(25) && s == u64(4950) && c == i64(0) ? 0 | 1
}
`

func BenchmarkStagedPipeline(b *testing.B) {
	comp := New().WithSource("staged_bench.oak", stagedBenchSource)

	b.Run("parse", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			tree, err := comp.Parse().Get()
			if err != nil {
				b.Fatal(err)
			}
			if len(tree.Root.Statements) == 0 {
				b.Fatal("empty syntax tree")
			}
		}
	})

	b.Run("check", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			model, err := comp.Check().Get()
			if err != nil {
				b.Fatal(err)
			}
			if len(model.Tree.Root.Statements) == 0 {
				b.Fatal("empty checked program")
			}
		}
	})

	b.Run("lower", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			lowered, err := comp.Lower().Get()
			if err != nil {
				b.Fatal(err)
			}
			if len(lowered.Root.Statements) == 0 {
				b.Fatal("empty lowered program")
			}
		}
	})

	b.Run("emit_c", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			code, err := comp.EmitC().Get()
			if err != nil {
				b.Fatal(err)
			}
			if code == "" {
				b.Fatal("empty C output")
			}
		}
	})

	b.Run("emit_native_arm64", func(b *testing.B) {
		native := comp.WithTarget(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64})
		b.ReportAllocs()
		for b.Loop() {
			object, err := native.EmitNativeObject(asm.MachO).Get()
			if err != nil {
				b.Fatal(err)
			}
			if len(object) == 0 {
				b.Fatal("empty native object")
			}
		}
	})

	b.Run("emit_wasm", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			module, err := comp.EmitWasm().Get()
			if err != nil {
				b.Fatal(err)
			}
			if module.ByteValidation == nil {
				b.Fatal("missing Wasm validation")
			}
		}
	})
}
