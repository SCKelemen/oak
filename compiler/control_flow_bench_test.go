package compiler

import (
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

// Measure source-to-artifact latency. In the join chain each arm depends on
// a different input bit and each join feeds the next one.
func BenchmarkControlFlowEmission(b *testing.B) {
	var source strings.Builder
	source.WriteString("mix: (x: u32): u32 {\n  acc: u32 = x\n")
	for i := range 12 {
		fmt.Fprintf(&source, "  acc = (x & u32(%d)) == u32(0) ? acc + u32(%d) | acc ^ u32(%d)\n", 1<<i, i+1, 3*i+1)
	}
	source.WriteString("  acc\n}\n")
	maps, err := os.ReadFile("../benchmarks/native/map_add.oak")
	if err != nil {
		b.Fatal(err)
	}
	for _, fixture := range []struct{ name, source string }{
		{"joins", source.String()},
		{"maps", string(maps)},
	} {
		b.Run("arm64/"+fixture.name, func(b *testing.B) {
			comp := New().WithSource(fixture.name+".oak", fixture.source).
				WithTarget(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64})
			b.ReportAllocs()
			for b.Loop() {
				object, err := comp.EmitNativeObject(asm.MachO).Get()
				if err != nil || len(object) == 0 {
					b.Fatalf("emit ARM64 object: %v", err)
				}
			}
		})
	}
	for _, fixture := range []struct{ name, source string }{
		{"joins", source.String()},
		{"loop", wasmStackSource},
	} {
		b.Run("wasm/"+fixture.name, func(b *testing.B) {
			comp := New().WithSource(fixture.name+".oak", fixture.source)
			b.ReportAllocs()
			for b.Loop() {
				module, err := comp.EmitWasm().Get()
				if err != nil || module.ByteValidation == nil {
					b.Fatalf("emit Wasm module: %v", err)
				}
			}
		})
	}
}
