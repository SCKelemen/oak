package metal_test

import (
	"context"
	"encoding/binary"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/codegen/metal/gpu"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

func emitKernel(t *testing.T, source string) *metal.Result {
	t.Helper()
	p := parser.New(scanner.New(source))
	prog := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse errors: %v", errs)
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(prog)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("type errors: %v", errs)
	}
	res, err := metal.Emit(prog, tc)
	if err != nil {
		t.Fatalf("metal.Emit: %v", err)
	}
	return res
}

func TestMetalOOBStoreAndZeroLenAccess(t *testing.T) {
	source := `
write_oob: (gid: u32, dst: [*]u32): () (kernel) = {
  dst[gid] = u32(99)
}

read_into: (gid: u32, src: []u32, dst: [*]u32): () (kernel) = {
  dst[gid] = src[gid]
}
`
	res := emitKernel(t, source)
	t.Run("emits oak_load and oak_store without oak_check", func(t *testing.T) {
		wantStore := "oak_store(" + metal.Value("dst") + ", " + metal.Value("gid") + ", " + metal.Length("dst") + ", ((uint)99u), oak_fault);"
		if !strings.Contains(res.Source, wantStore) {
			t.Fatalf("expected oak_store %q for unchecked store:\n%s", wantStore, res.Source)
		}
		wantLoad := "oak_load(" + metal.Value("src") + ", " + metal.Value("gid") + ", " + metal.Length("src") + ", oak_fault)"
		if !strings.Contains(res.Source, wantLoad) {
			t.Fatalf("expected oak_load %q for unchecked load:\n%s", wantLoad, res.Source)
		}
		if strings.Contains(res.Source, "oak_check(") {
			t.Fatalf("unexpected legacy oak_check in emitted MSL:\n%s", res.Source)
		}
		if !strings.Contains(res.Source, "if (index >= len) { oak_raise(fault, 1u); return (T)0; }") {
			t.Fatalf("expected oak_load to return zero without dereferencing buf[0] on OOB/zero-len:\n%s", res.Source)
		}
		if !strings.Contains(res.Source, "if (index >= len) { oak_raise(fault, 1u); return; }") {
			t.Fatalf("expected oak_store to skip writing buf[0] on OOB/zero-len:\n%s", res.Source)
		}
	})

	t.Run("gpu execution", func(t *testing.T) {
		if reason := gpu.Available(); reason != "" {
			t.Skipf("Metal GPU unavailable (%s)", reason)
		}

		ctx := context.Background()
		if err := gpu.Check(ctx, res.Source); err != nil {
			t.Fatalf("emitted Metal source failed to compile on device: %v\n%s", err, res.Source)
		}

		// 1. OOB store: buffer has 2 elements [11, 22], grid launches 2 threads
		// writing at gid + 2. Both threads are out of bounds and must raise
		// fault 1 without overwriting dst[0].
		dst := make([]byte, 8)
		binary.LittleEndian.PutUint32(dst[0:4], 11)
		binary.LittleEndian.PutUint32(dst[4:8], 22)
		oobOnlySrc := `
oob_store: (gid: u32, dst: [*]u32): () (kernel) = {
  dst[gid + u32(2)] = u32(99)
}

zero_rw: (gid: u32, src: []u32, dst: [*]u32): () (kernel) = {
  v: u32 = src[gid]
  dst[gid] = v + u32(1)
}
`
		oobRes := emitKernel(t, oobOnlySrc)
		if err := gpu.Check(ctx, oobRes.Source); err != nil {
			t.Fatalf("oob Metal source failed to compile: %v\n%s", err, oobRes.Source)
		}
		run1, err := gpu.Run(ctx, oobRes.Source, oobRes.Kernels[0], 2, map[string]gpu.Arg{"dst": dst})
		if err != nil {
			t.Fatalf("gpu.Run(oob_store): %v", err)
		}
		if run1.Fault != 1 {
			t.Fatalf("oob_store fault = %d, want 1", run1.Fault)
		}
		gotDst := run1.Spans["dst"]
		if got0 := binary.LittleEndian.Uint32(gotDst[0:4]); got0 != 11 {
			t.Fatalf("oob_store corrupted dst[0]: got %d, want 11", got0)
		}
		if got1 := binary.LittleEndian.Uint32(gotDst[4:8]); got1 != 22 {
			t.Fatalf("oob_store corrupted dst[1]: got %d, want 22", got1)
		}

		// 2. Zero-length read & write: both src and dst have 0 elements.
		run2, err := gpu.Run(ctx, oobRes.Source, oobRes.Kernels[1], 1, map[string]gpu.Arg{
			"src": []byte{},
			"dst": []byte{},
		})
		if err != nil {
			t.Fatalf("gpu.Run(zero_rw): %v", err)
		}
		if run2.Fault != 1 {
			t.Fatalf("zero_rw fault = %d, want 1", run2.Fault)
		}
	})
}
