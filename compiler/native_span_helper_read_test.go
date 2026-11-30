package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// Public helpers preserve their call boundaries through frontend inlining.
// The native callers then expand them against the overlapping actual span.
const nativeSpanHelperReads = `
Table: type = struct { cells: [3]u32, pad: u64, extra: u64 }
pub read: (r: Table, m: [*]u32, k: u32): u32 = r.cells[0] + m[k]
pub write_one: (r: Table, m: [*]u32, k: u32): () { m[k] = r.cells[0] + 1 }
pub write_pair: (r: Table, m: [*]u32): () {
    before: u32 = r.cells[0]
    m[0] = before + 10
    m[1] = before + 11
}
pub pair_caller: (r: Table, m: [*]u32): () { write_pair(r, m) }
pub write_then_read: (r: Table, m: [*]u32): u32 { m[0] = 90; r.cells[0] }
pub read_caller: (r: Table, m: [*]u32): u32 { read(r, m, 1) }
pub write_caller: (r: Table, m: [*]u32): () { write_one(r, m, 1) }
pub snapshot_caller: (r: Table, m: [*]u32): u32 { write_then_read(r, m) }
main: (): i32 {
    local: Table
    local.cells[0] = 6
    local.cells[1] = 5
    assert(read_caller(local, span(&local.cells)) == u32(11))
    write_caller(local, span(&local.cells))
    assert(local.cells[1] == u32(7))
    pair_caller(local, span(&local.cells))
    assert(local.cells[0] == u32(16) && local.cells[1] == u32(17))
    assert(snapshot_caller(local, span(&local.cells)) == u32(16))
    assert(local.cells[0] == u32(90))
    42
}`

func TestNativeSpanHelperReads(t *testing.T) {
	model, err := nativeShapeModel("span_helper.oak", nativeSpanHelperReads)
	if err != nil {
		t.Fatal(err)
	}
	covered := map[string]bool{"read_caller": false, "write_caller": false, "pair_caller": false, "snapshot_caller": false}
	for _, fn := range model.AsmFunctions {
		if _, ok := covered[fn.Name]; !ok {
			continue
		}
		covered[fn.Name] = true
		for _, item := range fn.Items {
			if ins, ok := item.(asm.Instruction); ok && ins.Mnemonic == "bl" {
				t.Fatalf("%s did not expand its helper: %s", fn.Name, ins)
			}
		}
		if v := model.NativeVerdicts[fn.Name]; v.Kind != asm.VerdictProven {
			t.Fatalf("%s: %s %s", fn.Name, v.Kind, v.Message)
		}
	}
	for name, ok := range covered {
		if !ok {
			t.Errorf("%s is missing from the native units", name)
		}
	}
}

func TestE2ENativeSpanHelperReads(t *testing.T) {
	requireDarwinArm64Host(t)
	comp := New().WithSource("span_helper.oak", nativeSpanHelperReads)
	_, exit, abnormal := buildAndRunFrom(t, "span_helper_c", comp)
	if abnormal || exit != 42 {
		t.Fatalf("C exit %d, abnormal %t", exit, abnormal)
	}
	t.Setenv("OAK_NATIVE_ONLY", "read_caller,write_caller,pair_caller,snapshot_caller")
	_, exit, abnormal = buildAndRunFrom(t, "span_helper_native", comp.WithNativeBodies().WithNativeAsm())
	if abnormal || exit != 42 {
		t.Fatalf("native exit %d, abnormal %t", exit, abnormal)
	}
}
