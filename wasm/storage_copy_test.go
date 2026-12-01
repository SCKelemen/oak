package wasm

import (
	"bytes"
	"testing"

	"github.com/SCKelemen/oak/optir"
)

func TestWasmInlineTemplateCopy(t *testing.T) {
	// The template fits exactly. The final move rereads 15 bytes of the
	// preceding move to cover the one-byte tail, ending at the object bound.
	budget := 12
	f := function{
		inlineBudget: &budget,
		slots: map[optir.ValueID]storageSlot{
			1: {at: 0, size: 33, constant: true},
			2: {at: 48, size: 33},
			3: {at: 96, size: 32},
			4: {at: 144, size: 32, constant: true},
		},
	}
	var body binary
	for _, c := range []struct {
		dst, src optir.ValueID
		n        int
	}{
		{2, 1, 32}, {2, 1, 129}, {2, 1, 34}, {3, 1, 33}, {2, 4, 33},
		{1, 2, 33}, {2, 2, 33}, {1, 1, 33}, {2, 9, 33}, {9, 1, 33},
	} {
		if f.inlineTemplateCopy(&body, c.dst, c.src, c.n) || len(body) != 0 || budget != 12 {
			t.Fatalf("expanded unqualified copy %+v", c)
		}
	}
	if !f.inlineTemplateCopy(&body, 2, 1, 33) || budget != 0 {
		t.Fatal("expected three vector moves")
	}
	var want binary
	for _, offset := range []int32{0, 16, 17} {
		want.i32(48 + offset)
		want.i32(offset)
		want.op(0xfd, 0, 0, 0, 0xfd, 11, 0, 0)
	}
	if !bytes.Equal(body, want) || f.inlineTemplateCopy(&body, 2, 1, 33) {
		t.Fatalf("copy exceeded the object or instruction budget: %x", body)
	}
}

func TestWasmSmallCopyBudget(t *testing.T) {
	budget := 1
	f := function{
		inlineBudget: &budget,
		locals:       map[optir.ValueID]uint32{1: 0, 2: 1},
		types:        map[optir.ValueID]optir.Type{1: "u32", 2: "u32"},
	}
	op := optir.Operation{
		Code: optir.OpLinearCopy, Operands: []optir.ValueID{1, 2},
		Results:    []optir.Value{{ID: 3, Type: "()"}},
		Attributes: []optir.Attribute{{Name: optir.AttributeValue, Value: "16"}},
		Effects:    optir.LinearStorageEffects(optir.OpLinearCopy, "16"),
	}
	for i, move := range [][]byte{
		{0xfd, 0, 0, 0, 0xfd, 11, 0, 0}, // v128.load and v128.store
		{0x41, 16, 0xfc, 10, 0, 0},      // memory.copy once the budget is spent
	} {
		var body binary
		if err := f.storageOp(&body, op, nil); err != nil {
			t.Fatal(err)
		}
		want := append([]byte{0x20, 0, 0x20, 1}, move...)
		want = append(want, 0x41, 0) // Unit result
		if !bytes.Equal(body, want) || budget != 0 {
			t.Fatalf("copy %d: emitted %x, budget %d", i, body, budget)
		}
	}
}
