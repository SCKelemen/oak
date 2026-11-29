package wasm

import (
	"bytes"
	"slices"
	"testing"

	"github.com/SCKelemen/oak/optir"
)

func TestWasmVectorInlinePlan(t *testing.T) {
	// shift(or(b, a), 4), with the operands reversed from parameter order.
	or := optir.Operation{Code: optir.OpLinearSIMD, Results: []optir.Value{{ID: 4, Type: "v128"}},
		Operands: []optir.ValueID{2, 1}, Attributes: []optir.Attribute{{Name: optir.AttributeValue, Value: "or_u8x16"}}}
	count := optir.Operation{Code: optir.OpConstInt, Results: []optir.Value{{ID: 5, Type: "u32"}},
		Attributes: []optir.Attribute{{Name: optir.AttributeValue, Value: "4"}}}
	shift := optir.Operation{Code: optir.OpLinearSIMD, Results: []optir.Value{{ID: 6, Type: "v128"}},
		Operands: []optir.ValueID{4, 5}, Attributes: []optir.Attribute{{Name: optir.AttributeValue, Value: "shr_u8x16"}},
		Effects: []optir.Effect{optir.EffectTrap}}
	leaf := func(ops ...optir.Operation) *function {
		entry := optir.Block{ID: 1, Parameters: []optir.Value{{ID: 1, Type: "v128"}, {ID: 2, Type: "v128"}, {ID: 3, Type: "u32"}},
			Operations: ops, Terminator: optir.Terminator{Kind: optir.TerminatorReturn, Values: []optir.ValueID{6}}}
		f := shapeTestFunction(optir.CFG{Entry: 1, Blocks: []optir.Block{entry}, Results: []optir.Type{"v128"}})
		f.structured = &optir.Function{}
		f.types = map[optir.ValueID]optir.Type{1: "v128", 2: "v128", 3: "u32", 4: "v128", 5: "u32", 6: "v128"}
		return f
	}
	f := leaf(or, count, shift)
	f.vectorLeaf = f.vectorExpression()
	want := []vectorInstruction{{0x20, 1}, {0x20, 0}, {0xfd, 80}, {0x41, 4}, {0xfd, 109}}
	if !slices.Equal(f.vectorLeaf, want) {
		t.Fatalf("vector expression %v, want %v", f.vectorLeaf, want)
	}
	call := optir.Operation{Operands: []optir.ValueID{11, 12, 13}}
	budget := len(want)
	caller := function{locals: map[optir.ValueID]uint32{11: 7, 12: 1, 13: 3}, inlineBudget: &budget}
	var body binary
	caller.stackDefinitions = map[optir.ValueID]optir.Operation{13: count}
	if caller.emitVectorCall(&body, call, f) {
		t.Fatal("inline discarded unevaluated argument")
	}
	caller.stackDefinitions = nil
	if !caller.emitVectorCall(&body, call, f) || !bytes.Equal(body, []byte{0x20, 1, 0x20, 7, 0xfd, 80, 0x41, 4, 0xfd, 109}) {
		t.Fatalf("wrong SIMD call expansion %x", body)
	}
	if budget != 0 || caller.emitVectorCall(&body, call, f) {
		t.Fatal("exceeded module budget")
	}
	for name, change := range map[string]func(*function){
		"dynamic shift": func(f *function) { f.entry.Operations[2].Operands = []optir.ValueID{4, 3} },
		"discarded trap": func(f *function) {
			f.entry.Operations[1].Attributes = []optir.Attribute{{Name: optir.AttributeValue, Value: "8"}}
			f.entry.Terminator.Values = []optir.ValueID{4}
		},
		"shared computation": func(f *function) {
			f.entry.Operations[2] = or
			f.entry.Operations[2].Results = shift.Results
			f.entry.Operations[2].Operands = []optir.ValueID{4, 4}
		},
		"entry guard": func(f *function) { f.entry.Parameters[2].Type = "u8" },
		"view check": func(f *function) {
			f.entry.Operations = append(f.entry.Operations, optir.Operation{Code: optir.OpViewCheck})
		},
		"raw CFG": func(f *function) { f.structured = nil },
	} {
		t.Run(name, func(t *testing.T) {
			f := leaf(or, count, shift)
			change(f)
			if got := f.vectorExpression(); got != nil {
				t.Fatalf("unexpected inline plan %v", got)
			}
		})
	}
}
