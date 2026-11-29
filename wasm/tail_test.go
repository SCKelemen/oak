package wasm

import (
	"testing"

	"github.com/SCKelemen/oak/optir"
)

func TestTailCallPreservesContinuation(t *testing.T) {
	call := optir.Node{Operation: &optir.Operation{Code: optir.OpCall, Results: []optir.Value{{ID: 1}, {ID: 2}}}}
	alias := optir.Node{Operation: &optir.Operation{Code: optir.OpCopy, Results: []optir.Value{{ID: 3}}, Operands: []optir.ValueID{1}}}
	check := optir.Node{Operation: &optir.Operation{Code: optir.OpAssert}}
	for _, tt := range []struct {
		name  string
		nodes []optir.Node
		yield []optir.ValueID
		tail  bool
	}{
		{"ordered aliases", []optir.Node{call, alias}, []optir.ValueID{3, 2}, true},
		{"reordered aliases", []optir.Node{call, alias}, []optir.ValueID{2, 3}, false},
		{"duplicated leaf", []optir.Node{call}, []optir.ValueID{1, 1}, false},
		{"dropped leaf", []optir.Node{call}, []optir.ValueID{1}, false},
		{"post-call check", []optir.Node{call, check}, []optir.ValueID{1, 2}, false},
	} {
		t.Run(tt.name, func(t *testing.T) {
			found := false
			findTailCalls(optir.Region{Nodes: tt.nodes}, tt.yield, func(optir.Operation) { found = true })
			if found != tt.tail {
				t.Fatalf("tail = %t, want %t", found, tt.tail)
			}
		})
	}
}
