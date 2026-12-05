package wasm

import (
	"fmt"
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

// Use the maximum module size of the core Wasm profile. A chain and a ring
// differ by a single edge but require different instructions at every site.
func BenchmarkPlanTailCalls(b *testing.B) {
	for _, shape := range []string{"chain", "ring"} {
		b.Run(shape, func(b *testing.B) {
			const count = 128
			functions := make([]*function, count)
			for i := range functions {
				name := fmt.Sprintf("f%d", i)
				body := optir.Region{}
				if i+1 < count || shape == "ring" {
					body = tailCallRegion(fmt.Sprintf("f%d", (i+1)%count), 1)
				}
				functions[i] = &function{cfg: optir.CFG{Name: name}, structured: &optir.Function{Body: body}}
			}
			b.ReportAllocs()
			for b.Loop() {
				for _, f := range functions {
					f.tailCalls = nil
				}
				if planTailCalls(functions) != (shape == "ring") {
					b.Fatal("incorrect Wasm profile")
				}
			}
		})
	}
}

func tailCallRegion(callee string, result optir.ValueID) optir.Region {
	return optir.Region{
		Nodes: []optir.Node{{Operation: &optir.Operation{
			Code: optir.OpCall, Effects: []optir.Effect{optir.EffectCall},
			Attributes: []optir.Attribute{{Name: optir.AttributeCallee, Value: callee}},
			Results:    []optir.Value{{ID: result, Type: "i32"}},
		}}},
		Yield: []optir.ValueID{result},
	}
}

func TestTailCallEdgesInsideComponents(t *testing.T) {
	result := optir.Value{ID: 3, Type: "i32"}
	choice := optir.Region{Nodes: []optir.Node{{If: &optir.If{
		Then: tailCallRegion("back", 1), Else: tailCallRegion("exit", 2), Results: []optir.Value{result},
	}}}, Yield: []optir.ValueID{3}}
	inputs := []struct {
		name   string
		body   optir.Region
		marked optir.ValueID
	}{
		{"entry", tailCallRegion("choose", 1), 0},
		{"choose", choice, 1},
		{"back", tailCallRegion("choose", 1), 1},
		{"exit", optir.Region{}, 0},
		{"self", tailCallRegion("self", 1), 1},
	}
	var functions []*function
	for _, in := range inputs {
		functions = append(functions, &function{cfg: optir.CFG{Name: in.name}, structured: &optir.Function{Body: in.body}})
	}
	if !planTailCalls(functions) {
		t.Fatal("missing tail-call profile")
	}
	for i, f := range functions {
		want := inputs[i].marked
		if want == 0 && len(f.tailCalls) != 0 || want != 0 && (len(f.tailCalls) != 1 || !f.tailCalls[want]) {
			t.Errorf("%s marked %v, expected site %d", f.cfg.Name, f.tailCalls, want)
		}
	}
}

func TestTailCallSCCZeroDoesNotMatchLeaf(t *testing.T) {
	// A single caller in SCC 0 tail-calling a leaf function (which has no tail
	// sites and is therefore absent from the SCC map) must not match group 0 == 0.
	functions := []*function{
		{cfg: optir.CFG{Name: "caller"}, structured: &optir.Function{Body: tailCallRegion("leaf", 1)}},
		{cfg: optir.CFG{Name: "leaf"}, structured: &optir.Function{Body: optir.Region{}}},
	}
	if planTailCalls(functions) {
		t.Fatalf("acyclic tail call to leaf falsely enabled tail-call profile: %v", functions[0].tailCalls)
	}
	if len(functions[0].tailCalls) != 0 {
		t.Fatalf("caller marked %v, want none", functions[0].tailCalls)
	}
}

func BenchmarkEmitStructuredTailRing(b *testing.B) {
	const count = 128
	inputs := make([]FunctionInput, count)
	for i := range inputs {
		f := optir.Function{Name: fmt.Sprintf("f%d", i), Results: []optir.Type{"i32"},
			Body: tailCallRegion(fmt.Sprintf("f%d", (i+1)%count), 1)}
		cfg, err := optir.Project(f)
		if err != nil {
			b.Fatal(err)
		}
		inputs[i] = FunctionInput{Structured: f, CFG: cfg}
	}
	b.ReportAllocs()
	for b.Loop() {
		module, err := EmitStructured(inputs)
		if err != nil || module.Profile != TailCallProfile {
			b.Fatalf("emit tail ring: profile=%s err=%v", module.Profile, err)
		}
	}
}
