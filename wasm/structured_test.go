package wasm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/optir"
)

func structuredConstant(value string) FunctionInput {
	function := optir.Function{Name: "constant", Results: []optir.Type{"u32"}, Body: optir.Region{
		Nodes: []optir.Node{{Operation: &optir.Operation{Code: optir.OpConstInt,
			Results:    []optir.Value{{ID: 1, Type: "u32"}},
			Attributes: []optir.Attribute{{Name: optir.AttributeValue, Value: value}},
		}}}, Yield: []optir.ValueID{1},
	}}
	cfg, err := optir.Project(function)
	if err != nil {
		panic(err)
	}
	return FunctionInput{Structured: function, CFG: cfg}
}

func TestStructuredInputBindsExactCFG(t *testing.T) {
	input := structuredConstant("7")
	want, err := Emit([]optir.CFG{input.CFG})
	if err != nil {
		t.Fatal(err)
	}
	got, err := EmitStructured([]FunctionInput{input})
	if err != nil {
		t.Fatal(err)
	}
	if string(got.Bytes) != string(want.Bytes) {
		t.Fatal("structured authority changed an established direct encoding")
	}
	input.CFG.Blocks[0].Operations[0].Attributes[0].Value = "8"
	if module, err := EmitStructured([]FunctionInput{input}); err == nil || len(module.Bytes) != 0 || !strings.Contains(err.Error(), "disagrees") {
		t.Fatal("mismatched structured/CFG pair was admitted", err)
	}
}

func TestStructuredInputRejectsSharedOrDeepControl(t *testing.T) {
	shared := &optir.If{}
	function := optir.Function{Name: "shared", Body: optir.Region{Nodes: []optir.Node{{If: shared}, {If: shared}}}}
	if module, err := EncodeStructuredCandidate([]FunctionInput{{Structured: function}}); err == nil || len(module.Bytes) != 0 || !strings.Contains(err.Error(), "shared or cyclic") {
		t.Fatal("shared structured control reached recursive validation", err)
	}

	region := optir.Region{}
	for i := 0; i <= maxStructuredControlDepth; i++ {
		branch := &optir.If{Then: region}
		region = optir.Region{Nodes: []optir.Node{{If: branch}}}
	}
	function = optir.Function{Name: "deep", Body: region}
	if module, err := EncodeStructuredCandidate([]FunctionInput{{Structured: function}}); err == nil || len(module.Bytes) != 0 || !strings.Contains(err.Error(), "depth") {
		t.Fatal("deep structured control reached recursive validation", err)
	}
}

// OptIR permits extension operations. Even when Unit has no Wasm result
// carrier, the backend must check each deferred definition against its profile.
func TestWasmDiscardedUnitChecksDeferredOperations(t *testing.T) {
	for _, tc := range []struct {
		name       string
		code       string
		attributes []optir.Attribute
		wantError  string
	}{
		{"unit", optir.OpConstUnit, nil, ""},
		{"extension", "extension.unit", nil, "unsupported operation"},
		{"attribute", optir.OpConstUnit, []optir.Attribute{{Name: "extra", Value: "1"}}, "unexpected attributes"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			loop := func(condition optir.ValueID, body optir.Region) optir.Node {
				return optir.Node{While: &optir.While{Condition: optir.Region{
					Nodes: []optir.Node{{Operation: &optir.Operation{Code: optir.OpConstBool,
						Results:    []optir.Value{{ID: condition, Type: optir.TypeBool}},
						Attributes: []optir.Attribute{{Name: optir.AttributeValue, Value: "false"}}}}},
					Yield: []optir.ValueID{condition},
				}, Body: body}}
			}
			function := optir.Function{Name: "unit", Results: []optir.Type{"()"}, Body: optir.Region{
				Nodes: []optir.Node{
					loop(1, optir.Region{Nodes: []optir.Node{loop(2, optir.Region{})}}),
					{Operation: &optir.Operation{Code: tc.code, Results: []optir.Value{{ID: 3, Type: "()"}}, Attributes: tc.attributes}},
					{Operation: &optir.Operation{Code: optir.OpCopy, Results: []optir.Value{{ID: 4, Type: "()"}}, Operands: []optir.ValueID{3}}},
				}, Yield: []optir.ValueID{4},
			}}
			cfg, err := optir.Project(function)
			if err != nil {
				t.Fatal(err)
			}
			check := func(t *testing.T, m Module, err error) {
				t.Helper()
				if tc.wantError == "" {
					if err != nil || m.ByteValidation == nil {
						t.Fatalf("valid Unit copy refused: %v", err)
					}
				} else if err == nil || !strings.Contains(err.Error(), tc.wantError) || len(m.Bytes) != 0 {
					t.Fatalf("wanted %q and no module, got %v (%d bytes)", tc.wantError, err, len(m.Bytes))
				}
			}
			t.Run("raw", func(t *testing.T) {
				m, err := Emit([]optir.CFG{cfg})
				check(t, m, err)
			})
			t.Run("structured", func(t *testing.T) {
				m, err := EmitStructured([]FunctionInput{{Structured: function, CFG: cfg}})
				check(t, m, err)
			})
		})
	}
}
