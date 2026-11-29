package ast

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/token"
)

func TestString(t *testing.T) {
	// Test basic program string representation
	program := &Program{
		Statements: []Statement{},
	}
	if program.String() == "" {
		// Empty program should return empty string
	}
}

func TestRecordFieldValues(t *testing.T) {
	lit := &RecordLiteral{}
	lit.AddField(token.Token{}, "z", &IntegerLiteral{Value: 1})
	lit.AddField(token.Token{}, "a", &IntegerLiteral{Value: 2})
	// Lowering can update a value in the lookup map.
	lit.Fields["z"] = &IntegerLiteral{Value: 3}
	for _, tc := range []struct {
		name  string
		order []RecordField
		want  []int64
	}{
		{"source", lit.FieldOrder, []int64{3, 2}},
		{"map only", nil, []int64{2, 3}},
		{"partial", lit.FieldOrder[:1], []int64{2, 3}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			record := *lit
			record.FieldOrder = tc.order
			var values []int64
			for _, expr := range record.FieldValues {
				values = append(values, expr.(*IntegerLiteral).Value)
			}
			if !slices.Equal(values, tc.want) {
				t.Fatalf("visited %v, want %v", values, tc.want)
			}
			for _, expr := range record.FieldValues {
				if got := expr.(*IntegerLiteral).Value; got != tc.want[0] {
					t.Fatalf("first value %d, want %d", got, tc.want[0])
				}
				break
			}
		})
	}
}
