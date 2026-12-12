package ast

import (
	"fmt"
	"reflect"
	"testing"
	"time"

	"github.com/SCKelemen/oak/token"
)

// placesOfTheOrder lists, for each entry of the literal's written order,
// whether a walk that asks OrderedPlaces is handed the entry's value, and
// checks that it is handed every other field of the entry.
func placesOfTheOrder(t *testing.T, literal *RecordLiteral) []bool {
	t.Helper()
	v := reflect.ValueOf(literal).Elem()
	places, ordered := OrderedPlaces(v, recordOrderIndex)
	if !ordered {
		t.Fatal("OrderedPlaces does not know the written order of a record literal")
	}
	values := make([]bool, len(literal.FieldOrder))
	handed := 0
	for place := range places {
		handed++
		for j := range literal.FieldOrder {
			if place.CanAddr() && place.Addr().Interface() == any(&literal.FieldOrder[j].Value) {
				values[j] = true
			}
		}
	}
	want := len(literal.FieldOrder) * (recordFieldReflectType.NumField() - 1)
	for _, value := range values {
		if value {
			want++
		}
	}
	if handed != want {
		t.Errorf("OrderedPlaces handed %d places of %d entries, want %d: every field of an entry but a value the map holds", handed, len(literal.FieldOrder), want)
	}
	return values
}

// A walk by reflection is at the value of a record literal's field once:
// through the map, where it reads the map in the order of its keys, or
// through the written order, where the map holds nothing else. Each walk
// went through both, was at a value nested n deep 2^n times, and counted
// twice what it counted (requests note, D109).
func TestAWalkIsToldWhereARecordFieldIsHeldTwice(t *testing.T) {
	name := func(value string) *Identifier { return &Identifier{Value: value} }
	parsed := func() *RecordLiteral {
		literal := &RecordLiteral{}
		literal.AddField(token.Token{}, "x", name("a"))
		literal.AddField(token.Token{}, "y", name("b"))
		return literal
	}
	shared := name("s")
	for _, tt := range []struct {
		name    string
		literal *RecordLiteral
		repeats bool   // the map holds nothing the order does not
		values  []bool // the ordered values a walk through the map is still handed
	}{
		{"as the parser makes it", parsed(), true, []bool{false, false}},
		{"two nodes for a field", func() *RecordLiteral {
			literal := parsed()
			literal.Fields["x"] = name("a")
			return literal
		}(), false, []bool{true, false}},
		{"built with the map alone", &RecordLiteral{Fields: map[string]Expression{"x": name("a")}}, false, nil},
		{"a field only the order has", func() *RecordLiteral {
			literal := parsed()
			delete(literal.Fields, "y")
			return literal
		}(), true, []bool{false, true}},
		{"a field only the map has", func() *RecordLiteral {
			literal := parsed()
			literal.Fields["z"] = name("c")
			return literal
		}(), false, []bool{false, false}},
		{"a name the order repeats", &RecordLiteral{
			Fields:     map[string]Expression{"x": shared, "z": name("c")},
			FieldOrder: []RecordField{{Name: "x", Value: shared}, {Name: "x", Value: shared}},
		}, false, []bool{false, false}},
		{"no field at all", &RecordLiteral{}, false, nil},
	} {
		t.Run(tt.name, func(t *testing.T) {
			v := reflect.ValueOf(tt.literal).Elem()
			if got := MapRepeatsOrder(v, recordFieldsIndex); got != tt.repeats {
				t.Errorf("MapRepeatsOrder = %v, want %v", got, tt.repeats)
			}
			if MapRepeatsOrder(v, recordOrderIndex) {
				t.Error("MapRepeatsOrder is true of a field that is not the map")
			}
			if _, ordered := OrderedPlaces(v, recordFieldsIndex); ordered {
				t.Error("OrderedPlaces takes the map for the written order")
			}
			values := placesOfTheOrder(t, tt.literal)
			if !reflect.DeepEqual(values, tt.values) && (len(values) != 0 || len(tt.values) != 0) {
				t.Errorf("the ordered values a walk is handed: %v, want %v", values, tt.values)
			}
			for j := range tt.literal.FieldOrder {
				if got := tt.literal.HeldOnce(j); got == values[j] {
					t.Errorf("HeldOnce(%d) = %v where a walk is handed the value: %v", j, got, values[j])
				}
			}
		})
	}
	// Another node of the tree is no record literal.
	other := reflect.ValueOf(&InfixExpression{}).Elem()
	for i := 0; i < other.NumField(); i++ {
		if _, ordered := OrderedPlaces(other, i); ordered || MapRepeatsOrder(other, i) {
			t.Errorf("field %d of an infix expression is read as a view of a record literal", i)
		}
	}
}

// The rename of a body's uses is at the value of a record literal's field
// once: it ends on a literal nested forty deep, where a walk through both
// views of a literal is at the innermost value 2^40 times.
func TestTheRenameOfUsesIsAtARecordFieldOnce(t *testing.T) {
	innermost := &Identifier{Value: "seed"}
	var value Expression = innermost
	for i := 0; i <= 40; i++ {
		literal := &RecordLiteral{TypeName: &Identifier{Value: fmt.Sprintf("T%d", i)}}
		literal.AddField(token.Token{}, "a", value)
		value = literal
	}
	done := make(chan struct{})
	go func() {
		defer close(done)
		renameUses(reflect.ValueOf(&value).Elem(), "seed", "sown", false)
	}()
	select {
	case <-done:
	case <-time.After(20 * time.Second):
		t.Fatal("the rename of a literal nested 41 deep has not ended after 20 seconds: it goes through both views of a record literal")
	}
	if innermost.Value != "sown" {
		t.Errorf("the innermost value is named %s after the rename, want sown", innermost.Value)
	}
}
