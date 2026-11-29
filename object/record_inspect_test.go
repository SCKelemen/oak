package object

import "testing"

// A record prints its fields in name order, on every call: Fields is a Go
// map, and `oak prove` prints a counterexample's records through Inspect,
// so a row over a record of several fields used to differ from one run of
// the same command to the next.
func TestRecordInspectPrintsFieldsInNameOrder(t *testing.T) {
	record := &Record{
		Fields: map[string]Object{
			"gamma": &Integer{Value: 3},
			"alpha": &Boolean{Value: true},
			"delta": &ADTValue{TypeName: "Valve", Variant: "Open"},
			"beta": &Record{Fields: map[string]Object{
				"y": &Integer{Value: 5},
				"x": &Integer{Value: 4},
			}},
		},
		// The written order of a literal is not the printed order: two
		// equal records print alike however each was built.
		Order: []string{"gamma", "alpha", "delta", "beta"},
	}
	const want = "{alpha: true, beta: {x: 4, y: 5}, delta: Valve.Open, gamma: 3}"
	for run := 0; run < 200; run++ {
		if got := record.Inspect(); got != want {
			t.Fatalf("call %d: Inspect() = %s, want %s", run, got, want)
		}
	}
	if got := (&Record{}).Inspect(); got != "{}" {
		t.Fatalf("empty record: Inspect() = %s, want {}", got)
	}
}
