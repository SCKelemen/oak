package asm

import (
	"fmt"
	"reflect"
	"testing"
)

// TestObserveChecked holds the observer to what ObserveChecked says of it:
// it is handed every function CheckWithFacts is asked about with the
// checker's answer, the findings are the ones the checker gives without
// it, a unit that comes through Check is not handed over, and nothing is
// handed over once stop was called.
func TestObserveChecked(t *testing.T) {
	parse := func(declaration, body string) (*Function, func() []string) {
		unit, errors := ParseUnit("observe.oakasm", declaration+" = {\n"+body+"\n}\n")
		if len(errors) != 0 {
			t.Fatal(errors)
		}
		signature, err := parseSignature(declaration)
		if err != nil {
			t.Fatal(err)
		}
		function := unit.Functions[0]
		return function, func() []string { return CheckWithFacts(function, signature, nil, nil) }
	}
	sum, checkSum := parse("sum: (a: u32, b: u32) -> u32", "  bind w0 = a\n  bind w1 = b\n  add w0, w0, w1\n  ret")
	// A load of an element with no guard before it: the checker refuses.
	read, checkRead := parse("read: (v: []u32, i: u32) -> u32", "  bind x0, w1 = v\n  bind w2 = i\n  ldr w0, [x0, w2, uxtw #2]\n  ret")

	admittedAlone, refusedAlone := checkSum(), checkRead()
	if len(admittedAlone) != 0 || len(refusedAlone) == 0 {
		t.Fatalf("the test wants one function the checker admits and one it refuses, and has findings %v and %v", admittedAlone, refusedAlone)
	}

	var seen []string
	stop := ObserveChecked(func(fn *Function, admitted bool) {
		seen = append(seen, fmt.Sprintf("%s %t", fn.Name, admitted))
	})
	admitted, refused := checkSum(), checkRead()
	signature, err := parseSignature("sum: (a: u32, b: u32) -> u32")
	if err != nil {
		t.Fatal(err)
	}
	Check(sum, signature, nil) // a hand-written unit's door: not observed
	stop()
	checkSum()
	checkRead()

	if want := []string{sum.Name + " true", read.Name + " false"}; !reflect.DeepEqual(seen, want) {
		t.Errorf("the observer saw %v, want %v", seen, want)
	}
	if !reflect.DeepEqual(admitted, admittedAlone) || !reflect.DeepEqual(refused, refusedAlone) {
		t.Errorf("the findings with an observer are %v and %v, and without one %v and %v", admitted, refused, admittedAlone, refusedAlone)
	}
}
