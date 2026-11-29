package asm

import "testing"

func TestLoopReadChoiceCoversEveryTrappingPath(t *testing.T) {
	one := constTerm(1, 1)
	zero := constTerm(0, 32)
	guard := cmpTerm("hi", paramTerm("at", 32), zero)
	i := paramTerm("i", 32)
	size := paramTerm("length", 32)
	old := selectTerm("entry", i, 32)
	live := selectTerm("iteration", i, 32)
	index := iteTerm(guard, live, old)
	machine := cmpTerm("hs", index, size)
	oldTrap := cmpTerm("hs", old, size)
	liveTrap := cmpTerm("hs", live, size)
	source := iteTerm(guard, liveTrap, oldTrap)
	if !trapPathsUnderReadChoice(one, machine, source, guard) {
		t.Fatal("equivalent bounds checks using both memory versions")
	}
	for _, check := range []struct {
		name   string
		source *term
	}{
		{"missing entry trap", conjoin(guard, liveTrap)},
		{"missing live trap", conjoin(notTerm(guard), oldTrap)},
		{"compares wrong index", iteTerm(guard, oldTrap, liveTrap)},
	} {
		t.Run(check.name, func(t *testing.T) {
			if trapPathsUnderReadChoice(one, machine, check.source, guard) {
				t.Fatal("extra machine trap was admitted")
			}
		})
	}
}
