package main

import (
	"fmt"
	"math"
	"testing"
)

func TestOakVerdictFieldsHaveWireWidths(t *testing.T) {
	for _, line := range []string{
		"-1 0 0 1 0", "0 -1 0 1 0", "0 8 0 1 0", "0 0 -1 1 0",
		"0 0 0 -1 0", "0 0 0 2 0", "0 0 0 1 -1", "0 0 0 1 2 0",
		fmt.Sprintf("0 0 0 1 %d", math.MaxInt), "0 1 0 1 1 -1", "0 1 0 1 1 4294967296",
	} {
		if _, _, err := parseOakVerdict(line); err == nil {
			t.Errorf("accepted invalid solver record %q", line)
		}
	}
	v, i, err := parseOakVerdict("2 1 17 1 2 0 4294967295 leaf")
	if err != nil || i != 2 || v.Status != 1 || v.Nodes != 17 || !v.Lowered || len(v.Vars) != 2 || v.Vars[1] != math.MaxUint32 || len(v.LeafNames) != 1 {
		t.Fatalf("valid solver record: %+v, %d, %v", v, i, err)
	}
}
