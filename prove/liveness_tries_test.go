package prove

import (
	"strings"
	"testing"
)

// The steps an exploration tries over the reachable states are bounded
// (docs/spec/125-verification.md section 2b). Every step value is tried at
// every reachable state, so a machine within the bounds on its step values
// and on its states could still ask for cases² tries: a u16 field set by a
// u16 payload asked for 65536 × 65536 legal calls and an edge for each,
// and `oak prove` neither ended nor stopped growing. Here a u8 field is
// set by a u8 payload, 256 states and 256 step values, 65,536 tries: past
// sixteen times the cases the liveness entry is open with the bound it met,
// and within it the entry is decided as before.
func TestExplorationBoundsTheStepsItTries(t *testing.T) {
	model := check(t, `Gate: protocol = {
  data { level: u8 }
  init { level: u8(9) }
  initial Idle
  set(to: u8): Idle -> Idle then { data.level = to }
  eventually Idle
}
`)
	for _, c := range []struct {
		cases  int
		status Status
		detail string
	}{
		{2048, Open, "eventually Idle: more than 32768 steps to try over the reachable states (raise --cases)"},
		{DefaultCases, Decided, "eventually Idle: holds on all 256 reachable states"},
	} {
		results, err := Theorems(model, c.cases)
		if err != nil {
			t.Fatal(err)
		}
		found := false
		for _, r := range results {
			if r.Name != "gate_live1" {
				continue
			}
			found = true
			if r.Status != c.status || !strings.HasPrefix(r.Detail, c.detail) {
				t.Errorf("cases %d: %s (%s), want %s (%s…)", c.cases, r.Status, r.Detail, c.status, c.detail)
			}
		}
		if !found {
			t.Errorf("cases %d: no row for gate_live1: %+v", c.cases, results)
		}
	}
}
