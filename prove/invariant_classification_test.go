package prove

import "testing"

// F7: a theorem is universal whatever its parameters are named or how they
// are ordered. Only an explicit `invariant` declaration has reachable-state
// semantics, and its parameter order does not change its verdict
// (docs/spec/125-verification.md section 2a).
func TestTheoremAndInvariantClassification(t *testing.T) {
	src := `
Ring: protocol = {
  data { buf: [4]u8, head: u32, len: u32 }
  init { buf: [4]u8{ 0, 0, 0, 0 }, head: u32(0), len: u32(0) }
  initial Ready
  push: Ready -> Ready when data.len < u32(4) then { data.buf[data.len] = u8(1); data.len = data.len + u32(1) }
  pop: Ready -> Ready when data.len > u32(0) then { data.len = data.len - u32(1) }
}
universal: theorem (s: RingState, d: RingData) { d.len <= u32(4) }
universal_reordered: theorem (d: RingData, s: RingState) { d.len <= u32(4) }
universal_renamed: theorem (state: RingState, data: RingData) { data.len <= u32(4) }
reachable: invariant (s: RingState, d: RingData) { d.len <= u32(4) }
reachable_reordered: invariant (d: RingData, s: RingState) { d.len <= u32(4) }
main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	got := map[string]Result{}
	for _, r := range results {
		got[r.Name] = r
	}
	for _, name := range []string{"universal", "universal_reordered", "universal_renamed"} {
		r, ok := got[name]
		if !ok {
			t.Fatalf("missing theorem %s", name)
		}
		if r.Status != Refuted || r.Invariant {
			t.Fatalf("%s must be a refuted universal theorem: %+v", name, r)
		}
		if _, generated := got[name+BaseSuffix]; generated {
			t.Fatalf("a universal theorem must not get invariant obligations: %s", name)
		}
	}
	for _, name := range []string{"reachable", "reachable_reordered"} {
		r, ok := got[name]
		if !ok {
			t.Fatalf("missing invariant %s", name)
		}
		if r.Status != Decided || !r.Invariant {
			t.Fatalf("%s must be a decided protocol invariant: %+v", name, r)
		}
		for _, suffix := range []string{BaseSuffix, StepSuffix} {
			obligation, ok := got[name+suffix]
			if !ok || obligation.Status != Decided {
				t.Fatalf("%s%s must be decided: %+v", name, suffix, obligation)
			}
		}
	}
}

// Parameter names and order cannot change a universal theorem's verdict.
func TestTheoremParameterOrderDoesNotChangeVerdict(t *testing.T) {
	src := `
Ring: protocol = {
  data { len: u32 }
  init { len: u32(0) }
  initial Ready
  push: Ready -> Ready when data.len < u32(4) then { data.len = data.len + u32(1) }
}
first: theorem (s: RingState, d: RingData) { d.len <= u32(4) }
second: theorem (d: RingData, s: RingState) { d.len <= u32(4) }
third: theorem (data: RingData, state: RingState) { data.len <= u32(4) }
main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	status := map[string]Status{}
	for _, r := range results {
		status[r.Name] = r.Status
	}
	for _, name := range []string{"first", "second", "third"} {
		if status[name] != Refuted {
			t.Fatalf("%s: status = %s, want refuted", name, status[name])
		}
	}
}
