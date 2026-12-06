package explore

import (
	"fmt"
	"strings"
	"testing"
)

// driverBinders are names the explorer's driver gives its parameters and
// locals (emit_oak.go). The test declares each as a global of the program.
var driverBinders = []string{
	"action", "at", "av", "base", "bfs_nanos", "buf", "cand", "cap", "cur",
	"cur_d", "cur_depth", "cur_id", "cur_tag", "d0", "depth", "digest",
	"digest_sum", "digest_xor", "edge_act", "edge_cap", "edge_from",
	"edge_to", "enabled", "found", "fp", "got", "h", "head", "ht", "ht_cap",
	"ht_mask", "i", "idx", "j", "k", "live_bits", "mask", "max_depth",
	"max_states", "n", "n_edges", "n_states", "n_transitions", "nbuf", "nd",
	"ndepth", "need_grow", "new_cap", "new_id", "ns", "ok", "out", "packed",
	"parent", "part", "pos", "pv", "pw", "rank", "s0", "slot", "states",
	"stop_now", "t", "t_start", "target", "tbl", "total", "truncated", "ts",
	"v", "val", "w0", "x", "z",
}

// The explorer's driver is Oak text that is compiled with the program, in
// its package (compiler.ParseDriver). Its parameters and locals were
// spelled as the emitter writes them, so a global `buf`, `run` or `i` of the
// program was a second declaration in scope; and its conversions were
// spellings, so beside a refinement `u64` of the program, `u64(h)` was the
// refinement's construction. Either way `oak prove --explore` refused, in
// the driver, a program the default mode decides ("parameter 'buf' already
// declared in outer scope"). The driver's binders now take the compiler's
// spelling and its conversions are the builtins'. The names of the program
// it calls keep theirs: the invariant `id` and the predicates `run`,
// `inv_fail` and `reach_hit` are spelled like parameters of the function
// that evaluates them, and they are the program's.
func TestExploreDriverMeetsNoNameOfTheProgram(t *testing.T) {
	var source strings.Builder
	source.WriteString(`Gate: protocol = {
  data { level: u8 }
  init { level: u8(1) }
  initial Idle
  set(to: u8): Idle -> Idle then { data.level = to < u8(9) ? { to } | { data.level } }
}

u64: type = u32 where value > u32(5)

id: theorem (s: GateState, d: GateData) { d.level < u8(9) }
low: theorem (s: GateState, d: GateData) { d.level < u8(5) }
run: (s: GateState, d: GateData): Bool = d.level == u8(8)
inv_fail: (s: GateState, d: GateData): Bool = d.level == u8(1)
reach_hit: (s: GateState, d: GateData): Bool = d.level == u8(9)
`)
	for _, name := range driverBinders {
		fmt.Fprintf(&source, "%s: u32 = u32(7)\n", name)
	}
	res, err := ExploreSource("gate.oak", source.String(), Options{
		Reachability:  []ReachabilitySpec{{Name: "eight", PredicateName: "run"}, {Name: "nine", PredicateName: "reach_hit"}},
		LivenessSpecs: []LivenessSpec{{Name: "one_then_eight", FromPredicate: "inv_fail", ToPredicate: "run"}},
	})
	if err != nil {
		t.Fatalf("explore: %v", err)
	}
	if res.States != 9 {
		t.Errorf("states = %d, want 9", res.States)
	}
	if p, ok := res.SafetyByName("id"); !ok || p.Verdict != VerdictDecided || !strings.Contains(p.Detail, "holds on all 9 reachable states") {
		t.Errorf("id: %+v, want decided on all 9 reachable states", p)
	}
	if p, ok := res.SafetyByName("low"); !ok || p.Verdict != VerdictRefuted || p.Trace == nil {
		t.Errorf("low: %+v, want refuted with a trace", p)
	}
	if p, ok := res.ReachabilityByName("eight"); !ok || p.Reachability != "reachable" {
		t.Errorf("eight: %+v, want reachable", p)
	}
	if p, ok := res.ReachabilityByName("nine"); !ok || p.Reachability != "unreachable" {
		t.Errorf("nine: %+v, want unreachable", p)
	}
	if p, ok := res.LivenessByName("one_then_eight"); !ok || p.Verdict != VerdictRefuted {
		t.Errorf("one_then_eight: %+v, want refuted (no fairness: the level can stay 1)", p)
	}
}
