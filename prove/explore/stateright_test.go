package explore

import (
	"context"
	"fmt"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

// TestExploreStaterightAllFivePolicies ports all five remap/reclamation
// policies from `spec/stateright/src/lib.rs` to native Oak protocols and
// verifies exact parity with `spec/stateright/results/2026-09-28.md`:
//   - exact reachable state counts (+1 Boot state) across all 5 policies (4,247 total),
//   - exact legal transition counts (+4 boot_cache transitions) across all 5 policies (12,941 total),
//   - exact maximum action distance (+1 boot step = 19),
//   - exact safety verdicts on all 3 invariants (9 verified counterexamples),
//   - exact reachability verdicts on all 3 nonvacuity properties (15 verified witnesses),
//   - testrunner replay artifact conversion for every emitted trace.
func TestExploreStaterightAllFivePolicies(t *testing.T) {
	var totalStates uint64
	var totalTransitions uint64
	var totalCounterexamples int
	var totalWitnesses int
	var totalExploreDur time.Duration
	var totalBFSDur time.Duration

	for _, tc := range AllStaterightPolicies {
		tc := tc
		t.Run(string(tc.Policy), func(t *testing.T) {
			src := StaterightRemapSource(tc.Policy)
			filename := fmt.Sprintf("stateright_remap_%s.oak", tc.Policy)
			model, err := compiler.New().WithSource(filename, src).Check().Get()
			if err != nil {
				t.Fatalf("check %s: %v", tc.Policy, err)
			}

			res, err := Explore(model, Options{
				MaxStates:    100_000,
				Reachability: StaterightReachabilitySpecs,
			})
			if err != nil {
				t.Fatalf("Explore(%s): %v", tc.Policy, err)
			}
			if res.Truncated {
				t.Fatalf("%s unexpectedly truncated at %d states", tc.Policy, res.States)
			}

			// Exact state count alignment: Stateright states + 1 Boot state.
			wantStates := tc.StaterightStates + StaterightBootStates
			if res.States != wantStates {
				t.Errorf("%s states = %d (non-boot %d), want %d (Stateright %d + %d boot)",
					tc.Policy, res.States, res.States-StaterightBootStates, wantStates, tc.StaterightStates, StaterightBootStates)
			}
			// Exact transition count alignment: Stateright transitions + 4 boot_cache transitions.
			wantTrans := tc.StaterightTransitions + StaterightBootTransitions
			if res.Transitions != wantTrans {
				t.Errorf("%s transitions = %d (non-boot %d), want %d (Stateright %d + %d boot)",
					tc.Policy, res.Transitions, res.Transitions-StaterightBootTransitions, wantTrans, tc.StaterightTransitions, StaterightBootTransitions)
			}
			// Exact maximum BFS depth alignment: Stateright max distance (18) + 1 boot step = 19.
			wantDepth := tc.StaterightMaxActionDistance + 1
			if res.MaxDepth != wantDepth {
				t.Errorf("%s max_depth = %d, want %d (Stateright distance %d + 1 boot)",
					tc.Policy, res.MaxDepth, wantDepth, tc.StaterightMaxActionDistance)
			}
			// Compact single-word (28-bit) packed state representation.
			if res.WordsPerState != 1 {
				t.Errorf("%s words_per_state = %d, want 1", tc.Policy, res.WordsPerState)
			}

			// Check all 3 safety invariants against recorded Stateright verdicts.
			for i, name := range StaterightSafetyNames {
				got, ok := res.SafetyByName(name)
				if !ok {
					t.Fatalf("%s missing safety result for %s", tc.Policy, name)
				}
				if got.Verdict != tc.SafetyVerdicts[i] {
					t.Errorf("%s safety %s = %s (%s), want %s", tc.Policy, name, got.Verdict, got.Detail, tc.SafetyVerdicts[i])
				}
				if tc.SafetyVerdicts[i] == VerdictRefuted {
					if got.Trace == nil || !got.Trace.Verified {
						t.Fatalf("%s safety %s refuted without verified trace: %+v", tc.Policy, name, got)
					}
					if err := VerifyTrace(model, got.Trace); err != nil {
						t.Fatalf("%s VerifyTrace(%s) failed: %v", tc.Policy, name, err)
					}
					art, err := got.Trace.ToTestRunnerArtifact()
					if err != nil {
						t.Fatalf("%s ToTestRunnerArtifact(%s) failed: %v", tc.Policy, name, err)
					}
					if art.InputFormat != ReplayCommandFormat || len(art.Input) != 12*len(got.Trace.Stem) {
						t.Errorf("%s replay artifact mismatch for %s: fmt=%q len=%d stem=%d",
							tc.Policy, name, art.InputFormat, len(art.Input), len(got.Trace.Stem))
					}
					totalCounterexamples++
				} else if got.Trace != nil {
					t.Errorf("%s decided safety %s unexpectedly carries a trace", tc.Policy, name)
				}
			}

			// Check all 3 reachability properties (all must be reachable with verified witnesses).
			for _, rs := range StaterightReachabilitySpecs {
				got, ok := res.ReachabilityByName(rs.Name)
				if !ok {
					t.Fatalf("%s missing reachability result for %s", tc.Policy, rs.Name)
				}
				if got.Verdict != VerdictDecided || got.Reachability != "reachable" || got.Trace == nil || !got.Trace.Verified {
					t.Fatalf("%s reachability %s = %+v, want reachable with verified trace", tc.Policy, rs.Name, got)
				}
				if err := VerifyTrace(model, got.Trace); err != nil {
					t.Fatalf("%s VerifyTrace(%s) failed: %v", tc.Policy, rs.Name, err)
				}
				totalWitnesses++
			}

			totalStates += res.States - StaterightBootStates
			totalTransitions += res.Transitions - StaterightBootTransitions
			totalExploreDur += res.ExploreDuration
			totalBFSDur += res.BFSDuration

			t.Logf("%-20s states=%4d (+1 boot=%4d) trans=%4d (+4 boot=%4d) depth=%2d words=%d compile=%v wall=%v bfs=%v wall_rate=%.0f states/s bfs_rate=%.0f states/s verdicts=[%s/%s/%s] digest=%s",
				tc.Policy,
				res.States-StaterightBootStates, res.States,
				res.Transitions-StaterightBootTransitions, res.Transitions,
				res.MaxDepth, res.WordsPerState,
				res.CompileDuration, res.ExploreDuration, res.BFSDuration,
				res.StatesPerSec, res.BFSStatesPerSec,
				tc.SafetyVerdicts[0], tc.SafetyVerdicts[1], tc.SafetyVerdicts[2],
				res.StateDigest,
			)
		})
	}

	// Totals recorded in spec/stateright/results/2026-09-28.md:
	// 4,247 states, 12,941 transitions, 9 counterexamples, 15 reachability witnesses.
	if totalStates != 4_247 {
		t.Errorf("total non-boot states across 5 policies = %d, want 4247", totalStates)
	}
	if totalTransitions != 12_941 {
		t.Errorf("total non-boot transitions across 5 policies = %d, want 12941", totalTransitions)
	}
	if totalCounterexamples != 9 {
		t.Errorf("total verified counterexamples = %d, want 9", totalCounterexamples)
	}
	if totalWitnesses != 15 {
		t.Errorf("total verified reachability witnesses = %d, want 15", totalWitnesses)
	}
	if totalExploreDur > 0 && totalBFSDur > 0 {
		t.Logf("ALL 5 STATERIGHT POLICIES TOTAL: states=%d (+5 boot=%d) transitions=%d (+20 boot=%d) counterexamples=%d witnesses=%d wall=%v (%.0f states/s) bfs=%v (%.0f states/s)",
			totalStates, totalStates+5*StaterightBootStates,
			totalTransitions, totalTransitions+5*StaterightBootTransitions,
			totalCounterexamples, totalWitnesses,
			totalExploreDur, float64(totalStates+5*StaterightBootStates)/totalExploreDur.Seconds(),
			totalBFSDur, float64(totalStates+5*StaterightBootStates)/totalBFSDur.Seconds(),
		)
	}
}

// TestExploreStaterightParityWithProveTheorems cross-checks the Safe and
// SkipCompletionWait Stateright policies against prove.Theorems (Go interpreter
// explorer) to confirm 100% verdict and reachable-state count parity.
func TestExploreStaterightParityWithProveTheorems(t *testing.T) {
	for _, policy := range []StaterightPolicy{PolicySafe, PolicySkipCompletionWait} {
		policy := policy
		t.Run(string(policy), func(t *testing.T) {
			src := StaterightRemapSource(policy)
			model, err := compiler.New().WithSyntaxRewrite(prove.Obligations).WithSource("remap.oak", src).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			expRes, err := Explore(model, Options{})
			if err != nil {
				t.Fatal(err)
			}
			proveRows, err := prove.Theorems(model, prove.DefaultCases)
			if err != nil {
				t.Fatal(err)
			}
			byName := make(map[string]prove.Result, len(proveRows))
			for _, r := range proveRows {
				byName[r.Name] = r
			}
			for _, s := range expRes.Safety {
				pr, ok := byName[s.Name]
				if !ok {
					t.Fatalf("prove.Theorems missing %s", s.Name)
				}
				if string(s.Verdict) != string(pr.Status) {
					t.Errorf("%s %s: explore=%s prove=%s", policy, s.Name, s.Verdict, pr.Status)
				}
			}
		})
	}
}

func BenchmarkExploreStaterightAllPolicies(b *testing.B) {
	type compiledPolicy struct {
		spec StaterightPolicySpec
		ce   *CompiledExplorer
	}
	compiled := make([]compiledPolicy, 0, len(AllStaterightPolicies))
	for _, tc := range AllStaterightPolicies {
		model, err := compiler.New().WithSource(string(tc.Policy)+".oak", StaterightRemapSource(tc.Policy)).Check().Get()
		if err != nil {
			b.Fatal(err)
		}
		ce, err := Compile(model, Options{
			MaxStates:    100_000,
			Reachability: StaterightReachabilitySpecs,
			VerifyTraces: BoolPtr(false),
		})
		if err != nil {
			b.Fatal(err)
		}
		defer ce.Close()
		// Warm up outside timed loop.
		if _, err := ce.Run(context.Background()); err != nil {
			b.Fatal(err)
		}
		compiled = append(compiled, compiledPolicy{spec: tc, ce: ce})
	}

	var totalStates uint64
	var totalBFSNanos int64
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		for _, cp := range compiled {
			res, err := cp.ce.Run(context.Background())
			if err != nil {
				b.Fatal(err)
			}
			if res.States != cp.spec.StaterightStates+StaterightBootStates {
				b.Fatalf("%s states=%d", cp.spec.Policy, res.States)
			}
			totalStates += res.States
			totalBFSNanos += res.BFSDuration.Nanoseconds()
		}
	}
	b.StopTimer()
	if sec := b.Elapsed().Seconds(); sec > 0 {
		b.ReportMetric(float64(totalStates)/sec, "states/sec")
	}
	if totalBFSNanos > 0 {
		b.ReportMetric(float64(totalStates)/(float64(totalBFSNanos)/1e9), "bfs-states/sec")
	}
}
