package prove_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/prove/explore"
)

// TestProtocolExplorerParityBridge verifies end-to-end parity between the Go
// interpreter explorer in package prove and the compiled Oak protocol explorer
// in prove/explore on golden protocols and counterexample trace replay.
func TestProtocolExplorerParityBridge(t *testing.T) {
	tpcPath := filepath.Join("..", "golden", "quint", "two_phase_commit.oak")
	raw, err := os.ReadFile(tpcPath)
	if err != nil {
		t.Fatal(err)
	}
	model, err := compiler.New().
		WithSyntaxRewrite(prove.Obligations).
		WithSource("two_phase_commit.oak", string(raw)).
		Check().Get()
	if err != nil {
		t.Fatal(err)
	}

	proveRows, err := prove.Theorems(model, prove.DefaultCases)
	if err != nil {
		t.Fatal(err)
	}
	expRes, err := explore.Explore(model, explore.Options{
		Protocol: "TwoPhase",
	})
	if err != nil {
		t.Fatal(err)
	}
	if expRes.States != 288 || expRes.Transitions != 1037 {
		t.Fatalf("2PC N=3 got states=%d transitions=%d, want 288 / 1037", expRes.States, expRes.Transitions)
	}

	proveByName := make(map[string]prove.Result, len(proveRows))
	for _, r := range proveRows {
		proveByName[r.Name] = r
	}

	for _, s := range expRes.Safety {
		pr, ok := proveByName[s.Name]
		if !ok {
			t.Fatalf("missing prove.Theorems row for %s", s.Name)
		}
		if string(s.Verdict) != string(pr.Status) {
			t.Fatalf("%s: explore=%s != prove=%s", s.Name, s.Verdict, pr.Status)
		}
		if s.Verdict == explore.VerdictDecided && strings.Contains(pr.Detail, "reachable states") {
			want := fmt.Sprintf("all %d reachable states", expRes.States)
			if !strings.Contains(pr.Detail, want) {
				t.Fatalf("%s state count mismatch: explore=%d, prove=%q", s.Name, expRes.States, pr.Detail)
			}
		}
		if s.Verdict == explore.VerdictRefuted {
			if s.Trace == nil || !s.Trace.Verified {
				t.Fatalf("%s refuted without verified trace", s.Name)
			}
			// Cross-replay the compiled explorer's action ranks through prove.ReplayProtocolTrace!
			if _, err := prove.ReplayProtocolTrace(model, s.Name, prove.ProtocolTrace{Actions: s.Trace.ActionRanks}, 0); err != nil {
				t.Fatalf("prove.ReplayProtocolTrace rejected explore trace for %s: %v", s.Name, err)
			}
			// Cross-verify the JSON-serialized trace through explore.VerifyTrace!
			data, err := s.Trace.MarshalIndentedJSON()
			if err != nil {
				t.Fatal(err)
			}
			decoded, err := explore.ParseExploreTrace(data)
			if err != nil {
				t.Fatal(err)
			}
			if err := explore.VerifyTrace(model, decoded); err != nil {
				t.Fatalf("explore.VerifyTrace failed after JSON round-trip: %v", err)
			}
		}
	}
}
