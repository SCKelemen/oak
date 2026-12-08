package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"path/filepath"
	"strings"
	"testing"
)

// Regression for docs/spec/125-verification.md section 2a:
// https://github.com/SCKelemen/oak/blob/specification/docs/spec/125-verification.md#2a-protocol-invariants
// A reachable bound is not a universal theorem, even with the same types.
const selfAuthorityCounter = `package main
Counter: protocol = {
 data { n: u8 }
 init { n: u8(0) }
 initial Ready
 inc: Ready -> Ready when data.n < u8(2) then { data.n = data.n + u8(1) }
}
%s
main: (): i32 = 0
`

func TestSelfInvariantAuthority(t *testing.T) {
	for _, tc := range []struct {
		name, declaration, status string
		invariant                 bool
	}{
		{"universal", "bound: theorem (s: CounterState, d: CounterData) { d.n <= u8(2) }", "refuted", false},
		{"reordered", "bound: theorem (d: CounterData, s: CounterState) { d.n <= u8(2) }", "refuted", false},
		{"renamed", "bound: theorem (state: CounterState, payload: CounterData) { payload.n <= u8(2) }", "refuted", false},
		{"renamed_reordered", "bound: theorem (payload: CounterData, state: CounterState) { payload.n <= u8(2) }", "refuted", false},
		{"true_universal", "bound: theorem (s: CounterState, d: CounterData) { d.n <= u8(255) }", "decided", false},
		{"explicit", "bound: invariant (s: CounterState, d: CounterData) { d.n <= u8(2) }", "decided", true},
		{"explicit_reordered", "bound: invariant (payload: CounterData, state: CounterState) { payload.n <= u8(2) }", "decided", true},
		{"false_explicit", "bound: invariant (s: CounterState, d: CounterData) { d.n == u8(0) }", "refuted", true},
		// Removing the marker must remove reachability authority, even
		// when another explicit invariant is present in the same file.
		{"no_laundering", "reachable: invariant (s: CounterState, d: CounterData) { d.n <= u8(2) }\nbound: theorem (s: CounterState, d: CounterData) { reachable(s, d) }", "refuted", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTree(t, map[string]string{"claim.oak": fmt.Sprintf(selfAuthorityCounter, tc.declaration)})
			for _, mode := range []struct {
				name string
				args []string
				json bool
			}{
				{"default", nil, true},
				{"go", []string{"--solver", "go"}, true},
				{"self_cross", []string{"--solver", "self"}, false},
				{"self_alone", []string{"--solver", "self", "--cross", "none"}, false},
			} {
				t.Run(mode.name, func(t *testing.T) {
					args := append([]string{"prove", "--timeout", "20s", "--cases", "64"}, mode.args...)
					if mode.json {
						args = append(args, "--json")
					}
					var out, diag bytes.Buffer
					code := oakCLI(&out, &diag, append(args, filepath.Join(dir, "claim.oak"))...)
					wantCode := 0
					if tc.status == "refuted" {
						wantCode = 1
					}
					t.Logf("exit %d; stdout:\n%s\nstderr:\n%s", code, &out, &diag)
					if code != wantCode || diag.Len() != 0 || strings.Contains(out.String(), "disagrees") {
						t.Fatalf("want exit %d, got %d: %s %s", wantCode, code, &out, &diag)
					}
					if !mode.json {
						want := fmt.Sprintf("%-9s bound:", tc.status)
						if !strings.Contains(out.String(), want) {
							t.Fatalf("missing %q: %s", want, &out)
						}
						if tc.invariant && tc.status == "decided" && !strings.Contains(out.String(), "bound: invariant:") {
							t.Fatalf("missing induction evidence: %s", &out)
						}
						if !tc.invariant && (strings.Contains(out.String(), "bound: invariant:") || strings.Contains(out.String(), "bound__base:") || strings.Contains(out.String(), "bound__step:")) {
							t.Fatalf("universal claim acquired invariant authority: %s", &out)
						}
						return
					}
					var report struct {
						Verdicts []struct {
							Name, Status  string
							EvidenceClass string `json:"evidence_class"`
							Invariant     bool
						}
					}
					if err := json.Unmarshal(out.Bytes(), &report); err != nil {
						t.Fatal(err)
					}
					found := false
					for _, row := range report.Verdicts {
						if row.Name == "bound" {
							found = true
							if row.Status != tc.status || row.Invariant != tc.invariant || (!tc.invariant && row.EvidenceClass == "induction") {
								t.Fatalf("incorrect authority: %+v", row)
							}
						}
						if !tc.invariant && (row.Name == "bound__base" || row.Name == "bound__step") {
							t.Fatalf("universal obligation replaced: %+v", row)
						}
					}
					if !found {
						t.Fatalf("missing bound row: %s", &out)
					}
				})
			}
		})
	}
}

// An explicit marker does not make an unsupported body a proof. Recovery
// must retain an open row rather than silently dropping the declaration.
func TestSelfInvariantUnsupportedBody(t *testing.T) {
	for _, kind := range []string{"theorem", "invariant"} {
		t.Run(kind, func(t *testing.T) {
			decl := "bound: " + kind + " (s: CounterState, d: CounterData) { inner: (x: u8): u8 = x; inner(d.n) <= u8(2) }"
			dir := writeTree(t, map[string]string{"claim.oak": fmt.Sprintf(selfAuthorityCounter, decl)})
			code, out := oak(t, "prove", "--solver", "self", "--cross", "none", "--timeout", "20s", filepath.Join(dir, "claim.oak"))
			t.Logf("exit %d:\n%s", code, out)
			if code != 1 || !strings.Contains(out, "open      bound:") || strings.Contains(out, "decided   bound:") {
				t.Fatalf("unsupported declaration did not fail closed: exit %d: %s", code, out)
			}
		})
	}
}
