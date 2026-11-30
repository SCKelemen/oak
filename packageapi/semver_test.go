package packageapi

import (
	"encoding/json"
	"strings"
	"testing"
)

func snap(version string, exports map[string]Export) Snapshot {
	return Snapshot{Package: "example/net", Version: version, Exports: exports}
}

func TestCompareClassifiesPublicChanges(t *testing.T) {
	base := snap("1.2.3", map[string]Export{
		"read": {Kind: "function", Type: "fn([]u8)->u32"},
		"Pair": {Kind: "struct", Type: "{a:u8,b:u8}", ABI: "size=2;align=1;a@0;b@1"},
	})
	tests := []struct {
		name string
		next Snapshot
		want ChangeLevel
	}{
		{"body-only", snap("1.2.4", base.Exports), Patch},
		{"addition", snap("1.3.0", map[string]Export{
			"read": base.Exports["read"], "Pair": base.Exports["Pair"],
			"write": {Kind: "function", Type: "fn([]u8)->u32"},
		}), Minor},
		{"removal", snap("2.0.0", map[string]Export{"read": base.Exports["read"]}), Major},
		{"semantic type", snap("2.0.0", map[string]Export{
			"read": {Kind: "function", Type: "fn([*]u8)->u32"}, "Pair": base.Exports["Pair"],
		}), Major},
		{"layout", snap("2.0.0", map[string]Export{
			"read": base.Exports["read"],
			"Pair": {Kind: "struct", Type: "{a:u8,b:u8}", ABI: "size=2;align=1;b@0;a@1"},
		}), Major},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			if got := Compare(base, tt.next).Required; got != tt.want {
				t.Fatalf("level = %s, want %s", got, tt.want)
			}
		})
	}
}

func TestEnforceRequiresExactAutomaticBump(t *testing.T) {
	old := snap("1.2.3", map[string]Export{"read": {Kind: "function", Type: "fn()->u8"}})
	added := snap("1.3.0", map[string]Export{
		"read":  old.Exports["read"],
		"write": {Kind: "function", Type: "fn(u8)->()"},
	})
	if _, err := Enforce(old, added); err != nil {
		t.Fatal(err)
	}
	added.Version = "1.2.4"
	if _, err := Enforce(old, added); err == nil || !strings.Contains(err.Error(), "requires version 1.3.0") {
		t.Fatalf("wanted required-version diagnostic, got %v", err)
	}
}

func TestPreOneBreakingChangeAdvancesMinor(t *testing.T) {
	old := snap("0.4.2", map[string]Export{"read": {Kind: "function", Type: "fn()->u8"}})
	next := snap("0.5.0", map[string]Export{})
	if _, err := Enforce(old, next); err != nil {
		t.Fatal(err)
	}
}

func TestVersionParserAcceptsCanonicalVersions(t *testing.T) {
	for _, input := range []string{"0.0.0", "1.2.3", "v1.2.3"} {
		if _, err := ParseVersion(input); err != nil {
			t.Fatalf("ParseVersion(%q) failed: %v", input, err)
		}
	}
}

func TestCompareClassifiesEffectsAndForbidsChanges(t *testing.T) {
	base := snap("1.2.3", map[string]Export{
		"step":  {Kind: "function", Type: "fn(u32)->u32"},
		"quiet": {Kind: "function", Type: "fn(u32)->u32", Forbids: "forbids{Memory.Allocate}"},
		"io":    {Kind: "function", Type: "fn(u32)->u32", Effects: "effects{Os.Syscall}"},
	})
	tests := []struct {
		name       string
		next       Snapshot
		wantLevel  ChangeLevel
		wantReason string
	}{
		{
			name: "unchanged effects and forbids",
			next: snap("1.2.4", map[string]Export{
				"step":  base.Exports["step"],
				"quiet": base.Exports["quiet"],
				"io":    base.Exports["io"],
			}),
			wantLevel: Patch,
		},
		{
			name: "inferred effect added",
			next: snap("2.0.0", map[string]Export{
				"step":  {Kind: "function", Type: "fn(u32)->u32", Effects: "effects{Os.Syscall}"},
				"quiet": base.Exports["quiet"],
				"io":    base.Exports["io"],
			}),
			wantLevel:  Major,
			wantReason: "effect signature changed",
		},
		{
			name: "declared effects widened",
			next: snap("2.0.0", map[string]Export{
				"step":  base.Exports["step"],
				"quiet": base.Exports["quiet"],
				"io":    {Kind: "function", Type: "fn(u32)->u32", Effects: "effects{Memory.Allocate,Os.Syscall}"},
			}),
			wantLevel:  Major,
			wantReason: "effect signature changed",
		},
		{
			name: "forbids dropped",
			next: snap("2.0.0", map[string]Export{
				"step":  base.Exports["step"],
				"quiet": {Kind: "function", Type: "fn(u32)->u32"},
				"io":    base.Exports["io"],
			}),
			wantLevel:  Major,
			wantReason: "forbids clause changed",
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			report := Compare(base, tt.next)
			if report.Required != tt.wantLevel {
				t.Fatalf("level = %s, want %s (%+v)", report.Required, tt.wantLevel, report)
			}
			if tt.wantReason != "" {
				if len(report.Changes) != 1 || report.Changes[0].Reason != tt.wantReason {
					t.Fatalf("changes = %+v, want single change with reason %q", report.Changes, tt.wantReason)
				}
			}
		})
	}

	// Empty Effects/Forbids remain omitted from JSON for backward compatibility.
	raw, err := json.Marshal(base.Exports["step"])
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(raw), "effects") || strings.Contains(string(raw), "forbids") {
		t.Fatalf("empty effects/forbids leaked into JSON: %s", raw)
	}
	rawIO, err := json.Marshal(base.Exports["io"])
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(rawIO), `"effects":"effects{Os.Syscall}"`) {
		t.Fatalf("effects missing from JSON: %s", rawIO)
	}

	// SameAPI distinguishes exports differing only in Effects or Forbids.
	modA := ModuleSnapshot{Module: "example.com/m", Version: "1.0.0", Packages: map[string]Snapshot{"example.com/m/p": base}}
	modB := ModuleSnapshot{Module: "example.com/m", Version: "1.0.0", Packages: map[string]Snapshot{
		"example.com/m/p": snap("1.0.0", map[string]Export{
			"step":  {Kind: "function", Type: "fn(u32)->u32", Effects: "effects{Os.Syscall}"},
			"quiet": base.Exports["quiet"],
			"io":    base.Exports["io"],
		}),
	}}
	if SameAPI(modA, modB) {
		t.Fatal("SameAPI must detect changed Effects")
	}
}

func TestVersionParserRejectsInvalidSemVerComponents(t *testing.T) {
	for _, input := range []string{
		"1.2", "1.2.3.4",
		"01.2.3", "1.02.3", "1.2.03",
		"+1.2.3", "-1.2.3", "1.+2.3", "1.-2.3", "1.2.+4", "1.2.+04", "1.2.-0", "1.2.-1",
		"1.2.3-alpha", "1.2.3+build",
		"1.2. 3", "1.2.\t3", "1.2.٣",
		"V1.2.3", "vv1.2.3",
	} {
		if _, err := ParseVersion(input); err == nil {
			t.Fatalf("ParseVersion(%q) succeeded", input)
		}
	}
}
