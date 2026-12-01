package stats

import (
	"strings"
	"testing"
)

// The line a command prints is read back by the tests that hold the counts
// (and by whoever compares two builds), so its form is pinned: the prefix,
// name=value fields in the order of the counters, the runtime's two last.
func TestLineIsReadBack(t *testing.T) {
	before := Snapshot()
	Tokens.Add(12)
	Files.Add(1)
	line := Line()
	if !strings.HasPrefix(line, LinePrefix) || strings.ContainsAny(line, "\n\t") {
		t.Fatalf("the line is %q", line)
	}
	counts, ok := ParseLine(line + "\n")
	if !ok {
		t.Fatalf("ParseLine does not read %q", line)
	}
	if len(counts) != len(counters)+2 {
		t.Fatalf("%d counts in the line, want %d counters and the runtime's two", len(counts), len(counters))
	}
	for i, c := range counters {
		if counts[i].Name != c.name {
			t.Errorf("field %d is %q, want %q", i, counts[i].Name, c.name)
		}
	}
	if counts[len(counters)].Name != AllocBytes || counts[len(counters)+1].Name != Mallocs {
		t.Errorf("the last two fields are %q and %q", counts[len(counters)].Name, counts[len(counters)+1].Name)
	}
	since := counts.Since(before)
	if tokens, _ := since.Value("tokens"); tokens != 12 {
		t.Errorf("tokens counted since the snapshot: %d, want 12", tokens)
	}
	if files, _ := since.Value("files"); files != 1 {
		t.Errorf("files counted since the snapshot: %d, want 1", files)
	}
	if nodes, counted := since.Value("nodes"); nodes != 0 || !counted {
		t.Errorf("nodes counted since the snapshot: %d (counted: %v), want 0", nodes, counted)
	}
	if _, counted := since.Value("no-such-counter"); counted {
		t.Error("Value reports a counter that does not exist")
	}
	for _, text := range []string{"", "oak stats:", "tokens=12", LinePrefix + "tokens", LinePrefix + "tokens=many", LinePrefix + "=3"} {
		if _, ok := ParseLine(text); ok {
			t.Errorf("ParseLine reads %q", text)
		}
	}
}

// Every counter has a name of its own: lower-case words joined by hyphens,
// which is what the baseline file and the documentation spell.
func TestCounterNames(t *testing.T) {
	seen := map[string]bool{AllocBytes: true, Mallocs: true}
	for _, c := range counters {
		if seen[c.name] {
			t.Errorf("two counters are named %q", c.name)
		}
		seen[c.name] = true
		if c.name == "" || strings.Trim(c.name, "abcdefghijklmnopqrstuvwxyz-") != "" || strings.HasPrefix(c.name, "-") || strings.HasSuffix(c.name, "-") {
			t.Errorf("counter name %q is not lower-case words joined by hyphens", c.name)
		}
		if c.counter == nil {
			t.Errorf("counter %q counts nothing", c.name)
		}
	}
}

// The environment asks with anything but the empty string or 0, as
// OAK_BACKTRACE does.
func TestRequested(t *testing.T) {
	for value, want := range map[string]bool{"": false, "0": false, "1": true, "yes": true} {
		t.Setenv(Env, value)
		if got := Requested(); got != want {
			t.Errorf("%s=%q: Requested() = %v, want %v", Env, value, got, want)
		}
	}
}
