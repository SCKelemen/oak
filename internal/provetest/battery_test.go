package provetest

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestParseCaseReadsTheHeader(t *testing.T) {
	const source = `// A true invariant whose step is not inductive.
// A second line of description: with a colon.
// theorem: holds
// go: open
// detail: invariant is not inductive
// unrewritten: same
// modes: open
// probe: prove-engine/bat/a_wrap.oak
// probe: prove-engine/bat/pkg_a_wrap.oak
holds: theorem (x: u8) { x == x }
// not: a header line
`
	c, err := ParseCase("non_inductive", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	want := Case{
		Name:        "non_inductive",
		Source:      source,
		Description: "A true invariant whose step is not inductive. A second line of description: with a colon.",
		Theorem:     "holds",
		Go:          Open,
		Detail:      "invariant is not inductive",
		Unrewritten: true,
		Modes:       []string{Open},
		Probes:      []string{"prove-engine/bat/a_wrap.oak", "prove-engine/bat/pkg_a_wrap.oak"},
	}
	if c.Name != want.Name || c.Source != want.Source || c.Description != want.Description || c.Theorem != want.Theorem ||
		c.Go != want.Go || c.Detail != want.Detail || c.Unrewritten != want.Unrewritten ||
		!slices.Equal(c.Modes, want.Modes) || !slices.Equal(c.Probes, want.Probes) {
		t.Fatalf("got %+v\nwant %+v", c, want)
	}
	if c.Allows(Refuted) || !c.Allows(Open) || c.Allows("decided") {
		t.Fatalf("modes %v allow the wrong statuses", c.Modes)
	}
}

// A false theorem may be refuted or left open by a mode, and that is what a
// header that does not say otherwise means.
func TestParseCaseDefaults(t *testing.T) {
	c, err := ParseCase("wraps", []byte("// The sum wraps at 255.\n// theorem: t\n// go: refuted\nt: theorem (x: u8) { x + u8(1) > x }\n"))
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(c.Modes, []string{Refuted, Open}) || c.Detail != "" || c.Unrewritten || c.Probes != nil {
		t.Fatalf("defaults: %+v", c)
	}
}

// No header can state a settled status, and a header that is not understood
// is an error: an expectation must not silently fail to apply.
func TestParseCaseRefuses(t *testing.T) {
	const body = "t: theorem (x: u8) { x + u8(1) > x }\n"
	for _, tc := range []struct{ name, header, want string }{
		{"no header", "", "must start with a // comment line"},
		{"no description", "// theorem: t\n// go: refuted\n", "must start with a // comment line"},
		{"no theorem", "// The sum wraps.\n// go: refuted\n", "no `// theorem:` line"},
		{"no status", "// The sum wraps.\n// theorem: t\n", "does not state the Go ladder's status"},
		{"decided", "// The sum wraps.\n// theorem: t\n// go: decided\n", "no battery theorem is settled"},
		{"proved", "// The sum wraps.\n// theorem: t\n// go: proved\n", "no battery theorem is settled"},
		{"modes allow decided", "// The sum wraps.\n// theorem: t\n// go: refuted\n// modes: decided|refuted|open\n", "no battery theorem is settled"},
		{"modes exclude the Go status", "// The sum wraps.\n// theorem: t\n// go: refuted\n// modes: open\n", "is not among the statuses a mode may give"},
		{"unknown key", "// The sum wraps.\n// theorem: t\n// go: refuted\n// detial: traps\n", `unknown key "detial"`},
		{"prose after the fields", "// The sum wraps.\n// theorem: t\n// go: refuted\n// and more words\n", "every header line is `key: value`"},
		{"empty value", "// The sum wraps.\n// theorem: t\n// go:\n", "go has no value"},
		{"twice", "// The sum wraps.\n// theorem: t\n// go: refuted\n// go: open\n", "go is stated twice"},
		{"theorem is not a name", "// The sum wraps.\n// theorem: t and u\n// go: refuted\n", "is not a name"},
		{"unrewritten", "// The sum wraps.\n// theorem: t\n// go: refuted\n// unrewritten: yes\n", "is not same"},
		{"absolute probe", "// The sum wraps.\n// theorem: t\n// go: refuted\n// probe: /home/someone/a.oak\n", "is not a path under the review's probes directory"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := ParseCase("wraps", []byte(tc.header+body))
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want an error with %q", err, tc.want)
			}
		})
	}
}

func TestLoadBatteryRefusesWhatIsNotACase(t *testing.T) {
	const good = "// The sum wraps.\n// theorem: t\n// go: refuted\nt: theorem (x: u8) { x + u8(1) > x }\n"
	for _, stray := range []string{"notes.txt", "Sum.oak", "wraps-twice.oak", "wraps.oak.orig"} {
		t.Run(stray, func(t *testing.T) {
			dir := t.TempDir()
			cases := filepath.Join(dir, "cases")
			if err := os.Mkdir(cases, 0o755); err != nil {
				t.Fatal(err)
			}
			for _, name := range []string{"wraps.oak", stray} {
				if err := os.WriteFile(filepath.Join(cases, name), []byte(good), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			if _, err := LoadBattery(dir); err == nil || !strings.Contains(err.Error(), "not a battery case") {
				t.Fatalf("got %v, want the stray file refused", err)
			}
		})
	}
	dir := t.TempDir()
	if err := os.MkdirAll(filepath.Join(dir, "cases", "nested"), 0o755); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadBattery(dir); err == nil || !strings.Contains(err.Error(), "not a battery case") {
		t.Fatalf("got %v, want the directory refused", err)
	}
}

// The battery in the tree reads, in name order, and every case carries its
// own file.
func TestLoadBatteryOfTheTree(t *testing.T) {
	cases, err := LoadBattery(filepath.Join("..", "..", filepath.FromSlash(BatteryDir)))
	if err != nil {
		t.Fatal(err)
	}
	if len(cases) == 0 {
		t.Fatal("the battery is empty")
	}
	for i, c := range cases {
		if i > 0 && cases[i-1].Name >= c.Name {
			t.Errorf("%s follows %s: not in name order", c.Name, cases[i-1].Name)
		}
		source, err := os.ReadFile(c.Path)
		if err != nil || string(source) != c.Source {
			t.Errorf("%s: Path %s does not hold the case's source: %v", c.Name, c.Path, err)
		}
		if filepath.Base(c.Path) != c.Name+".oak" {
			t.Errorf("%s: path %s", c.Name, c.Path)
		}
	}
}
