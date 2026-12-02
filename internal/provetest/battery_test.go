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

// A false case that the front end rejects has no row under the Go ladder.
// A mode that reads the file by another way still owes its row the
// statuses of a false theorem, and a true twin is never rejected.
func TestParseCaseReadsARejectedCase(t *testing.T) {
	const source = "// A false theorem named as a generated obligation would be.\n// theorem: p\n// go: rejected\n// detail: OAK-M0108\n// unrewritten: same\np: theorem (x: u8) { x == u8(0) }\np__base: theorem () { true }\n"
	c, err := ParseCase("spoofed", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	if c.Go != Rejected || c.Detail != "OAK-M0108" || !c.Unrewritten || !slices.Equal(c.Modes, []string{Refuted, Open}) {
		t.Fatalf("rejected: %+v", c)
	}
	if c.Allows(Rejected) || c.Allows(Decided) || c.Allows(Proved) {
		t.Fatalf("modes %v allow the wrong statuses", c.Modes)
	}
	if c, err := ParseCase("spoofed", []byte(strings.Replace(source, "// unrewritten: same\n", "// modes: open\n", 1))); err != nil || c.Go != Rejected || !slices.Equal(c.Modes, []string{Open}) {
		t.Fatalf("a rejected case whose row may only be open: %+v, %v", c, err)
	}
	twin := strings.Replace(source, "// go: rejected", "// claim: true\n// go: rejected", 1)
	if _, err := ParseCase("spoofed_true", []byte(twin)); err == nil || !strings.Contains(err.Error(), "is decided or open") {
		t.Fatalf("got %v, want a rejected true twin refused", err)
	}
}

// A true twin says that its claim is true, is named for it, and may be
// decided, proved or open: never refuted.
func TestParseCaseReadsATrueTwin(t *testing.T) {
	const source = "// The sum of two bytes commutes.\n// theorem: commutes\n// claim: true\n// go: decided\ncommutes: theorem (x: u8, y: u8) { x + y == y + x }\n"
	c, err := ParseCase("wraps_true", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	if !c.True || c.Go != Decided || !slices.Equal(c.Modes, []string{Decided, Proved, Open}) {
		t.Fatalf("twin: %+v", c)
	}
	if c.Allows(Refuted) || !c.Allows(Decided) || !c.Allows(Proved) || !c.Allows(Open) {
		t.Fatalf("modes %v allow the wrong statuses", c.Modes)
	}
	if c, err := ParseCase("wraps_true", []byte(strings.Replace(source, "go: decided", "go: open", 1))); err != nil || c.Go != Open {
		t.Fatalf("a twin the Go ladder leaves open: %+v, %v", c, err)
	}
	if c, err := ParseCase("wraps", []byte("// The sum wraps at 255.\n// theorem: t\n// claim: false\n// go: refuted\nt: theorem (x: u8) { x + u8(1) > x }\n")); err != nil || c.True {
		t.Fatalf("a case that says its claim is false: %+v, %v", c, err)
	}
	for _, tc := range []struct{ name, file, header, want string }{
		{"refuted", "wraps_true", "// theorem: t\n// claim: true\n// go: refuted\n", "no true theorem is refuted"},
		{"modes", "wraps_true", "// theorem: t\n// claim: true\n// go: decided\n// modes: open\n", "does not state modes"},
		{"no status", "wraps_true", "// theorem: t\n// claim: true\n", "does not state the Go ladder's status"},
		{"proved by the Go ladder", "wraps_true", "// theorem: t\n// claim: true\n// go: proved\n", "is decided or open"},
		{"not named for it", "wraps", "// theorem: t\n// claim: true\n// go: decided\n", "is named <case>_true"},
		{"a false case named as a twin", "wraps_true", "// theorem: t\n// go: refuted\n", "is named <case>_true"},
		{"a false case named as a twin, settled", "wraps_true", "// theorem: t\n// go: decided\n", "is named <case>_true"},
		{"neither true nor false", "wraps_true", "// theorem: t\n// claim: maybe\n// go: decided\n", "is not true or false"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := ParseCase(tc.file, []byte("// The sum of two bytes commutes.\n"+tc.header+"t: theorem (x: u8, y: u8) { x + y == y + x }\n"))
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want an error with %q", err, tc.want)
			}
		})
	}
}

// No header can state a settled status for a false theorem, and a header
// that is not understood is an error: an expectation must not silently fail
// to apply.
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

// A true twin is read only beside the false case it is named after.
func TestLoadBatteryPairsATwinWithItsCase(t *testing.T) {
	const wraps = "// The sum wraps.\n// theorem: t\n// go: refuted\nt: theorem (x: u8) { x + u8(1) > x }\n"
	const twin = "// The sum wraps to 0 at 255 and is above x elsewhere.\n// theorem: t\n// claim: true\n// go: decided\nt: theorem (x: u8) { x == u8(255) || x + u8(1) > x }\n"
	for _, tc := range []struct {
		name  string
		files map[string]string
		want  string // a part of the error; empty when the battery loads
	}{
		{"a case and its twin", map[string]string{"wraps.oak": wraps, "wraps_true.oak": twin}, ""},
		{"a twin alone", map[string]string{"wraps_true.oak": twin}, "there is no case wraps"},
		{"a twin beside another case", map[string]string{"shifts.oak": wraps, "wraps_true.oak": twin}, "there is no case wraps"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			if err := os.Mkdir(filepath.Join(dir, "cases"), 0o755); err != nil {
				t.Fatal(err)
			}
			for name, source := range tc.files {
				if err := os.WriteFile(filepath.Join(dir, "cases", name), []byte(source), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			cases, err := LoadBattery(dir)
			switch {
			case tc.want == "" && (err != nil || len(cases) != len(tc.files)):
				t.Fatalf("got %d cases and %v", len(cases), err)
			case tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)):
				t.Fatalf("got %v, want an error with %q", err, tc.want)
			}
		})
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
