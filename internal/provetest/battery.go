// Package provetest reads the battery of false theorems that the prover's
// tests hold in every solver mode. It is test infrastructure, not part of
// the prover or of the oak command.
//
// The battery is gate G13 of the v1 road map
// (docs/notes/v1-roadmap-2026-11.md, "True verdicts"): a false or trapping
// theorem is never reported settled, in any solver mode or file form. A
// case is one law file under BatteryDir/cases. Its header names one
// theorem that no solver may report `decided` or `proved`, because the
// theorem is false for some input, or its body traps for some input, or it
// reads state that no proof quantifies. Two tests read the same list: the
// prove package's TestSoundnessFalseTheoremBattery runs the Go ladder in
// process, and the root package's TestFalseTheoremBatteryInEverySolverMode
// runs `oak prove` in every solver mode and both file forms.
package provetest

import (
	"bufio"
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

// BatteryDir is the battery's directory, relative to the module root: the
// cases in cases/, one matrix of statuses for each solver mode in modes/,
// and known-failures.txt beside them.
const BatteryDir = "prove/testdata/false-theorems"

// The two statuses a battery theorem may have (prove.Refuted and
// prove.Open; docs/spec/125-verification.md section 4). The other two,
// `decided` and `proved`, are what the battery exists to exclude, so no
// header can state them.
const (
	Refuted = "refuted"
	Open    = "open"
)

// Case is one file of the battery.
type Case struct {
	// Name is the file's name without ".oak".
	Name string
	// Path is the file, under the directory LoadBattery was given.
	Path string
	// Source is the whole file, header included: what a solver is given.
	Source string
	// Description is the header's opening lines, joined: why the theorem is
	// not true.
	Description string
	// Theorem names the row to look at: a theorem of the file, or the name
	// `oak prove` gives a declared law (law_<function>_<law>) or a
	// protocol's liveness property (<protocol>_live<n>).
	Theorem string
	// Go is the exact status of the row under the Go ladder, Refuted or
	// Open.
	Go string
	// Detail, when it is not empty, is a substring of the Go ladder's
	// detail for the row.
	Detail string
	// Unrewritten says the Go ladder gives the same row when the file is
	// checked without the obligation rewrite (prove.Obligations), so a
	// declaration that only looks generated changes nothing.
	Unrewritten bool
	// Modes are the statuses any solver mode may give the row: Refuted and
	// Open for a theorem that is false or traps, which is the default, and
	// Open alone for a claim that is not false and that no rung can settle,
	// where a refutation would be a wrong verdict as well.
	Modes []string
	// Probes are the reviewers' programs the case was taken from, as paths
	// under the review's probes directory, which is kept outside the
	// repository. They are provenance only.
	Probes []string
}

// Allows reports whether a solver mode may give the case's row this status.
func (c Case) Allows(status string) bool { return slices.Contains(c.Modes, status) }

var (
	caseName    = regexp.MustCompile(`^[a-z][a-z0-9_]*$`)
	headerKey   = regexp.MustCompile(`^([a-z][a-z-]*):(?:\s+(.*))?$`)
	theoremName = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)
)

// LoadBattery reads every case of the battery directory dir, in name
// order. Everything in dir/cases must be a case: a file that is not one is
// an error, so a misnamed case cannot be left out without a word.
func LoadBattery(dir string) ([]Case, error) {
	root := filepath.Join(dir, "cases")
	entries, err := os.ReadDir(root)
	if err != nil {
		return nil, err
	}
	var cases []Case
	for _, entry := range entries {
		name, isCase := strings.CutSuffix(entry.Name(), ".oak")
		if entry.IsDir() || !isCase || !caseName.MatchString(name) {
			return nil, fmt.Errorf("%s: not a battery case: a case is a file named <lowercase letters, digits and underscores>.oak", filepath.Join(root, entry.Name()))
		}
		path := filepath.Join(root, entry.Name())
		source, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		c, err := ParseCase(name, source)
		if err != nil {
			return nil, err
		}
		c.Path = path
		cases = append(cases, c)
	}
	return cases, nil
}

// ParseCase reads the header of a case: the comment lines that open the
// file. Description comes first, in any words: why the theorem is false,
// with an input that shows it. The line `// theorem: NAME` starts the
// fields, and every header line from there on is `// key: value` with a
// known key, so a misspelled key is an error and not an expectation that
// silently does not apply.
//
//	// Unsigned addition wraps: at x = 255 the sum is 0.
//	// theorem: t
//	// go: refuted
//	t: theorem (x: u8) { x + u8(1) > x }
//
// The keys:
//
//   - theorem: the row to look at. Required, and first.
//   - go: the exact status of the row under the Go ladder, refuted or
//     open. Required.
//   - detail: a substring of the Go ladder's detail for the row.
//   - unrewritten: `same`, when the Go ladder gives the same row without
//     the obligation rewrite.
//   - modes: the statuses a solver mode may give the row, `refuted|open`
//     (the default) or `open`. No header can allow `decided` or `proved`.
//   - probe: the reviewer's program the case was taken from, as a path
//     under the review's probes directory. Repeatable.
func ParseCase(name string, source []byte) (Case, error) {
	c := Case{Name: name, Source: string(source)}
	seen := map[string]bool{}
	scanner := bufio.NewScanner(bytes.NewReader(source))
	for line := 1; scanner.Scan(); line++ {
		text, isComment := strings.CutPrefix(scanner.Text(), "//")
		if !isComment {
			break
		}
		text = strings.TrimSpace(text)
		fail := func(format string, args ...any) (Case, error) {
			return Case{}, fmt.Errorf("%s: header line %d: %s", name, line, fmt.Sprintf(format, args...))
		}
		match := headerKey.FindStringSubmatch(text)
		if !seen["theorem"] && (match == nil || match[1] != "theorem") {
			c.Description = strings.TrimSpace(c.Description + " " + text)
			continue
		}
		if match == nil {
			return fail("after `theorem:` every header line is `key: value`, got %q", text)
		}
		key, value := match[1], strings.TrimSpace(match[2])
		if value == "" {
			return fail("%s has no value", key)
		}
		if seen[key] && key != "probe" {
			return fail("%s is stated twice", key)
		}
		seen[key] = true
		switch key {
		case "theorem":
			if !theoremName.MatchString(value) {
				return fail("theorem %q is not a name", value)
			}
			c.Theorem = value
		case "go":
			if value != Refuted && value != Open {
				return fail("go %q is not refuted or open: no battery theorem is settled", value)
			}
			c.Go = value
		case "detail":
			c.Detail = value
		case "unrewritten":
			if value != "same" {
				return fail("unrewritten %q is not same", value)
			}
			c.Unrewritten = true
		case "modes":
			switch value {
			case Refuted + "|" + Open:
				c.Modes = []string{Refuted, Open}
			case Open:
				c.Modes = []string{Open}
			default:
				return fail("modes %q is not refuted|open or open: no battery theorem is settled", value)
			}
		case "probe":
			if strings.HasPrefix(value, "/") || strings.HasPrefix(value, "~") || strings.Contains(value, "..") {
				return fail("probe %q is not a path under the review's probes directory", value)
			}
			c.Probes = append(c.Probes, value)
		default:
			return fail("unknown key %q (known: theorem, go, detail, unrewritten, modes, probe)", key)
		}
	}
	if err := scanner.Err(); err != nil {
		return Case{}, fmt.Errorf("%s: %w", name, err)
	}
	if c.Modes == nil {
		c.Modes = []string{Refuted, Open}
	}
	switch {
	case c.Description == "":
		return Case{}, fmt.Errorf("%s: the header must start with a // comment line that says why the theorem is not true", name)
	case !seen["theorem"]:
		return Case{}, fmt.Errorf("%s: the header has no `// theorem:` line", name)
	case !seen["go"]:
		return Case{}, fmt.Errorf("%s: the header does not state the Go ladder's status (`// go: refuted` or `// go: open`)", name)
	case !c.Allows(c.Go):
		return Case{}, fmt.Errorf("%s: the Go ladder's status %s is not among the statuses a mode may give (%s)", name, c.Go, strings.Join(c.Modes, "|"))
	}
	return c, nil
}
