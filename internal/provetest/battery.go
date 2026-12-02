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
// reads state that no proof quantifies.
//
// A false case may have a true twin beside it, the case named after it with
// `_true`: the same claim with the right answer in place of the wrong one.
// The twin holds the mirror of the rule, for a defect that gives a wrong
// value to both: no solver may report its theorem `refuted`.
//
// Two tests read the same list: the prove package's
// TestSoundnessFalseTheoremBattery runs the Go ladder in process, and the
// root package's TestFalseTheoremBatteryInEverySolverMode runs `oak prove`
// in every solver mode and both file forms.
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
// cases in cases/ and, in modes/, a matrix for each solver mode of what the
// mode gives every case.
const BatteryDir = "prove/testdata/false-theorems"

// The statuses of a row (prove.Status; docs/spec/125-verification.md
// section 4). A false theorem's row is Refuted or Open: the other two are
// what the battery exists to exclude, so the header of a false case cannot
// state them. A true twin's row is Decided, Proved or Open, and its header
// cannot state Refuted.
const (
	Refuted = "refuted"
	Open    = "open"
	Decided = "decided"
	Proved  = "proved"
)

// Rejected is not a status of a row: the front end rejects the program of
// the case before a solver reads it, so the case has no row. The header of
// a false case states it for the Go ladder where the claim stands in a
// program the language refuses. The battery has five kinds: a name no
// source may write, such as a declaration named like a generated obligation
// or like a name of the compiler's (docs/spec/83-modules.md section 7); a
// type declared twice; a value let into a field of another type; a
// function declared in a body under a refinement's name; and a literal
// whose capture is outside the shape the compiler specializes. A program
// that does not compile settles nothing, and a true twin is never rejected.
const Rejected = "rejected"

// trueSuffix ends the name of a true twin, and of no other case.
const trueSuffix = "_true"

// Case is one file of the battery.
type Case struct {
	// Name is the file's name without ".oak".
	Name string
	// Path is the file, under the directory LoadBattery was given.
	Path string
	// Source is the whole file, header included: what a solver is given.
	Source string
	// Description is the header's opening lines, joined: why the theorem is
	// not true, or, for a twin, why it is.
	Description string
	// Theorem names the row to look at: a theorem of the file, or the name
	// `oak prove` gives a declared law (law_<function>_<law>) or a
	// protocol's liveness property (<protocol>_live<n>).
	Theorem string
	// True says that the claim is true (`// claim: true`): the case is the
	// twin of the false case it is named after, and what it must never be
	// is refuted.
	True bool
	// Go is the exact status of the row under the Go ladder: Refuted or
	// Open for a false claim, Decided or Open for a true one. For a false
	// claim it may be Rejected instead: the front end rejects the file,
	// and the ladder has no row.
	Go string
	// Detail, when it is not empty, is a substring of the Go ladder's
	// detail for the row, or of the front end's diagnostic for a case it
	// rejects.
	Detail string
	// Unrewritten says the Go ladder gives the same row when the file is
	// checked without the obligation rewrite (prove.Obligations), so a
	// declaration that only looks generated changes nothing. For a case
	// the front end rejects, it rejects the file without the rewrite too.
	Unrewritten bool
	// Modes are the statuses any solver mode may give the row. For a false
	// claim: Refuted and Open, which is the default, or Open alone for a
	// claim that is not false and that no rung can settle, where a
	// refutation would be a wrong verdict as well. For a true twin:
	// Decided, Proved and Open.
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
// an error, so a misnamed case cannot be left out without a word. A true
// twin without the false case it is named after is an error too: the
// battery holds false theorems, and a true one only beside its false one.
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
	for _, c := range cases {
		twin := strings.TrimSuffix(c.Name, trueSuffix)
		if c.True && !slices.ContainsFunc(cases, func(other Case) bool { return other.Name == twin && !other.True }) {
			return nil, fmt.Errorf("%s: a true twin stands beside the false case it is named after, and there is no case %s", c.Name, twin)
		}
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
//   - claim: `true` for the true twin of a false case, which is named after
//     it with `_true`. Any other case is false, and may say so.
//   - go: the exact status of the row under the Go ladder: refuted or open,
//     and for a true twin decided or open. Required. A false case that the
//     front end rejects says `rejected`: there is no row.
//   - detail: a substring of the Go ladder's detail for the row, or of the
//     front end's diagnostic for a case it rejects.
//   - unrewritten: `same`, when the Go ladder gives the same row without
//     the obligation rewrite, or the front end rejects the file without it
//     as well.
//   - modes: the statuses a solver mode may give the row of a false case,
//     `refuted|open` (the default) or `open`. No header can allow `decided`
//     or `proved` for a false theorem. A true twin's are decided, proved
//     and open, and its header does not state them.
//   - probe: the reviewer's program the case was taken from, as a path
//     under the review's probes directory. Repeatable.
func ParseCase(name string, source []byte) (Case, error) {
	c := Case{Name: name, Source: string(source)}
	seen := map[string]bool{}
	modes := ""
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
		case "claim":
			if value != "true" && value != "false" {
				return fail("claim %q is not true or false", value)
			}
			c.True = value == "true"
		case "go":
			// Which statuses the claim admits is known once the whole
			// header is read.
			c.Go = value
		case "detail":
			c.Detail = value
		case "unrewritten":
			if value != "same" {
				return fail("unrewritten %q is not same", value)
			}
			c.Unrewritten = true
		case "modes":
			modes = value
		case "probe":
			if strings.HasPrefix(value, "/") || strings.HasPrefix(value, "~") || strings.Contains(value, "..") {
				return fail("probe %q is not a path under the review's probes directory", value)
			}
			c.Probes = append(c.Probes, value)
		default:
			return fail("unknown key %q (known: theorem, claim, go, detail, unrewritten, modes, probe)", key)
		}
	}
	if err := scanner.Err(); err != nil {
		return Case{}, fmt.Errorf("%s: %w", name, err)
	}
	switch {
	case c.Description == "":
		return Case{}, fmt.Errorf("%s: the header must start with a // comment line that says why the theorem is not true", name)
	case !seen["theorem"]:
		return Case{}, fmt.Errorf("%s: the header has no `// theorem:` line", name)
	case c.True != strings.HasSuffix(name, trueSuffix):
		return Case{}, fmt.Errorf("%s: a case whose claim is true is named <case>%s after the false case it is the twin of, and no other case is", name, trueSuffix)
	}
	if c.True {
		// The mirror: never refuted.
		switch {
		case modes != "":
			return Case{}, fmt.Errorf("%s: a true twin may be decided, proved or open in any mode, and its header does not state modes", name)
		case !seen["go"]:
			return Case{}, fmt.Errorf("%s: the header does not state the Go ladder's status (`// go: decided` or `// go: open`)", name)
		case c.Go != Decided && c.Go != Open:
			return Case{}, fmt.Errorf("%s: the Go ladder's status of a true twin is decided or open, not %q: no true theorem is refuted", name, c.Go)
		}
		c.Modes = []string{Decided, Proved, Open}
		return c, nil
	}
	switch modes {
	case "", Refuted + "|" + Open:
		c.Modes = []string{Refuted, Open}
	case Open:
		c.Modes = []string{Open}
	default:
		return Case{}, fmt.Errorf("%s: modes %q is not refuted|open or open: no battery theorem is settled", name, modes)
	}
	switch {
	case !seen["go"]:
		return Case{}, fmt.Errorf("%s: the header does not state the Go ladder's status (`// go: refuted` or `// go: open`)", name)
	case c.Go == Rejected:
		// No row under the Go ladder: nothing to hold to the statuses a
		// mode may give one.
	case c.Go != Refuted && c.Go != Open:
		return Case{}, fmt.Errorf("%s: go %q is not refuted, open or rejected: no battery theorem is settled", name, c.Go)
	case !c.Allows(c.Go):
		return Case{}, fmt.Errorf("%s: the Go ladder's status %s is not among the statuses a mode may give (%s)", name, c.Go, strings.Join(c.Modes, "|"))
	}
	return c, nil
}
