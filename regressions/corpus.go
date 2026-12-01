// Package regressions holds the regression corpus of the v1 readiness
// review of 2026-11 and reads its two file formats: the header of a case
// (the correct behavior of one small Oak program on each lane) and the
// expected-failure ledger (the cases and lanes known to fail today).
//
// The corpus is row A18 of the v1 road map
// (docs/notes/v1-roadmap-2026-11.md): "the review's probe sets committed
// as regression suites". That note closes a finding "when its reproduction
// is in a regression suite and passes on specification"; the test in this
// package is that suite. README.md describes the formats and the workflow.
//
// Two more suites of the review's programs are tested from this package:
// the nine programs the reviewers wrote against the language from outside
// (programs/), and the result differential (differential/), a record of
// what the compiler does today with each of a thousand programs, whose
// expected file differential.go reads and writes.
package regressions

import (
	"bufio"
	"bytes"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// The lanes a case can state an expectation for, in the order they run.
const (
	LaneFrontend = "frontend" // `oak vet`: the front end's verdict
	LaneBuild    = "build"    // `oak build`, then the program: status and output
	LaneSanitize = "sanitize" // the emitted C at -O0 under ASan and UBSan
	LaneNative   = "native"   // `oak build --native`, then the program
	LaneProve    = "prove"    // `oak prove`: the status of named theorems
)

// Lanes lists every lane in the order the test runs them.
var Lanes = []string{LaneFrontend, LaneBuild, LaneSanitize, LaneNative, LaneProve}

// ReportsDir holds the review's reports, one <report>.md per area, and
// NotesDir the notes written since, both relative to the module root. A
// finding cites a file of one of them.
const (
	ReportsDir = "docs/notes/v1-review-2026-11"
	NotesDir   = "docs/notes"
)

// Case is one regression program and the correct behavior its header states.
type Case struct {
	// Name is the case's path under the corpus directory, with slashes and
	// without the .oak suffix: "c-backend/01-store-index-once".
	Name string
	// Path is the source file.
	Path string
	// Title is the first line of the header: what the program checks.
	Title string
	// Findings are the findings the case reproduces.
	Findings []Finding
	// Roadmap is the row of the v1 road map the finding belongs to.
	Roadmap string
	// Probes are the reviewers' programs the case was reduced from, as
	// paths under the review's probes directory, which is kept outside the
	// repository. They are provenance only.
	Probes []string

	Frontend Frontend
	// Build is the expected result of the built program; nil when the case
	// states none.
	Build *Run
	// Sanitize says the emitted C must be clean under the sanitizers and
	// give the Build result.
	Sanitize bool
	// Native is the expected result of the program built with
	// `oak build --native`; nil when the case does not opt in. Native
	// builds verify every body they lower, so few cases state one.
	Native *Run
	// Prove holds the expected status of each named theorem.
	Prove []Theorem
}

// Finding cites one finding: the file that writes it up, without ".md",
// and its label there. A finding of the review names a report under
// ReportsDir ("c-backend F3"; the red-team memory-safety report labels its
// findings "MS-3"). A defect found after the review names a note under
// NotesDir ("library-language-requests-2026-11 D7").
type Finding struct {
	Report string
	ID     string
}

// Documents are the files that may write the finding up, relative to the
// module root: the review report of that name, then the later note.
func (f Finding) Documents() []string {
	return []string{ReportsDir + "/" + f.Report + ".md", NotesDir + "/" + f.Report + ".md"}
}

func (f Finding) String() string { return f.Report + " " + f.ID }

// Finding renders the case's findings as the header spells them.
func (c Case) Finding() string {
	cited := make([]string, len(c.Findings))
	for i, finding := range c.Findings {
		cited[i] = finding.String()
	}
	return strings.Join(cited, "; ")
}

// Frontend is the expected verdict of the front end.
type Frontend struct {
	// Accept: `oak vet` exits 0.
	Accept bool
	// Code is the diagnostic a rejection must carry ("OAK-B0113"); empty
	// when the header requires a rejection without naming a code.
	Code string
}

func (f Frontend) String() string {
	switch {
	case f.Accept:
		return "accept"
	case f.Code != "":
		return "reject " + f.Code
	}
	return "reject"
}

// Run is the expected result of running the built program.
type Run struct {
	// Trap: the program stops in Oak's defined trap.
	Trap bool
	// Exit is the exit status when Trap is false.
	Exit int
	// Stdout is the exact standard output; nil when the header does not
	// state one, and then the output is not compared.
	Stdout *string
}

func (r Run) String() string {
	if r.Trap {
		return "trap"
	}
	text := "exit " + strconv.Itoa(r.Exit)
	if r.Stdout != nil {
		text += " stdout " + strconv.Quote(*r.Stdout)
	}
	return text
}

// Theorem is the expected `oak prove` row of one theorem.
type Theorem struct {
	Name string
	// Statuses are the acceptable statuses of the row, a non-empty subset
	// of ProveStatuses. A false theorem is written "refuted|open": it must
	// never be reported settled.
	Statuses []string
}

func (t Theorem) String() string { return strings.Join(t.Statuses, "|") + " " + t.Name }

// ProveStatuses are the statuses `oak prove` prints (prove.Status).
var ProveStatuses = []string{"decided", "proved", "refuted", "open"}

// HasLane reports whether the header states an expectation for lane.
func (c Case) HasLane(lane string) bool {
	switch lane {
	case LaneFrontend:
		return true
	case LaneBuild:
		return c.Build != nil
	case LaneSanitize:
		return c.Sanitize
	case LaneNative:
		return c.Native != nil
	case LaneProve:
		return len(c.Prove) != 0
	}
	return false
}

// Expectation renders the header's expectation for lane, for messages.
func (c Case) Expectation(lane string) string {
	switch lane {
	case LaneFrontend:
		return c.Frontend.String()
	case LaneBuild:
		if c.Build != nil {
			return c.Build.String()
		}
	case LaneSanitize:
		if c.Sanitize && c.Build != nil {
			return "clean, " + c.Build.String()
		}
	case LaneNative:
		if c.Native != nil {
			return c.Native.String()
		}
	case LaneProve:
		rows := make([]string, len(c.Prove))
		for i, theorem := range c.Prove {
			rows[i] = theorem.String()
		}
		return strings.Join(rows, ", ")
	}
	return ""
}

var (
	headerKey      = regexp.MustCompile(`^([a-z][a-z-]*):(?:\s+(.*))?$`)
	findingCite    = regexp.MustCompile(`^([a-z][a-z0-9-]*) ([A-Z]+-?[0-9]+)$`)
	diagnosticCode = regexp.MustCompile(`^OAK-[A-Z]+[0-9]+$`)
	roadmapRows    = regexp.MustCompile(`^[A-Z][0-9]+(, [A-Z][0-9]+)*$`)
	theoremName    = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)
)

// ParseCase reads the header of a case: the comment lines that open the
// file. Description comes first, in any words. The line `// finding: ...`
// starts the fields, and every header line from there on is `// key: value`
// with a known key, so a misspelled lane is an error instead of a lane that
// silently does not run.
func ParseCase(name string, source []byte) (Case, error) {
	c := Case{Name: name}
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
		if !seen["finding"] && (match == nil || match[1] != "finding") {
			if c.Title == "" {
				c.Title = text
			}
			continue
		}
		if match == nil {
			return fail("after `finding:` every header line is `key: value`, got %q", text)
		}
		key, value := match[1], strings.TrimSpace(match[2])
		if value == "" {
			return fail("%s has no value", key)
		}
		if seen[key] && key != "prove" && key != "probe" {
			return fail("%s is stated twice", key)
		}
		seen[key] = true
		switch key {
		case "finding":
			for cited := range strings.SplitSeq(value, ";") {
				match := findingCite.FindStringSubmatch(strings.TrimSpace(cited))
				if match == nil {
					return fail("finding %q is not `<report> F<n>` (or the document's own label, such as MS-3 or D7), with `;` between findings", strings.TrimSpace(cited))
				}
				c.Findings = append(c.Findings, Finding{Report: match[1], ID: match[2]})
			}
		case "roadmap":
			if !roadmapRows.MatchString(value) {
				return fail("roadmap %q is not a row such as A5, or rows such as A5, B1", value)
			}
			c.Roadmap = value
		case "probe":
			c.Probes = append(c.Probes, value)
		case "frontend":
			verdict, code, _ := strings.Cut(value, " ")
			switch {
			case value == "accept":
				c.Frontend = Frontend{Accept: true}
			case verdict == "reject" && code == "":
				c.Frontend = Frontend{}
			case verdict == "reject" && diagnosticCode.MatchString(code):
				c.Frontend = Frontend{Code: code}
			default:
				return fail("frontend %q is not accept, reject, or reject OAK-<code>", value)
			}
		case "build", "native":
			run, err := parseRun(key, value)
			if err != nil {
				return fail("%v", err)
			}
			if key == "build" {
				c.Build = &run
			} else {
				c.Native = &run
			}
		case "sanitize":
			if value != "clean" {
				return fail("sanitize %q is not clean", value)
			}
			c.Sanitize = true
		case "prove":
			theorem, err := parseTheorem(value)
			if err != nil {
				return fail("%v", err)
			}
			if slices.ContainsFunc(c.Prove, func(t Theorem) bool { return t.Name == theorem.Name }) {
				return fail("theorem %s is stated twice", theorem.Name)
			}
			c.Prove = append(c.Prove, theorem)
		default:
			return fail("unknown key %q (known: finding, roadmap, probe, frontend, build, sanitize, native, prove)", key)
		}
	}
	if err := scanner.Err(); err != nil {
		return Case{}, fmt.Errorf("%s: %w", name, err)
	}
	switch {
	case c.Title == "":
		return Case{}, fmt.Errorf("%s: the header must start with a // comment line that says what the program checks", name)
	case !seen["finding"]:
		return Case{}, fmt.Errorf("%s: the header has no `// finding:` line", name)
	case !seen["roadmap"]:
		return Case{}, fmt.Errorf("%s: the header names no roadmap row", name)
	case !seen["frontend"]:
		return Case{}, fmt.Errorf("%s: the header states no frontend verdict", name)
	case c.Sanitize && c.Build == nil:
		return Case{}, fmt.Errorf("%s: sanitize needs a build line: the sanitized program must give that result", name)
	case !c.Frontend.Accept && (c.Build != nil || c.Native != nil):
		// A prove line is not excluded: `oak vet` is held to what the code
		// generator lowers, and `oak prove` is not, so a program that only
		// the compiled lanes refuse is rejected by the one and decided by
		// the other (docs/spec/90-backend.md §5b).
		return Case{}, fmt.Errorf("%s: a program the front end must reject has no build or native expectation", name)
	}
	return c, nil
}

// parseRun reads the value of a build or native line: `exit N`,
// `exit N stdout "text"` or `trap`.
func parseRun(key, value string) (Run, error) {
	if value == "trap" {
		return Run{Trap: true}, nil
	}
	rest, ok := strings.CutPrefix(value, "exit ")
	if !ok {
		return Run{}, fmt.Errorf("%s %q is not `exit N`, `exit N stdout \"text\"` or `trap`", key, value)
	}
	status, output, hasOutput := strings.Cut(rest, " stdout ")
	exit, err := strconv.Atoi(strings.TrimSpace(status))
	if err != nil || exit < 0 || exit > 255 {
		return Run{}, fmt.Errorf("%s exit status %q is not a number from 0 to 255", key, status)
	}
	run := Run{Exit: exit}
	if hasOutput {
		text, err := strconv.Unquote(strings.TrimSpace(output))
		if err != nil {
			return Run{}, fmt.Errorf("%s stdout %s is not a quoted Go string", key, output)
		}
		run.Stdout = &text
	}
	return run, nil
}

// parseTheorem reads `status name` or `status|status name`.
func parseTheorem(value string) (Theorem, error) {
	fields := strings.Fields(value)
	if len(fields) != 2 || !theoremName.MatchString(fields[1]) {
		return Theorem{}, fmt.Errorf("prove %q is not `status theorem`", value)
	}
	statuses := strings.Split(fields[0], "|")
	for i, status := range statuses {
		if !slices.Contains(ProveStatuses, status) || slices.Contains(statuses[:i], status) {
			return Theorem{}, fmt.Errorf("prove status %q is not a list of distinct statuses from %s", fields[0], strings.Join(ProveStatuses, ", "))
		}
	}
	return Theorem{Name: fields[1], Statuses: statuses}, nil
}

// LoadCases reads every .oak file under dir, sorted by name.
func LoadCases(dir string) ([]Case, error) {
	var cases []Case
	err := filepath.WalkDir(dir, func(path string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() || !strings.HasSuffix(path, ".oak") {
			return err
		}
		rel, err := filepath.Rel(dir, path)
		if err != nil {
			return err
		}
		source, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		c, err := ParseCase(strings.TrimSuffix(filepath.ToSlash(rel), ".oak"), source)
		if err != nil {
			return err
		}
		c.Path = path
		cases = append(cases, c)
		return nil
	})
	if err != nil {
		return nil, err
	}
	slices.SortFunc(cases, func(a, b Case) int { return strings.Compare(a.Name, b.Name) })
	return cases, nil
}

// Entry is one line of the ledger: a lane of a case that is known to fail.
type Entry struct {
	Case string
	Lane string
	// Note is the rest of the line: the finding and, when one is known,
	// the pull request or branch that fixes it ("#836").
	Note string
	// Line is the entry's line number in the ledger.
	Line int
}

// Ledger is the set of known failures.
type Ledger struct {
	Entries []Entry
	known   map[[2]string]bool
}

// Has reports whether the ledger lists lane of the named case.
func (l Ledger) Has(name, lane string) bool { return l.known[[2]string{name, lane}] }

// ParseLedger reads the ledger: one `case lane note` line per known
// failure, with `#` comments and blank lines ignored.
func ParseLedger(text []byte) (Ledger, error) {
	ledger := Ledger{known: map[[2]string]bool{}}
	scanner := bufio.NewScanner(bytes.NewReader(text))
	for line := 1; scanner.Scan(); line++ {
		fields := strings.Fields(scanner.Text())
		if len(fields) == 0 || strings.HasPrefix(fields[0], "#") {
			continue
		}
		if len(fields) < 3 {
			return Ledger{}, fmt.Errorf("ledger line %d: want `case lane finding [#pull-request or branch]`, got %q", line, scanner.Text())
		}
		entry := Entry{Case: fields[0], Lane: fields[1], Note: strings.Join(fields[2:], " "), Line: line}
		if !slices.Contains(Lanes, entry.Lane) {
			return Ledger{}, fmt.Errorf("ledger line %d: unknown lane %q (lanes: %s)", line, entry.Lane, strings.Join(Lanes, ", "))
		}
		key := [2]string{entry.Case, entry.Lane}
		if ledger.known[key] {
			return Ledger{}, fmt.Errorf("ledger line %d: %s %s is listed twice", line, entry.Case, entry.Lane)
		}
		ledger.known[key] = true
		ledger.Entries = append(ledger.Entries, entry)
	}
	return ledger, scanner.Err()
}

// Check reports the entries that name no lane of any case: a ledger line
// must not outlive the case or the expectation it excuses.
func (l Ledger) Check(cases []Case) []error {
	byName := map[string]Case{}
	for _, c := range cases {
		byName[c.Name] = c
	}
	var errs []error
	for _, entry := range l.Entries {
		c, ok := byName[entry.Case]
		switch {
		case !ok:
			errs = append(errs, fmt.Errorf("ledger line %d: no case %s", entry.Line, entry.Case))
		case !c.HasLane(entry.Lane):
			errs = append(errs, fmt.Errorf("ledger line %d: case %s states no %s expectation", entry.Line, entry.Case, entry.Lane))
		}
	}
	return errs
}

// Verdict is how one lane of one case stands against the ledger.
type Verdict int

const (
	// Pass: the lane passed and the ledger does not list it.
	Pass Verdict = iota
	// KnownFailure: the lane failed and the ledger lists it.
	KnownFailure
	// NowPasses: the lane passed although the ledger lists it; the entry
	// is to be removed.
	NowPasses
	// Regression: the lane failed and the ledger does not list it.
	Regression
	// Skipped: the lane could not run on this host.
	Skipped
)

func (v Verdict) String() string {
	return [...]string{"pass", "known failure", "now passes", "regression", "skipped"}[v]
}

// Mode selects how strictly the rules are applied.
type Mode struct {
	// Strict makes a ledger entry that passes a failure: the release gate.
	Strict bool
	// RequireLanes makes a lane that cannot run for want of a tool a
	// failure: CI.
	RequireLanes bool
}

// Skip says whether a lane ran on this host, and if not, why.
type Skip int

const (
	// Ran: the lane ran.
	Ran Skip = iota
	// MissingTool: a tool the lane needs is not installed, such as cc or a
	// clang with the sanitizer runtimes. Mode.RequireLanes makes it a
	// failure.
	MissingTool
	// OtherHost: the lane exists only on another kind of host. The native
	// backend lowers bodies for an AArch64 host, so the native lane does
	// not run on x86-64. No setting makes that a failure.
	OtherHost
)

// Judge applies the ledger's rules to one lane and says whether the lane
// fails the test. A lane that is not listed must pass. A listed lane must
// fail; when it passes, the default is to report it and not to fail, so a
// fix that lands from another branch does not turn the test red.
func Judge(passed bool, skip Skip, listed bool, mode Mode) (Verdict, bool) {
	switch {
	case skip != Ran:
		return Skipped, skip == MissingTool && mode.RequireLanes
	case passed && listed:
		return NowPasses, mode.Strict
	case passed:
		return Pass, false
	case listed:
		return KnownFailure, false
	}
	return Regression, true
}
