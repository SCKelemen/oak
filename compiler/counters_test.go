package compiler

import (
	"bufio"
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/scaling"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/stdlib"
)

// The gate on what a compile costs (docs/spec/115-tooling.md section 3.3).
// The compiler counts its work in units that depend on the program and not
// on the machine (internal/stats), and the tests below hold three things
// about the counts, with no clock:
//
//   - how each grows with a program (TestCountersGrowLinearlyWithAProgram);
//   - what each is, for a token of source, on three fixed inputs
//     (TestCounterBaseline, testdata/counters/baseline.txt);
//   - the budgets that are absolute (TestCounterBudgets).
//
// The counters are the process's. A test that reads them does not run in
// parallel with another compilation, and the fixed inputs are each compiled
// in a process of its own, as a command compiles them: what the compiler
// does once in a process (parsing the library for an index, before #1204)
// is done for every command and is invisible to the second compilation of
// a test binary.

// countsOf compiles a program to C and returns what the process counted
// for it.
func countsOf(t *testing.T, comp Compilation) stats.Counts {
	t.Helper()
	before := stats.Snapshot()
	if _, err := comp.EmitC().Get(); err != nil {
		t.Fatalf("the program is rejected: %v", err)
	}
	return stats.Snapshot().Since(before)
}

// TestCountersGrowLinearlyWithAProgram compiles each of the six shapes of
// internal/scaling with 500 functions and with 2,000, and requires of every
// count that four times the program costs at most 4.4 times as much. A
// count that fails is a pass that looks at the whole program once for each
// declaration: the capture walk did, from #915 to #1203, and no test moved.
// With that walk the constants shape counts 1,541,496 and 24,165,996
// bindings here, and allocates 9.6 times the bytes.
func TestCountersGrowLinearlyWithAProgram(t *testing.T) {
	const small, large = 500, 2000
	for _, shape := range scaling.Shapes {
		t.Run(shape, func(t *testing.T) {
			few := countsOf(t, New().WithSource("main.oak", scaling.Program(shape, small)))
			many := countsOf(t, New().WithSource("main.oak", scaling.Program(shape, large)))
			var table strings.Builder
			for i, count := range few {
				grown := many[i].Value
				ratio := "-"
				if count.Value != 0 {
					ratio = fmt.Sprintf("%.2f", float64(grown)/float64(count.Value))
				}
				fmt.Fprintf(&table, "\n  %-24s %12d %12d  %s", count.Name, count.Value, grown, ratio)
				switch {
				case count.Value == 0 && grown != 0:
					t.Errorf("%s: nothing for %d functions and %d for %d", count.Name, small, grown, large)
				case 10*grown > 44*count.Value:
					t.Errorf("%s: %d for %d functions and %d for %d: more than 4.4 times as much for four times the program",
						count.Name, count.Value, small, grown, large)
				}
			}
			t.Logf("%-26s %12d %12d  ratio%s", "functions", small, large, table.String())
		})
	}
}

// counterInput is one of the fixed inputs whose counts are held: a hello
// world, a program that imports one library package and calls it once, and
// the largest Oak package in the tree.
type counterInput struct {
	name string
	// files are the sources of a small program, written to a module of
	// its own; dir is a package of the tree instead.
	files map[string]string
	dir   string
}

func counterInputs() []counterInput {
	return []counterInput{
		{name: "hello", files: map[string]string{"main.oak": `package main
import("host")

main: (): i32 {
  host.host_write_all(host.host_stdout(), text_literal("hi\n"))
  0
}
`}},
		{name: "strings", files: map[string]string{"main.oak": `package main
import("strings")

main: (): i32 {
  src: []u8 = text_literal("Strasse 12345")
  strings.utf8_validate(src) ? 0 | 1
}
`}},
		{name: "solver", dir: filepath.Join("..", "prove", "solver")},
	}
}

// counted is what a process of its own counted for one input.
type counted struct {
	// counts are those of a build to C, the first thing the process did.
	counts stats.Counts
	// loaded are the library packages the loader holds for the program.
	loaded []string
	// sources are the texts of the input's own package.
	sources []string
}

// countedInputs keeps what was counted for an input, for the two tests
// that read it.
var countedInputs = map[string]counted{}

// The child process is told which package directory to compile through
// counterChildEnv, and answers on standard output with a line of counters
// (stats.LinePrefix) and a line of the library packages it loaded.
const (
	counterChildEnv    = "OAK_COUNTERS_COMPILE"
	counterChildLoaded = "oak loaded:"
)

// TestCounterInputInItsOwnProcess is the other half of count: run by it,
// in a new process of the test binary, it builds the one package it is
// told to and prints what the process counted. Run with the other tests,
// it does nothing.
func TestCounterInputInItsOwnProcess(t *testing.T) {
	dir := os.Getenv(counterChildEnv)
	if dir == "" {
		t.Skip("run by TestCounterBaseline and TestCounterBudgets, in a process of its own")
	}
	comp := New().WithPackageDir(dir)
	counts := countsOf(t, comp)
	tree, err := comp.Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	var loaded []string
	for path := range tree.Modules.StandardLibrary {
		loaded = append(loaded, path)
	}
	sort.Strings(loaded)
	fmt.Println(stats.LinePrefix + counts.String())
	fmt.Println(counterChildLoaded, strings.Join(loaded, " "))
}

// count builds an input in a process of its own and returns what that
// process counted.
func (in counterInput) count(t *testing.T) counted {
	t.Helper()
	if known, done := countedInputs[in.name]; done {
		return known
	}
	var result counted
	dir := in.dir
	if dir == "" {
		files := map[string]string{"oak.mod": helloManifest}
		for name, text := range in.files {
			files[name] = text
			result.sources = append(result.sources, text)
		}
		dir = writeModule(t, files)
	} else {
		paths, err := filepath.Glob(filepath.Join(dir, "*.oak"))
		if err != nil || len(paths) == 0 {
			t.Fatalf("no sources in %s: %v", dir, err)
		}
		for _, path := range paths {
			text, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			result.sources = append(result.sources, string(text))
		}
	}
	executable, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	child := exec.Command(executable, "-test.run=^TestCounterInputInItsOwnProcess$", "-test.count=1")
	child.Env = append(os.Environ(), counterChildEnv+"="+dir)
	var stdout, stderr bytes.Buffer
	child.Stdout, child.Stderr = &stdout, &stderr
	if err := child.Run(); err != nil {
		t.Fatalf("%s: the process that builds it: %v\n%s%s", in.name, err, stdout.String(), stderr.String())
	}
	answered := 0
	for _, line := range strings.Split(stdout.String(), "\n") {
		if counts, ok := stats.ParseLine(line); ok {
			result.counts = counts
			answered++
		}
		if loaded, ok := strings.CutPrefix(line, counterChildLoaded); ok {
			result.loaded = strings.Fields(loaded)
			answered++
		}
	}
	if answered != 2 {
		t.Fatalf("%s: the process that builds it printed no counts:\n%s%s", in.name, stdout.String(), stderr.String())
	}
	countedInputs[in.name] = result
	return result
}

// The counts a baseline holds as they are, and the ones it holds for each
// thousand tokens of source. The inputs are sources of the tree and change
// daily, so a count of work is held as a rate: what a token costs. A rate
// did not move by more than 4 percent over three days in which the solver
// package grew by 12 percent (the bytes allocated: by 7 percent).
var (
	countersHeldExactly = map[string]bool{"type-checks": true, otherFiles: true}
	countersNotHeld     = map[string]bool{
		// The size of the input, and what the budgets hold absolutely.
		"files": true, "tokens": true, "library-packages": true, "export-parses": true,
	}
)

// otherFiles is a count the baseline derives: the source texts parsed that
// are not files of the input's own package. They are the library packages
// it loads, the core prelude, and the declarations the compiler generates
// as text. A pass that parses more of the library than the program imports
// shows here first; it also makes every rate look better than it is, since
// the tokens it reads are tokens.
const otherFiles = "other-files"

// countersHeldFrom is the smallest count that is held as a rate: under it a
// count moves by whole percents when a declaration is added.
const countersHeldFrom = 1000

const counterBaselineFile = "testdata/counters/baseline.txt"

// counterBaseline is the baseline file: the margins it states, and a value
// for each input and counter it holds.
type counterBaseline struct {
	host    string             // the host the values were recorded on, as GOOS/GOARCH
	margin  map[string]float64 // percent, by counter; "" is every other counter
	values  map[string]float64 // "input counter"
	written []string           // the keys in file order
}

// counterHost is this host as the baseline names one.
const counterHost = runtime.GOOS + "/" + runtime.GOARCH

func readCounterBaseline(t *testing.T) counterBaseline {
	t.Helper()
	baseline := counterBaseline{margin: map[string]float64{}, values: map[string]float64{}}
	file, err := os.Open(counterBaselineFile)
	if err != nil {
		t.Fatalf("%v (write it with OAK_COUNTERS=update go test ./compiler -run TestCounterBaseline)", err)
	}
	defer file.Close()
	lines := bufio.NewScanner(file)
	for number := 1; lines.Scan(); number++ {
		fields := strings.Fields(lines.Text())
		if len(fields) == 0 || strings.HasPrefix(fields[0], "#") {
			continue
		}
		if fields[0] == "host" && len(fields) == 2 {
			baseline.host = fields[1]
			continue
		}
		value, err := strconv.ParseFloat(fields[len(fields)-1], 64)
		switch {
		case err != nil:
			t.Fatalf("%s:%d: %q is not a number", counterBaselineFile, number, fields[len(fields)-1])
		case fields[0] == "margin" && len(fields) == 2:
			baseline.margin[""] = value
		case fields[0] == "margin" && len(fields) == 3:
			baseline.margin[fields[1]] = value
		case len(fields) == 3:
			key := fields[0] + " " + fields[1]
			baseline.values[key] = value
			baseline.written = append(baseline.written, key)
		default:
			t.Fatalf("%s:%d: want `host os/arch`, `margin [counter] percent` or `input counter value`", counterBaselineFile, number)
		}
	}
	if _, stated := baseline.margin[""]; !stated {
		t.Fatalf("%s states no margin", counterBaselineFile)
	}
	return baseline
}

// marginFor is the margin, in percent, the baseline states for a counter.
func (b counterBaseline) marginFor(counter string) float64 {
	if margin, own := b.margin[counter]; own {
		return margin
	}
	return b.margin[""]
}

// held is what the baseline holds of an input's counts: the two exact ones
// as they are, then the others for each thousand tokens.
func (c counted) held() (names []string, values []float64) {
	tokens, _ := c.counts.Value("tokens")
	files, _ := c.counts.Value("files")
	checks, _ := c.counts.Value("type-checks")
	names = []string{otherFiles, "type-checks"}
	values = []float64{float64(files) - float64(len(c.sources)), float64(checks)}
	for _, count := range c.counts {
		if !countersNotHeld[count.Name] && !countersHeldExactly[count.Name] && count.Value >= countersHeldFrom && tokens != 0 {
			names, values = append(names, count.Name), append(values, 1000*float64(count.Value)/float64(tokens))
		}
	}
	return names, values
}

// TestCounterBaseline holds what a compile costs on three fixed inputs to
// testdata/counters/baseline.txt: a value that is held may not differ from
// its line by more than the margin the file states. A rise is a cost that
// entered with the change under test; a fall is a gain, which the baseline
// has to record or the next rise is not seen. As for the result
// differential (regressions/differential/README.md), there are two cases.
// The change is meant to move the count: it moves the baseline with it,
//
//	OAK_COUNTERS=update go test ./compiler -run TestCounterBaseline
//
// which writes the file again from the counts of the tree as it stands,
// and its pull request says, line by line, why the number moved. Or it is
// not: then the change is repaired and the line stays. The file is never
// edited by hand.
func TestCounterBaseline(t *testing.T) {
	write := os.Getenv("OAK_COUNTERS") == "update"
	var baseline counterBaseline
	if write {
		baseline = counterBaseline{margin: map[string]float64{"": 10, stats.AllocBytes: 25}}
		if _, err := os.Stat(counterBaselineFile); err == nil {
			baseline.margin = readCounterBaseline(t).margin
		}
	} else {
		baseline = readCounterBaseline(t)
		if baseline.host == "" {
			t.Fatalf("%s names no host", counterBaselineFile)
		}
	}
	// The counters are the same on every host. What the runtime allocates
	// is a host's: its two counts are compared on the host the file was
	// recorded on and nowhere else.
	otherHost := !write && baseline.host != counterHost
	if otherHost {
		t.Logf("the baseline was recorded on %s and this is %s: %s and %s are not compared", baseline.host, counterHost, stats.AllocBytes, stats.Mallocs)
	}
	var body strings.Builder
	seen := map[string]bool{}
	for _, input := range counterInputs() {
		result := input.count(t)
		t.Logf("%s: %s", input.name, result.counts)
		names, values := result.held()
		// When the process parsed texts the baseline does not know of, their
		// tokens are in every rate: the count of texts is the finding, and
		// the rates are not compared.
		otherTexts := false
		for i, name := range names {
			key := input.name + " " + name
			seen[key] = true
			exact := countersHeldExactly[name]
			if exact {
				fmt.Fprintf(&body, "%s %s %.0f\n", input.name, name, values[i])
			} else {
				fmt.Fprintf(&body, "%s %s %.2f\n", input.name, name, values[i])
			}
			if write {
				continue
			}
			want, recorded := baseline.values[key]
			margin := baseline.marginFor(name)
			switch {
			case !recorded:
				t.Errorf("%s: %s is %.2f and the baseline has no line for it", input.name, name, values[i])
			case exact && values[i] != want:
				t.Errorf("%s: %s is %.0f, the baseline says %.0f", input.name, name, values[i], want)
				if name == otherFiles {
					otherTexts = true
					t.Logf("%s: its rates are not compared: the tokens they are for include texts the baseline does not count", input.name)
				}
			case exact || otherTexts:
			case otherHost && (name == stats.AllocBytes || name == stats.Mallocs):
			case values[i] > want*(1+margin/100):
				t.Errorf("%s: %s is %.2f for a thousand tokens, %.1f%% above the baseline's %.2f (margin %.0f%%): a cost has entered",
					input.name, name, values[i], 100*(values[i]/want-1), want, margin)
			case values[i] < want*(1-margin/100):
				t.Errorf("%s: %s is %.2f for a thousand tokens, %.1f%% below the baseline's %.2f (margin %.0f%%): record the gain",
					input.name, name, values[i], 100*(1-values[i]/want), want, margin)
			}
		}
	}
	if write {
		var header strings.Builder
		header.WriteString(counterBaselineHeader)
		fmt.Fprintf(&header, "host %s\n", counterHost)
		margins := make([]string, 0, len(baseline.margin))
		for counter := range baseline.margin {
			margins = append(margins, counter)
		}
		sort.Strings(margins)
		for _, counter := range margins {
			if counter == "" {
				fmt.Fprintf(&header, "margin %g\n", baseline.margin[counter])
			} else {
				fmt.Fprintf(&header, "margin %s %g\n", counter, baseline.margin[counter])
			}
		}
		if err := os.MkdirAll(filepath.Dir(counterBaselineFile), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(counterBaselineFile, []byte(header.String()+"\n"+body.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("wrote %s", counterBaselineFile)
		return
	}
	for _, key := range baseline.written {
		if !seen[key] {
			t.Errorf("the baseline holds %q, which is no longer counted or has fallen under %d: write the baseline again", key, countersHeldFrom)
		}
	}
	if t.Failed() {
		t.Log("if the change is meant to move these counts, move the baseline in the same change: OAK_COUNTERS=update go test ./compiler -run TestCounterBaseline")
	}
}

const counterBaselineHeader = `# What a compile costs on three fixed inputs, held by TestCounterBaseline
# (compiler/counters_test.go; docs/spec/115-tooling.md section 3.3).
#
# The inputs: a hello world that imports host; a program that imports
# strings and calls it once; the package prove/solver. Each is built to C
# in a process of its own, and the compiler's counters (OAK_STATS,
# internal/stats) are read.
#
# A line is: input, counter, value. Two values are counts and are held
# exactly: other-files, the source texts parsed that are not files of the
# input's own package (the library packages it loads, the core prelude,
# declarations the compiler generates as text), and type-checks. Every
# other value is the count for each thousand tokens parsed, because the
# inputs are sources of this tree and grow: what is held is what a token
# costs. A count under 1,000 is not held, and neither are the counts that
# are the size of the input (files, tokens) or have a budget of their own
# (library-packages, export-parses: TestCounterBudgets).
#
# The rule: a value may not differ from its line by more than the margin,
# in percent, stated below (alloc-bytes has its own: the bytes a token
# costs depend on the shape of the code more than the other counts do).
# A rise is a cost that entered; a fall is a gain to record. When the
# change under test is meant to move a count, it moves this file with it,
#
#   OAK_COUNTERS=update go test ./compiler -run TestCounterBaseline
#
# and its pull request says, line by line, why the number moved. When it
# is not meant to, the change is repaired and the line stays. The file is
# written by that command and never edited by hand, the margins excepted.
#
# The counters are the same on every host. alloc-bytes and mallocs are the
# Go runtime's and are compared on the host named below, where they were
# recorded, and on no other.
#
# Recorded again on 2026-12-09 after the standard-library identity change
# (37117c579). A qualified import now loads the core prelude alone, so the
# hello input parses 348 tokens instead of 9,279 and the fixed C runtime it
# emits is a larger rate per token; the strings and solver rates moved with
# the same change. This is not a platform baseline: on this host the hello
# and strings counts are the same for a linux/amd64 and a darwin/arm64
# target, and the solver's rates differ by less than 1%, inside the margins
# below.
#
`

// importPath finds the library packages a source text imports.
var importPath = regexp.MustCompile(`import\("([^"]+)"\)`)

// TestCounterBudgets holds the budgets that are absolute, on the same three
// inputs: no library package is loaded that the program does not import,
// each one that is imported is loaded once, and none is parsed to advise on
// a name when the program is accepted. (A program that names an unimported
// member is advised, and pays for the packages that could export it:
// TestExportTableParsesNothingForAcceptedPrograms.)
func TestCounterBudgets(t *testing.T) {
	for _, input := range counterInputs() {
		result := input.count(t)
		// What the program imports, from the text of its sources and of
		// the packages they import, without the loader.
		imported := map[string]bool{}
		var follow func(text string)
		follow = func(text string) {
			for _, match := range importPath.FindAllStringSubmatch(text, -1) {
				if library, registered := stdlib.Packages[match[1]]; registered && !imported[match[1]] {
					imported[match[1]] = true
					follow(library)
				}
			}
		}
		for _, text := range result.sources {
			follow(text)
		}
		for _, path := range result.loaded {
			if !imported[path] {
				t.Errorf("%s: the library package %q is loaded and nothing imports it", input.name, path)
			}
		}
		loaded, _ := result.counts.Value("library-packages")
		if int(loaded) != len(result.loaded) || int(loaded) != len(imported) {
			t.Errorf("%s: a build loads %d library packages, for the %d the program holds and the %d it imports",
				input.name, loaded, len(result.loaded), len(imported))
		}
		if parses, _ := result.counts.Value("export-parses"); parses != 0 {
			t.Errorf("%s: %d library packages parsed to advise on a name, in a program that is accepted", input.name, parses)
		}
		t.Logf("%s: imports %d library package(s), loads %d; none parsed for advice", input.name, len(imported), loaded)
	}
}
