package protocolcmd

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/invariantplaces"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/testrunner"
)

// --map takes renames and TLA+ expressions alike (docs/spec/112-protocols.md
// §4a; the dbs pilot's round-five item 9): commas inside brackets belong to
// the expression, `<-` reads as `=`, and @file loads the pairs from a file.
func TestParseRefinementMapping(t *testing.T) {
	got, err := parseRefinementMapping("state=st, count <- Cardinality({k \\in 0..1 : acked[k]}), pair=f[a, b]", nil)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{"state": "st", "count": "Cardinality({k \\in 0..1 : acked[k]})", "pair": "f[a, b]"}
	for name, value := range want {
		if got[name] != value {
			t.Fatalf("%s = %q, want %q (all: %v)", name, got[name], value, got)
		}
	}
	if len(got) != len(want) {
		t.Fatalf("mapping has %d entries, want %d: %v", len(got), len(want), got)
	}
	file := "\\* the refinement mapping of MC_Refine\nstate <- st\ncount <- Cardinality({k \\in 0..1 : acked[k]}) \\* quorum\n"
	got, err = parseRefinementMapping("@mapping.tla", func(path string) ([]byte, error) {
		if path != "mapping.tla" {
			return nil, errors.New("wrong path " + path)
		}
		return []byte(file), nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if got["state"] != "st" || got["count"] != "Cardinality({k \\in 0..1 : acked[k]})" || len(got) != 2 {
		t.Fatalf("file mapping: %v", got)
	}
	for _, bad := range []string{"state", "=st", "state=", "a.b=c", "state=st,state=x"} {
		if _, err := parseRefinementMapping(bad, nil); err == nil {
			t.Fatalf("%q accepted", bad)
		}
	}
}

// write puts the files of a program under dir.
func write(t *testing.T, dir string, files map[string]string) {
	t.Helper()
	for name, text := range files {
		full := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// proved is what the prover says of a theorem in the program an argument
// names, read as `oak prove` reads it (a file through internal/pkgargs, a
// directory with its test files) and decided by the Go ladder: whether
// the program checks, and then the theorem's row, by the name its source
// gives it, or none.
func proved(t *testing.T, target, theorem string) (checks bool, row *prove.Result) {
	t.Helper()
	var comp compiler.Compilation
	var err error
	if info, statErr := os.Stat(target); statErr == nil && info.IsDir() {
		pkg, loadErr := testrunner.Load(target)
		if loadErr != nil {
			t.Fatalf("%s: %v", target, loadErr)
		}
		comp, err = pkg.ProofCompilation()
	} else {
		comp, err = pkgargs.Compilation(target)
	}
	if err != nil {
		t.Fatalf("%s: %v", target, err)
	}
	model, err := comp.WithSyntaxRewrite(prove.Obligations).Check().Get()
	if err != nil {
		return false, nil
	}
	results, err := prove.Theorems(model, prove.DefaultCases)
	if err != nil {
		t.Fatalf("%s: prove: %v", target, err)
	}
	for i, result := range results {
		if result.Name == theorem || strings.HasSuffix(result.Name, "__"+theorem) {
			return true, &results[i]
		}
	}
	return true, nil
}

// modelChecker runs TLC on a module with its configuration, both as the
// command wrote them, and says what it found: "no error", or the
// invariant it found violated. A module and configuration that TLC was
// given before are not given again.
type modelChecker struct {
	java, jar string
	said      map[string]string
}

func (tlc *modelChecker) check(t *testing.T, module, config string) string {
	t.Helper()
	key := module + "\x00" + config
	if said, asked := tlc.said[key]; asked {
		return said
	}
	dir := t.TempDir()
	write(t, dir, map[string]string{"Gate.tla": module, "Gate.cfg": config})
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, tlc.java, "-cp", tlc.jar, "tlc2.TLC", "-deadlock", "-workers", "1", "Gate.tla")
	cmd.Dir = dir
	out, _ := cmd.CombinedOutput()
	said := ""
	switch violated := regexp.MustCompile(`Invariant (\S+) is violated`).FindStringSubmatch(string(out)); {
	case violated != nil:
		said = violated[1] + " is violated"
	case strings.Contains(string(out), "No error has been found"):
		said = "no error"
	default:
		t.Fatalf("TLC gave no verdict:\n%s", out)
	}
	tlc.said[key] = said
	return said
}

// withoutInvariants is a module without the invariants it states.
func withoutInvariants(module string) string {
	return regexp.MustCompile(`(?m)^Invariant_\w+ ==\n.*\n\n`).ReplaceAllString(module, "")
}

// notChecked is the one line the command says of a file whose program
// does not check.
var notChecked = regexp.MustCompile(`^oak protocol: (\S+) does not check \((OAK-[A-Z]\d+) at \S+:\d+:\d+\): the invariants are those declared beside the protocol alone, and no other module, file or package was read for one\n$`)

// Every reader of a protocol's invariants reads the ones the prover
// reads (library request D105): here the module the model checker is
// given, its configuration, and the conformance of a hand-written module.
//
// A theorem over a protocol's state and data is an invariant of the
// protocol wherever it stands: the prover decides it on the reachable
// states (docs/spec/125-verification.md section 2a), and `oak protocol
// --tla --cfg` states it in the module and names it in the configuration
// so that a model checker is asked the same statement
// (docs/spec/112-protocols.md section 4). The command read the parsed
// file it was given, and for `m.Name` the declarations of the module:
// a theorem in another file of the package, in a test file, in the
// package that encloses or imports the protocol's, or in any other
// package was in neither, with exit status 0 and no word, and TLC said
// "No error has been found" of a module whose invariant the prover
// refutes. It refused, by name, a theorem that stood elsewhere in the
// same file.
//
// The rows place the theorem in each of those places
// (internal/invariantplaces), each with a protocol whose program breaks
// the invariant and with one that keeps it. For every argument that
// names a program holding the protocol, the prover's verdict in that
// program is the measure: where it reads the invariant, the module states
// `Invariant_bounded`, the configuration lists it, TLC with the
// configuration as written refutes it exactly where the prover does, and
// a hand-written module that lacks it does not conform; where the program
// holds no such theorem (a file of a package given alone, which is the
// root package of one file), neither does the module. A row whose program
// does not check is no program to the prover: a file of it is written
// from its parsed declarations with the line that says so, and a
// directory is refused with the program's own error.
func TestTheCommandWritesEveryInvariantTheProverReads(t *testing.T) {
	tlc := &modelChecker{said: map[string]string{}}
	if java, jar, reason := compiler.LocateTLC(); reason != "" {
		t.Logf("TLC is not run on the modules: %s", reason)
		tlc = nil
	} else {
		tlc.java, tlc.jar = java, jar
	}
	const stated, listed = "Invariant_" + invariantplaces.Theorem + " ==", "INVARIANT Invariant_" + invariantplaces.Theorem + "\n"
	for _, half := range []struct {
		name   string
		broken bool
	}{{"broken", true}, {"kept", false}} {
		// The hand-written modules are the one-file row's module, as it
		// is and without its invariant.
		with, without := "", ""
		for _, row := range invariantplaces.Rows(half.broken) {
			t.Run(row.Name+"/"+half.name, func(t *testing.T) {
				dir := t.TempDir()
				write(t, dir, row.Files)
				t.Chdir(dir)
				for i, argument := range append([]invariantplaces.Argument{row.Argument}, row.Others...) {
					what := fmt.Sprintf("--tla %s %s", argument.Protocol, argument.Target)
					out := t.TempDir()
					module, config := filepath.Join(out, "Gate.tla"), filepath.Join(out, "Gate.cfg")
					checks, theorem := proved(t, argument.Target, invariantplaces.Theorem)
					var stdout, stderr bytes.Buffer
					code := protocol(&stdout, &stderr, options{tla: argument.Protocol, output: module, cfg: config}, argument.Target)
					if i == 0 && !row.Checks {
						if checks {
							t.Fatalf("%s: the program checks, and the row says it does not", argument.Target)
						}
						if info, err := os.Stat(argument.Target); err == nil && info.IsDir() {
							// A directory names no one file to read in place
							// of the program.
							if _, err := os.Stat(module); code != 1 || !strings.Contains(stderr.String(), "error[OAK-") || err == nil {
								t.Errorf("%s: exit %d, %q, module written: %v; want exit 1 with the program's error and nothing written", what, code, stderr.String(), err == nil)
							}
							continue
						}
						if code != 0 || !notChecked.MatchString(stderr.String()) {
							t.Errorf("%s: exit %d, %q; want the module of the parsed file and the line that says the program does not check", what, code, stderr.String())
							continue
						}
					} else {
						if !checks {
							t.Fatalf("%s: the program does not check", argument.Target)
						}
						// The prover's row is the measure of the argument.
						switch {
						case argument.Reads && (theorem == nil || !theorem.Invariant):
							t.Fatalf("%s: the prover reads %s as %+v, and the row says it is the protocol's invariant", argument.Target, invariantplaces.Theorem, theorem)
						case argument.Reads && half.broken != (theorem.Status == prove.Refuted) || argument.Reads && !half.broken && theorem.Status != prove.Decided:
							t.Fatalf("%s: the prover says %s (%s) of the %s half", argument.Target, theorem.Status, theorem.Detail, half.name)
						case !argument.Reads && theorem != nil:
							t.Fatalf("%s: the prover has a row %+v, and the row says the program holds no such theorem", argument.Target, theorem)
						}
						if code != 0 || stderr.Len() != 0 {
							t.Errorf("%s: exit %d, %q; want the module and no word", what, code, stderr.String())
							continue
						}
					}
					text, err := os.ReadFile(module)
					if err != nil {
						t.Errorf("%s: %v", what, err)
						continue
					}
					listing, err := os.ReadFile(config)
					if err != nil {
						t.Errorf("%s: %v", what, err)
						continue
					}
					if got := strings.Contains(string(text), stated); got != argument.Reads {
						t.Errorf("%s: the module states the invariant: %v; the prover reads it: %v\n%s", what, got, argument.Reads, text)
					}
					if got := strings.Contains(string(listing), listed); got != argument.Reads {
						t.Errorf("%s: the configuration lists the invariant: %v; the prover reads it: %v\n%s", what, got, argument.Reads, listing)
					}
					if !strings.Contains(string(listing), "INVARIANT TLCTypeOK\n") {
						t.Errorf("%s: the configuration does not list the type invariant:\n%s", what, listing)
					}
					// The model checker, given the two as they were written,
					// refutes the invariant exactly where the prover does. A
					// module that states none asks it nothing.
					if tlc != nil && argument.Reads {
						want := "no error"
						if half.broken {
							want = "Invariant_" + invariantplaces.Theorem + " is violated"
						}
						if said := tlc.check(t, string(text), string(listing)); said != want {
							t.Errorf("%s: TLC says %q of the module and configuration as written, want %q", what, said, want)
						}
					}
					if with == "" {
						if row.Name != "R-one" || !argument.Reads {
							t.Fatalf("the first row is %s, not the one file whose module the others are held to", row.Name)
						}
						with, without = string(text), withoutInvariants(string(text))
						if with == without {
							t.Fatalf("the one-file row's module states no invariant:\n%s", with)
						}
					}
					// A hand-written module agrees with the projection when
					// it states the invariants the prover reads, and those
					// alone (section 4a).
					for _, hand := range []struct {
						what, module string
						agrees       bool
					}{{"the invariant", with, argument.Reads}, {"no invariant", without, !argument.Reads}} {
						against := filepath.Join(out, "Hand.tla")
						if err := os.WriteFile(against, []byte(hand.module), 0o644); err != nil {
							t.Fatal(err)
						}
						stdout.Reset()
						stderr.Reset()
						code := conform(argument.Protocol, against, argument.Target, conformOptions{}, &stdout, &stderr)
						if want := map[bool]int{true: 0, false: 1}[hand.agrees]; code != want {
							t.Errorf("--conform %s %s against a module with %s: exit %d, want %d\n%s%s", argument.Protocol, argument.Target, hand.what, code, want, stdout.String(), stderr.String())
						}
					}
				}
			})
		}
	}
}

// placedRow is a program and the arguments that name a protocol of it,
// each with whether the module and the configuration state the invariant
// `bounded`.
type placedRow struct {
	name      string
	files     map[string]string
	arguments []placedArgument
}

type placedArgument struct {
	target, protocol string
	invariant        bool
}

// outsideRows are the twelve rows the command was held to while it read a
// parsed file and refused a theorem stated outside the module it named
// (library request D89): the first three as they were, the five that
// were refused, the two of a theorem that only looks like an invariant,
// and the two of a package in a directory, whose theorem stands in a file
// the command was not given.
func outsideRows() []placedRow {
	const mod = "module example.com/held\noak 0.1.0\n"
	gate := func(pub string) []string {
		return []string{
			pub + "Gate: protocol = {",
			"  data { n: u8 }",
			"  init { n: u8(0) }",
			"  initial Run",
			"  up: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }",
			"}",
		}
	}
	const bounded = "bounded: invariant (s: %sGateState, d: %sGateData) { d.n <= u8(3) }"
	theorem := func(qualifier string) string {
		return strings.ReplaceAll(bounded, "%s", qualifier)
	}
	nested := func(name string, lines ...string) []string {
		out := []string{"module " + name + " {"}
		for _, line := range lines {
			out = append(out, "  "+line)
		}
		return append(out, "}")
	}
	file := func(parts ...[]string) string {
		lines := []string{"package main", ""}
		for _, part := range parts {
			lines = append(lines, part...)
		}
		return strings.Join(lines, "\n") + "\n"
	}
	m := func(more ...string) []string {
		return nested("m", append(append(gate("pub "), more...), "pub run: (): i32 = 42")...)
	}
	beside := func(lines ...string) []string {
		return nested("u", append(lines, "pub run_u: (): i32 = 42")...)
	}
	one := []string{"main: (): i32 = m.run()"}
	two := []string{"main: (): i32 = (m.run() + u.run_u()) / 2"}
	const path = `"example.com/held/m"`
	module := func(invariant bool) []placedArgument {
		return []placedArgument{{"main.oak", "m.Gate", invariant}}
	}
	return []placedRow{
		{name: "one file", arguments: []placedArgument{{"main.oak", "Gate", true}}, files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(gate(""), []string{theorem(""), "main: (): i32 = 42"}),
		}},
		{name: "the theorem in the module", arguments: module(true), files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(theorem("")), one),
		}},
		{name: "a module and no theorem", arguments: module(false), files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), one),
		}},
		// The five the command refused, with the theorem's name: the
		// theorem is written.
		{name: "the theorem in the enclosing package", arguments: module(true), files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), []string{theorem("m.")}, one),
		}},
		{name: "the theorem in a module beside it, through the import", arguments: module(true), files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), beside("import("+path+")", theorem("m.")), two),
		}},
		{name: "the theorem in a module beside it, through an alias", arguments: module(true), files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), beside("g := import("+path+")", theorem("g.")), two),
		}},
		{name: "the theorem in a module beside it, through a selective import", arguments: module(true), files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), beside("{ GateState, GateData } := import("+path+")", theorem("")), two),
		}},
		{name: "the theorem in a module beside it, through an open import", arguments: module(true), files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), beside("open import("+path+")", theorem("")), two),
		}},
		// A theorem that only looks like one: the enclosing package's own
		// types of the spelling, and another shape than an invariant's.
		{name: "a theorem over the enclosing package's own types", arguments: module(false), files: map[string]string{
			"oak.mod": mod,
			"main.oak": file(m(), []string{
				"GateState: type = struct { k: u8 }",
				"GateData: type = struct { n: u8 }",
				"own: invariant (s: GateState, d: GateData) { d.n == d.n }",
			}, one),
		}},
		{name: "a theorem over the data alone", arguments: module(false), files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), []string{"wide: theorem (d: m.GateData) { d.n <= u8(255) }"}, one),
		}},
		// A package in a directory. The file of the protocol given alone
		// is the root package of one file, and holds neither the
		// importer's theorem nor another file's: the program that holds
		// the theorem is named by the root, or by the package's directory.
		{name: "a package in a directory, the theorem in its importer", arguments: []placedArgument{{"m/m.oak", "Gate", false}, {"main.oak", "m.Gate", true}, {".", "m.Gate", true}}, files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file([]string{"import(" + path + ")", theorem("m.")}, one),
			"m/m.oak":  "package m\n\n" + strings.Join(append(gate("pub "), "pub run: (): i32 = 42"), "\n") + "\n",
		}},
		{name: "a package in a directory, the theorem in another file of it", arguments: []placedArgument{{"m/m.oak", "Gate", false}, {"m", "Gate", true}, {".", "m.Gate", true}}, files: map[string]string{
			"oak.mod":    mod,
			"main.oak":   file([]string{"import(" + path + ")"}, one),
			"m/m.oak":    "package m\n\n" + strings.Join(append(gate("pub "), "pub run: (): i32 = 42"), "\n") + "\n",
			"m/laws.oak": "package m\n\n" + theorem("") + "\n",
		}},
	}
}

// held runs the command on each argument of a row, in the row's
// directory, and holds what it writes to the row: the module and the
// configuration state the invariant `bounded`, or do not, with exit
// status 0 and no word; and a hand-written module agrees with the
// projection exactly when it states the invariant where the projection
// does.
func (row placedRow) held(t *testing.T) {
	t.Helper()
	dir := t.TempDir()
	write(t, dir, row.files)
	t.Chdir(dir)
	row.heldHere(t)
}

// heldHere is held for a row whose files stand in the working directory.
func (row placedRow) heldHere(t *testing.T) {
	t.Helper()
	for _, argument := range row.arguments {
		what := fmt.Sprintf("%s: --tla %s %s", row.name, argument.protocol, argument.target)
		out := t.TempDir()
		module, config := filepath.Join(out, "Gate.tla"), filepath.Join(out, "Gate.cfg")
		var stdout, stderr bytes.Buffer
		if code := protocol(&stdout, &stderr, options{tla: argument.protocol, output: module, cfg: config}, argument.target); code != 0 || stderr.Len() != 0 {
			t.Errorf("%s: exit %d, %q; want the module and no word", what, code, stderr.String())
			continue
		}
		text := ""
		for _, written := range []struct{ path, line string }{{module, "Invariant_bounded =="}, {config, "INVARIANT Invariant_bounded\n"}} {
			data, err := os.ReadFile(written.path)
			if err != nil {
				t.Errorf("%s: %v", what, err)
				continue
			}
			if written.path == module {
				text = string(data)
				// The header names what the module was generated from:
				// the argument, a directory with the separator after it.
				from := argument.target
				if info, err := os.Stat(argument.target); err == nil && info.IsDir() {
					from += "/"
				}
				if header := "from " + from + ". Do not edit"; !strings.Contains(text, header) {
					t.Errorf("%s: the module's header does not say it was generated %q:\n%s", what, header, text)
				}
			}
			if !strings.Contains(string(data), "TLCTypeOK") {
				t.Errorf("%s: %s does not state the type invariant:\n%s", what, filepath.Base(written.path), data)
			}
			if got := strings.Contains(string(data), written.line); got != argument.invariant {
				t.Errorf("%s: %s states the invariant: %v, want %v:\n%s", what, filepath.Base(written.path), got, argument.invariant, data)
			}
		}
		for _, hand := range []struct {
			module string
			agrees bool
		}{{text, true}, {withoutInvariants(text), !argument.invariant}} {
			against := filepath.Join(out, "Hand.tla")
			if err := os.WriteFile(against, []byte(hand.module), 0o644); err != nil {
				t.Fatal(err)
			}
			stdout.Reset()
			stderr.Reset()
			code := conform(argument.protocol, against, argument.target, conformOptions{}, &stdout, &stderr)
			if want := map[bool]int{true: 0, false: 1}[hand.agrees]; code != want || stderr.Len() != 0 {
				t.Errorf("%s: --conform: exit %d, want %d, %q\n%s", what, code, want, stderr.String(), stdout.String())
			}
		}
	}
}

// The twelve rows of a theorem stated outside the module the command
// names (library request D89), as they stand now that the command reads
// the program (D105).
//
// The command found a protocol of a module nested in the file under
// `m.Name`, read the theorems among that module's declarations, and
// refused a file that stated the invariant from outside the module, by
// the theorem's name. The refusal is gone: every program that checks is
// read whole, and the five rows it refused are written with the
// invariant, which a model checker is then asked. The two rows of a
// theorem that only looks like an invariant are written without one, as
// they were. The two rows of a package in a directory were the command's
// reach, a theorem in a file it was not given: the file of the protocol
// alone is still the root package of one file, whose program holds no
// such theorem, for the prover either; the root, and the package's
// directory, name the program that holds it.
func TestTheTwelveRowsOfAnInvariantStatedOutsideTheModule(t *testing.T) {
	rows := outsideRows()
	if len(rows) != 12 {
		t.Fatalf("%d rows, want the twelve", len(rows))
	}
	for _, row := range rows {
		row.held(t)
	}
}

// TestWriteTheRowsOfAnInvariantStatedOutside writes the rows under the
// directory that OAK_PROTOCOLCMD_ROWS names, each under a directory of its
// letter, with a line of what the command is given and does, for a run of
// the compiler and the prover over them from outside the tree. It is
// skipped without the variable.
func TestWriteTheRowsOfAnInvariantStatedOutside(t *testing.T) {
	dir := os.Getenv("OAK_PROTOCOLCMD_ROWS")
	if dir == "" {
		t.Skip("OAK_PROTOCOLCMD_ROWS names no directory")
	}
	var manifest strings.Builder
	for i, row := range outsideRows() {
		letter := string(rune('a' + i))
		write(t, filepath.Join(dir, letter), row.files)
		for _, argument := range row.arguments {
			does := "written"
			if argument.invariant {
				does = "written with the invariant"
			}
			manifest.WriteString(strings.Join([]string{letter, argument.target, argument.protocol, does, row.name}, "\t") + "\n")
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "rows.tsv"), []byte(manifest.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}

// gateModule is a module `m` that declares the protocol of the rows, and
// what follows it in the file.
func gateModule(inside string) string {
	return "module m {\n  pub Gate: protocol = {\n    data { n: u8 }\n    init { n: u8(0) }\n    initial Run\n    up: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }\n  }\n" + inside + "  pub run: (): i32 = 42\n}\n"
}

const heldManifest = "module example.com/held\noak 0.1.0\n"

// A file whose program does not check is written from its parsed
// declarations, and the command says what it did not read (library
// request D105).
//
// The prover reads nothing of such a program, and the command has always
// written its module from the parsed declaration (twenty protocols of the
// tree stand in a program that the checker is meant to refuse). There is
// no elaborated program to read the theorems in, so they are those that
// stand beside the declaration alone. The file below states the
// invariant in the enclosing package, outside the module the command
// names, where a parsed file does not read it: the command refused such a
// file by the theorem's name while it read no program, and that silence
// does not come back unsaid. One line on standard error names the first
// error of the program, its code and its place, and says that no other
// module, file or package was read for an invariant; the module and the
// configuration hold the type invariant alone, with exit status 0.
func TestAFileThatDoesNotCheckSaysWhatWasNotRead(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, map[string]string{
		"oak.mod": heldManifest,
		"main.oak": "package main\n\n" + gateModule("") +
			"bounded: invariant (s: m.GateState, d: m.GateData) { d.n <= u8(3) }\n" +
			"main: (): i32 = missing\n",
	})
	t.Chdir(dir)
	if checks, _ := proved(t, "main.oak", "bounded"); checks {
		t.Fatal("the program checks")
	}
	const line = "oak protocol: main.oak does not check (OAK-T1001 at main.oak:13:17): the invariants are those declared beside the protocol alone, and no other module, file or package was read for one\n"
	out := t.TempDir()
	module, config := filepath.Join(out, "Gate.tla"), filepath.Join(out, "Gate.cfg")
	var stdout, stderr bytes.Buffer
	if code := protocol(&stdout, &stderr, options{tla: "m.Gate", output: module, cfg: config}, "main.oak"); code != 0 || stderr.String() != line {
		t.Fatalf("--tla m.Gate main.oak: exit %d, %q; want exit 0 and %q", code, stderr.String(), line)
	}
	for _, written := range []string{module, config} {
		text, err := os.ReadFile(written)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(text), "TLCTypeOK") || strings.Contains(string(text), "Invariant_bounded") {
			t.Errorf("%s holds another than the type invariant alone:\n%s", filepath.Base(written), text)
		}
	}
	// The conformance check reads the same theorems and says the same line.
	stdout.Reset()
	stderr.Reset()
	if code := conform("m.Gate", module, "main.oak", conformOptions{}, &stdout, &stderr); code != 0 || stderr.String() != line {
		t.Errorf("--conform m.Gate main.oak: exit %d, %q, %q; want exit 0 and %q", code, stderr.String(), stdout.String(), line)
	}
	// A directory names no one file to read in the program's place.
	stdout.Reset()
	stderr.Reset()
	if code := protocol(&stdout, &stderr, options{tla: "m.Gate"}, "."); code != 1 || !strings.Contains(stderr.String(), "error[OAK-T1001]") || stdout.Len() != 0 {
		t.Errorf("--tla m.Gate .: exit %d, %q, %q; want exit 1 with the program's error and no module", code, stderr.String(), stdout.String())
	}
	// A protocol the command refuses says its refusal alone, in the words
	// it had: no module is made, so nothing is left out of one. Here the
	// program does not check because the importer names what the refused
	// protocol would have projected.
	write(t, dir, map[string]string{
		"refused.oak": "package main\n\nmodule m {\n  pub Gate: protocol = {\n    initial Idle\n    go(state: u8): Idle -> Idle\n  }\n}\n" +
			"main: (): i32 {\n  s: m.GateState = m.gate_initial()\n  42\n}\n",
	})
	if checks, _ := proved(t, "refused.oak", "bounded"); checks {
		t.Fatal("the program of the refused protocol checks")
	}
	const refusal = "oak protocol: protocol Gate: transition go: payload name state is reserved by the projection (state, step, data, handle, m, and names starting with oak_)\n"
	stdout.Reset()
	stderr.Reset()
	if code := protocol(&stdout, &stderr, options{tla: "m.Gate"}, "refused.oak"); code != 1 || stderr.String() != refusal || stdout.Len() != 0 {
		t.Errorf("--tla m.Gate refused.oak: exit %d, %q, %q; want exit 1 and %q alone", code, stderr.String(), stdout.String(), refusal)
	}
}

// Two invariants of one protocol under one name are named, and no module
// is written (library request D105).
//
// A theorem is stated in the module as `Invariant_<name>`, under the name
// its source gives it. Two packages may each state an invariant of that
// name over one protocol, here the module itself and the package that
// encloses it; the prover decides both, and a module holds one definition
// of a name. No rule says how the two would be told apart there, so the
// command refuses with both, each as a diagnostic names it, and leaves
// neither out.
func TestTwoInvariantsOfOneNameAreRefusedByName(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, map[string]string{
		"oak.mod": heldManifest,
		"main.oak": "package main\n\n" + gateModule("  bounded: invariant (s: GateState, d: GateData) { d.n <= u8(3) }\n") +
			"bounded: invariant (s: m.GateState, d: m.GateData) { d.n <= u8(4) }\n" +
			"main: (): i32 = m.run()\n",
	})
	t.Chdir(dir)
	const line = "oak protocol: two invariants of m.Gate are named bounded (example.com/held/m.bounded and bounded): the module would state both as Invariant_bounded\n"
	out := t.TempDir()
	module, config := filepath.Join(out, "Gate.tla"), filepath.Join(out, "Gate.cfg")
	var stdout, stderr bytes.Buffer
	if code := protocol(&stdout, &stderr, options{tla: "m.Gate", output: module, cfg: config}, "main.oak"); code != 1 || stderr.String() != line {
		t.Fatalf("--tla m.Gate main.oak: exit %d, %q; want exit 1 and %q", code, stderr.String(), line)
	}
	for _, written := range []string{module, config} {
		if _, err := os.Stat(written); err == nil {
			t.Errorf("%s is written beside the refusal", filepath.Base(written))
		}
	}
	against := filepath.Join(out, "Hand.tla")
	if err := os.WriteFile(against, []byte("---- MODULE Hand ----\n====\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if code := conform("m.Gate", against, "main.oak", conformOptions{}, &stdout, &stderr); code != 2 || stderr.String() != line || stdout.Len() != 0 {
		t.Errorf("--conform m.Gate main.oak: exit %d, %q, %q; want exit 2, %q and no report", code, stderr.String(), stdout.String(), line)
	}
}

// A theorem outside the invariant subset is said in the module, whichever
// package states it (docs/spec/112-protocols.md section 4).
//
// A theorem whose body is a call, an `if` or a store is left to the
// prover, "and the module says so in a comment": that is the rule for a
// root's protocol, and a package's is told the same. The theorem of the
// enclosing package calls a function of that package; the theorem of the
// module beside it reads a constant of its own, which the comment names
// as a diagnostic names a member of another package, by the package's
// path. Neither is listed in the configuration, and the prover decides
// both as invariants.
func TestATheoremOutsideTheSubsetIsSaidInTheModule(t *testing.T) {
	for _, row := range []struct {
		name, source, target, protocol, comment string
	}{
		{"one file", "package main\n\nGate: protocol = {\n  data { n: u8 }\n  init { n: u8(0) }\n  initial Run\n  up: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }\n}\n" +
			"limit: (): u8 = u8(3)\nbounded: invariant (s: GateState, d: GateData) { d.n <= limit() }\nmain: (): i32 = 42\n",
			"main.oak", "Gate", "\\* theorem bounded is outside the invariant subset (calls other than width conversions and count/all/any/none do not translate); `oak prove` decides it alone.\n"},
		{"the enclosing package", "package main\n\n" + gateModule("") +
			"limit: (): u8 = u8(3)\nbounded: invariant (s: m.GateState, d: m.GateData) { d.n <= limit() }\nmain: (): i32 = m.run()\n",
			"main.oak", "m.Gate", "\\* theorem bounded is outside the invariant subset (calls other than width conversions and count/all/any/none do not translate); `oak prove` decides it alone.\n"},
		{"a module beside it", "package main\n\n" + gateModule("") +
			"module u {\n  import(\"example.com/held/m\")\n  limit: u8 = u8(3)\n  bounded: invariant (s: m.GateState, d: m.GateData) { d.n <= limit }\n  pub run_u: (): i32 = 42\n}\n" +
			"main: (): i32 = (m.run() + u.run_u()) / 2\n",
			"main.oak", "m.Gate", "\\* theorem bounded is outside the invariant subset (identifier example.com/held/u.limit is not the payload or a data field); `oak prove` decides it alone.\n"},
	} {
		dir := t.TempDir()
		write(t, dir, map[string]string{"oak.mod": heldManifest, "main.oak": row.source})
		t.Chdir(dir)
		if checks, theorem := proved(t, row.target, "bounded"); !checks || theorem == nil || !theorem.Invariant || theorem.Status != prove.Decided {
			t.Errorf("%s: the prover: checks %v, %+v; want the invariant decided", row.name, checks, theorem)
			continue
		}
		out := t.TempDir()
		module, config := filepath.Join(out, "Gate.tla"), filepath.Join(out, "Gate.cfg")
		var stdout, stderr bytes.Buffer
		if code := protocol(&stdout, &stderr, options{tla: row.protocol, output: module, cfg: config}, row.target); code != 0 || stderr.Len() != 0 {
			t.Errorf("%s: exit %d, %q", row.name, code, stderr.String())
			continue
		}
		text, err := os.ReadFile(module)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(text), row.comment) || strings.Contains(string(text), "Invariant_bounded") {
			t.Errorf("%s: the module does not say the theorem is left to the prover, in the words\n%sgot:\n%s", row.name, row.comment, text)
		}
		listing, err := os.ReadFile(config)
		if err != nil {
			t.Fatal(err)
		}
		if strings.Contains(string(listing), "Invariant_bounded") {
			t.Errorf("%s: the configuration lists an invariant the module does not state:\n%s", row.name, listing)
		}
	}
}

// A theorem over the types of a sealed import is no invariant, and the
// command writes the module without one (library request D105).
//
// A sealed import's `Name: type` member is an abstract type of the
// importing package (docs/spec/83-modules.md section 6.3): a theorem over
// two of them is a theorem over every value of those types, which the
// prover decides as a plain one. The command, which read the parsed file
// by the spelling of its types, refused it as an invariant of `m.Gate`
// stated outside the module.
func TestATheoremOverASealedImportIsNoInvariant(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, map[string]string{
		"oak.mod": heldManifest,
		"main.oak": "package main\n\n" + gateModule("") +
			"module u {\n  h: { GateState: type, GateData: type } = import(\"example.com/held/m\")\n  bounded: invariant (s: h.GateState, d: h.GateData) { true }\n  pub run_u: (): i32 = 42\n}\n" +
			"main: (): i32 = (m.run() + u.run_u()) / 2\n",
	})
	t.Chdir(dir)
	if checks, theorem := proved(t, "main.oak", "bounded"); !checks || theorem == nil || theorem.Invariant || theorem.Status != prove.Decided {
		t.Fatalf("the prover: checks %v, %+v; want a plain theorem decided", checks, theorem)
	}
	placedRow{name: "a sealed import", arguments: []placedArgument{{"main.oak", "m.Gate", false}}}.heldHere(t)
}

// The command writes neither the module nor the configuration over a file
// of the program it read (docs/spec/115-tooling.md section 1b): the file
// it was given, and now every other of the program, here another file of
// the package and the file of a package it imports.
func TestTheCommandWritesOverNoFileOfItsProgram(t *testing.T) {
	dir := t.TempDir()
	rows := invariantplaces.Rows(false)
	files := map[string]string{}
	for _, row := range rows {
		if row.Name == "D-file" {
			files = row.Files
		}
	}
	write(t, dir, files)
	t.Chdir(dir)
	for _, output := range []string{"main.oak", filepath.Join("m", "m.oak"), filepath.Join("m", "laws.oak")} {
		before, err := os.ReadFile(output)
		if err != nil {
			t.Fatal(err)
		}
		for _, o := range []options{{tla: "m.Gate", output: output}, {tla: "m.Gate", cfg: output}} {
			var stdout, stderr bytes.Buffer
			if code := protocol(&stdout, &stderr, o, "."); code != 1 || !strings.Contains(stderr.String(), "OAK-C0501") {
				t.Errorf("%+v: exit %d, %q; want exit 1 and OAK-C0501", o, code, stderr.String())
			}
		}
		if after, err := os.ReadFile(output); err != nil || string(after) != string(before) {
			t.Errorf("%s is written over: %v", output, err)
		}
	}
}

// protocolsOf names the protocols a parsed file declares: `Name` at its
// top and `m.Name` in a module nested in it.
func protocolsOf(statements []ast.Statement, prefix string) []string {
	var names []string
	for _, stmt := range statements {
		switch declared := stmt.(type) {
		case *ast.ProtocolDeclaration:
			if declared.Name != nil {
				names = append(names, prefix+declared.Name.Value)
			}
		case *ast.ModuleDeclaration:
			if declared.Name != nil && declared.Body != nil {
				names = append(names, protocolsOf(declared.Body.Statements, prefix+declared.Name.Value+".")...)
			}
		}
	}
	return names
}

// Every protocol of the tree is written as it was, but for an invariant
// the command did not read (library request D105).
//
// The command wrote a protocol's module from the parsed file. It writes
// it from the declaration of the elaborated program, with that program's
// records and refinements and the theorems found there. For each
// protocol that a file of the tree declares, at its top or in a module
// nested in it, the module and the configuration are held, byte for byte,
// to what the parsed file gives; a refusal, to the same words. What may
// differ is an invariant that stands outside the declarations the parsed
// file reads beside the protocol, which the module and the configuration
// now state: with those taken out, the bytes are the same again. A file
// whose program does not check is written from the parsed file and says
// so in its one line; one that is refused says its refusal alone.
//
// The test reads every `.oak` file of the tree that declares a protocol.
func TestTheTreesProtocolsAreWrittenFromTheProgram(t *testing.T) {
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	var files []string
	err = filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if name := entry.Name(); path != root && (strings.HasPrefix(name, ".") || name == "build" || name == "vendor" || name == "node_modules") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(path, ".oak") {
			return nil
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		if strings.Contains(string(text), ": protocol =") {
			rel, err := filepath.Rel(root, path)
			if err != nil {
				return err
			}
			files = append(files, rel)
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	protocols, same, more, unchecked, refused := 0, 0, 0, 0, 0
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		parsed, err := compiler.New().WithSource(file, string(text)).Parse().Get()
		if err != nil {
			// A file that is there to be refused by the parser.
			continue
		}
		for _, name := range protocolsOf(parsed.Root.Statements, "") {
			protocols++
			decl, program := protocolNamed(parsed.Root, name)
			if decl == nil {
				t.Errorf("%s: %s is not found in the parsed file", file, name)
				continue
			}
			beside := compiler.InvariantTheorems(program, decl)
			was, wasErr := compiler.ProtocolTLADeclared(decl, file, compiler.ProtocolDeclarationsOf(program), beside)
			wasConfig := ""
			if wasErr == nil {
				wasConfig = compiler.ProtocolTLCConfigDeclared(decl, compiler.ProtocolDeclarationsOf(program), beside)
			}
			out := t.TempDir()
			config := filepath.Join(out, "Protocol.cfg")
			var stdout, stderr bytes.Buffer
			code := protocol(&stdout, &stderr, options{tla: name, cfg: config}, file)
			said := stderr.String()
			if wasErr != nil {
				// A refusal is said alone, in the words it had.
				refused++
				if want := "oak protocol: " + wasErr.Error() + "\n"; code != 1 || said != want {
					t.Errorf("%s %s: exit %d, %q; the parsed file is refused with %q", file, name, code, said, want)
				}
				continue
			}
			if notChecked.MatchString(said) {
				// The line, and the parsed file's module.
				unchecked++
				said = ""
			}
			if code != 0 || said != "" {
				t.Errorf("%s %s: exit %d, %q; the parsed file is written", file, name, code, said)
				continue
			}
			listing, err := os.ReadFile(config)
			if err != nil {
				t.Errorf("%s %s: %v", file, name, err)
				continue
			}
			module := stdout.String()
			if module == was && string(listing) == wasConfig {
				same++
				continue
			}
			// The invariants that stand outside the parsed declarations,
			// taken out again.
			written := map[string]bool{}
			for _, theorem := range beside {
				written[theorem.Name.Value] = true
			}
			outside := 0
			module = regexp.MustCompile(`(?m)^Invariant_(\w+) ==\n.*\n\n|^\\\* theorem (\w+) is outside the invariant subset .*\n\n`).ReplaceAllStringFunc(module, func(block string) string {
				name := regexp.MustCompile(`^(?:Invariant_|\\\* theorem )(\w+)`).FindStringSubmatch(block)[1]
				if written[name] {
					return block
				}
				outside++
				return ""
			})
			config2 := regexp.MustCompile(`(?m)^INVARIANT Invariant_(\w+)\n`).ReplaceAllStringFunc(string(listing), func(line string) string {
				if written[strings.TrimSuffix(strings.TrimPrefix(line, "INVARIANT Invariant_"), "\n")] {
					return line
				}
				return ""
			})
			if outside == 0 || module != was || config2 != wasConfig {
				t.Errorf("%s %s: the module or the configuration differs from the parsed file's by more than %d invariants stated outside its declarations:\n%s\nwas:\n%s", file, name, outside, stdout.String(), was)
				continue
			}
			more++
		}
	}
	t.Logf("%d protocols in %d files: %d written as from the parsed file (%d of them from a program that does not check, with the line that says so), %d with an invariant the parsed file does not read, %d refused in the same words", protocols, len(files), same, unchecked, more, refused)
	if protocols == 0 || same == 0 {
		t.Errorf("%d protocols, %d written as they were: the tree's protocols were not read", protocols, same)
	}
}
