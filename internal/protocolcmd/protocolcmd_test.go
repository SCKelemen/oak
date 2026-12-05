package protocolcmd

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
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

// outsideRow is one placement of a protocol and of a theorem over its
// state and data: the files, the file and the name the command is given,
// and what the command does.
type outsideRow struct {
	name  string
	files map[string]string
	// file and protocol are what `oak protocol --tla` is given.
	file, protocol string
	// refused is the theorem the command names where it refuses.
	refused string
	// invariant says, where the command writes the module, that the module
	// and the configuration state the invariant `bounded`.
	invariant bool
}

// outsideRows are the rows of TestTheCommandRefusesAnInvariantStatedOutsideTheModule.
// Each is a program that builds and whose theorem the prover decides, as
// the invariant in every row that says `refused` or `invariant` and as a
// plain theorem in the two rows of a theorem that only looks like one.
func outsideRows() []outsideRow {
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
	const bounded = "bounded: theorem (s: %sGateState, d: %sGateData) { d.n <= u8(3) }"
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
	return []outsideRow{
		{name: "one file", file: "main.oak", protocol: "Gate", invariant: true, files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(gate(""), []string{theorem(""), "main: (): i32 = 42"}),
		}},
		{name: "the theorem in the module", file: "main.oak", protocol: "m.Gate", invariant: true, files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(theorem("")), one),
		}},
		{name: "a module and no theorem", file: "main.oak", protocol: "m.Gate", files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), one),
		}},
		{name: "the theorem in the enclosing package", file: "main.oak", protocol: "m.Gate", refused: "bounded", files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), []string{theorem("m.")}, one),
		}},
		{name: "the theorem in a module beside it, through the import", file: "main.oak", protocol: "m.Gate", refused: "bounded", files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), beside("import("+path+")", theorem("m.")), two),
		}},
		{name: "the theorem in a module beside it, through an alias", file: "main.oak", protocol: "m.Gate", refused: "bounded", files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), beside("g := import("+path+")", theorem("g.")), two),
		}},
		{name: "the theorem in a module beside it, through a selective import", file: "main.oak", protocol: "m.Gate", refused: "bounded", files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), beside("{ GateState, GateData } := import("+path+")", theorem("")), two),
		}},
		{name: "the theorem in a module beside it, through an open import", file: "main.oak", protocol: "m.Gate", refused: "bounded", files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), beside("open import("+path+")", theorem("")), two),
		}},
		// A theorem that only looks like one: the enclosing package's own
		// types of the spelling, and another shape than an invariant's.
		{name: "a theorem over the enclosing package's own types", file: "main.oak", protocol: "m.Gate", files: map[string]string{
			"oak.mod": mod,
			"main.oak": file(m(), []string{
				"GateState: type = struct { k: u8 }",
				"GateData: type = struct { n: u8 }",
				"own: theorem (s: GateState, d: GateData) { d.n == d.n }",
			}, one),
		}},
		{name: "a theorem over the data alone", file: "main.oak", protocol: "m.Gate", files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file(m(), []string{"wide: theorem (d: m.GateData) { d.n <= u8(255) }"}, one),
		}},
		// The command's reach: the theorem stands in a file the command is
		// not given, the importer's and another file of the package.
		{name: "a package in a directory, the theorem in its importer", file: "m/m.oak", protocol: "Gate", files: map[string]string{
			"oak.mod":  mod,
			"main.oak": file([]string{"import(" + path + ")", theorem("m.")}, one),
			"m/m.oak":  "package m\n\n" + strings.Join(append(gate("pub "), "pub run: (): i32 = 42"), "\n") + "\n",
		}},
		{name: "a package in a directory, the theorem in another file of it", file: "m/m.oak", protocol: "Gate", files: map[string]string{
			"oak.mod":    mod,
			"main.oak":   file([]string{"import(" + path + ")"}, one),
			"m/m.oak":    "package m\n\n" + strings.Join(append(gate("pub "), "pub run: (): i32 = 42"), "\n") + "\n",
			"m/laws.oak": "package m\n\n" + theorem("") + "\n",
		}},
	}
}

// write puts a row's files under dir.
func (row outsideRow) write(t *testing.T, dir string) {
	t.Helper()
	for name, text := range row.files {
		full := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// The command writes every invariant of the protocol it names, or says
// which it does not (library request D89).
//
// A theorem over a protocol's state and data is an invariant of the
// protocol: the prover decides it at the initial state and across every
// legal step (docs/spec/112-protocols.md section 4), and `oak protocol
// --tla` writes it into the module and names it in the configuration
// (`INVARIANT Invariant_<theorem>`), so that a model checker holds the
// machine to it. The command finds a protocol of a module nested in the
// file under `m.Name`, and reads the theorems among that module's
// declarations. A theorem that states the invariant from outside the
// module (in the enclosing package, through the module's name; in a
// module beside it, through the name its import binds, or with no
// qualifier under a selective or an open import) was left out: the module
// and the configuration held the type invariant alone, and a model checker
// given them was never asked the invariant. The command refuses such a
// file with the theorem's name, under `--tla` and under `--conform`, and
// writes nothing.
//
// A theorem that only looks like one is not refused: the enclosing
// package's own types of the spelling, and a theorem over the data alone,
// which no reader takes for an invariant.
//
// The last two rows are the command's reach. It reads one file: for a
// package in a directory it is given the file of the protocol, and a
// theorem that the package's importer states, or another file of the
// package, is in a file the command does not read. The module is written
// without that invariant, as it was.
func TestTheCommandRefusesAnInvariantStatedOutsideTheModule(t *testing.T) {
	for _, row := range outsideRows() {
		dir := t.TempDir()
		row.write(t, dir)
		source := filepath.Join(dir, filepath.FromSlash(row.file))
		module, cfg := filepath.Join(dir, "Gate.tla"), filepath.Join(dir, "Gate.cfg")
		var stdout, stderr bytes.Buffer
		code := protocol(&stdout, &stderr, options{tla: row.protocol, output: module, cfg: cfg}, source)
		if row.refused != "" {
			want := "oak protocol: theorem " + row.refused + " states an invariant of " + row.protocol + " from outside the module; this command writes the invariants declared in the module\n"
			if code != 1 || stderr.String() != want {
				t.Errorf("%s: --tla %s: exit %d, %q; want exit 1, %q", row.name, row.protocol, code, stderr.String(), want)
			}
			for _, written := range []string{module, cfg} {
				if _, err := os.Stat(written); err == nil {
					t.Errorf("%s: --tla %s wrote %s beside its refusal", row.name, row.protocol, filepath.Base(written))
				}
			}
			// The conformance check compares a hand-written module with
			// the same projection and the same theorems.
			against := filepath.Join(dir, "Hand.tla")
			if err := os.WriteFile(against, []byte("---- MODULE Hand ----\n====\n"), 0o644); err != nil {
				t.Fatal(err)
			}
			stdout.Reset()
			stderr.Reset()
			if code := conform(row.protocol, against, source, conformOptions{}, &stdout, &stderr); code != 2 || stderr.String() != want || stdout.Len() != 0 {
				t.Errorf("%s: --conform %s: exit %d, %q, %q; want exit 2, %q and no report", row.name, row.protocol, code, stderr.String(), stdout.String(), want)
			}
			continue
		}
		if code != 0 {
			t.Errorf("%s: --tla %s: exit %d, %q; want the module", row.name, row.protocol, code, stderr.String())
			continue
		}
		for _, written := range []struct{ path, line string }{{module, "Invariant_bounded =="}, {cfg, "INVARIANT Invariant_bounded\n"}} {
			text, err := os.ReadFile(written.path)
			if err != nil {
				t.Errorf("%s: %v", row.name, err)
				continue
			}
			if !strings.Contains(string(text), "TLCTypeOK") {
				t.Errorf("%s: %s does not state the type invariant:\n%s", row.name, filepath.Base(written.path), text)
			}
			if got := strings.Contains(string(text), written.line); got != row.invariant {
				t.Errorf("%s: %s states the invariant: %v, want %v:\n%s", row.name, filepath.Base(written.path), got, row.invariant, text)
			}
		}
	}
}

// TestWriteTheRowsOfAnInvariantStatedOutside writes the rows under the
// directory that OAK_PROTOCOLCMD_ROWS names, each under a directory of its
// number, with a line of what the command is given and does, for a run of
// the compiler and the prover over them from outside the tree. It is
// skipped without the variable.
func TestWriteTheRowsOfAnInvariantStatedOutside(t *testing.T) {
	dir := os.Getenv("OAK_PROTOCOLCMD_ROWS")
	if dir == "" {
		t.Skip("OAK_PROTOCOLCMD_ROWS names no directory")
	}
	var manifest strings.Builder
	for i, row := range outsideRows() {
		number := string(rune('a' + i))
		row.write(t, filepath.Join(dir, number))
		does := "written"
		switch {
		case row.refused != "":
			does = "refused " + row.refused
		case row.invariant:
			does = "written with the invariant"
		}
		manifest.WriteString(strings.Join([]string{number, row.file, row.protocol, does, row.name}, "\t") + "\n")
	}
	if err := os.WriteFile(filepath.Join(dir, "rows.tsv"), []byte(manifest.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}
