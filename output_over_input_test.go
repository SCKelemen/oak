package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/internal/cliapp"
)

// A command does not write over what it read (docs/spec/115-tooling.md
// section 1b; library request D71). The table below runs each path a
// command writes against each kind of path it can be given: a source of
// the package, a source of an imported package, the manifest, a directory,
// another file, a new path, and six other spellings of the source. Every
// cell runs in a scratch copy that the test makes for it: the sources of a
// cell are texts of this file, written under t.TempDir, so that no file
// of the tree is ever a path a command is given to write.
//
// Before the rule, 121 of the 260 cells left a file the command had read
// with other bytes, or without the file: `oak build -o p.oak p.oak`
// replaced the source with the executable and said `Built p.oak -> p.oak`.

// The sources of a cell. The module `over` is a program with a kernel, an
// exported function and a theorem, so that one package has something for
// every output of `oak build` and `oak prove`; it imports a package of
// its own module.
var outputFixture = map[string]string{
	"over/oak.mod": "module example.com/over\nversion 0.1.0\noak 0.1.0\n",
	"over/p.oak": `package main

import("example.com/over/util")

bump: (gid: u32, out: [*]u32): () (kernel) = {
  out[gid] = gid + u32(1)
}

pub answer: (): i32 = 42

align_down: theorem (x: u64) { ((x >> u64(3)) << u64(3)) <= x }

main: (): i32 = {
  cells: [4]u32 = [4]u32{ 0, 0, 0, 0 }
  bump(u32(2), span(&cells))
  cells[2] == u32(3) ? util.zero() | 1
}
`,
	"over/util/u.oak": "package util\n\npub zero: (): i32 = 0\n",
	"over/other.txt":  "a file that is no input of the command\n",
	"over/d/keep.txt": "a file in a directory\n",

	"tiny/t.oak":      "main: (): i32 = 0\n",
	"tiny/w.oak":      "add: (a: i32, b: i32): i32 = a + b\n",
	"tiny/other.txt":  "a file that is no input of the command\n",
	"tiny/d/keep.txt": "a file in a directory\n",

	"proto/door.oak": `Door: protocol = {
  initial Closed
  open(key: u8): Closed -> Opened when key == u8(7)
  shut(key: u8): Opened -> Closed
}

main: (): i32 = 0
`,
	// A protocol whose invariant does not hold, so that an exploration
	// has a trace to write.
	"proto/lamp.oak": `Lamp: protocol = {
  data { on: Bool }
  init { on: false }
  initial Idle
  press: Idle -> Idle then { data.on = true }
}

dark: invariant (s: LampState, d: LampData) { !d.on }

main: (): i32 = 0
`,
	"proto/other.txt":  "a file that is no input of the command\n",
	"proto/d/keep.txt": "a file in a directory\n",

	"tests/a_test.oak": `import(testing)
PropertyAlwaysPasses: (data: []u8): () { testing_classify(u32(1)) }
FuzzExport: (data: []u8): () {
  test_assume(len(data) > u32(0))
  test_check(data[0] != u8(7), u32(8080))
}
`,
	"tests/other.txt":  "a file that is no input of the command\n",
	"tests/d/keep.txt": "a file in a directory\n",
}

var overInputs = []string{"over/p.oak", "over/util/u.oak", "over/oak.mod"}

// outputRow is one path a command writes. X in args is the path under
// test. A row that the Oak assembler links names its target, so that the
// table is the same on every host.
type outputRow struct {
	// name names the row; flags lists the flags of the live command tree
	// whose value is the path, as "oak build --output"
	// (TestEveryFlagThatNamesAPathIsInTheTable).
	name  string
	flags []string
	args  []string
	// cwd is the directory of the fixture the command runs in, src the
	// source it reads there, and inputs the files it reads, from the root
	// of the cell.
	cwd, src string
	inputs   []string
	// label is how a refusal names the path: the flag. A row without one
	// writes files of names it makes under the path, or creates the path
	// and refuses whatever is there: it is held to leaving its inputs as
	// they are, and no refusal of this rule is expected of it.
	label string
	// refused is the exit status of a refusal, and fresh the status when
	// the path is a new one.
	refused, fresh int
	// warm is a command run first, with a build cache of the cell's own.
	warm []string
	env  map[string]string
}

const outputX = "@X"

var outputRows = []outputRow{
	{name: "build -o, compiled", flags: []string{"oak build --output"},
		args: []string{"build", "-o", outputX, "."}, cwd: "over", src: "p.oak", inputs: overInputs, label: "-o", refused: 1},
	{name: "build -o, from the cache", flags: []string{"oak build --output"},
		args: []string{"build", "-o", outputX, "."}, cwd: "over", src: "p.oak", inputs: overInputs, label: "-o", refused: 1,
		warm: []string{"build", "-o", "warm.bin", "."}},
	{name: "build --emit-c -o", flags: []string{"oak build --output"},
		args: []string{"build", "--emit-c", "-o", outputX, "."}, cwd: "over", src: "p.oak", inputs: overInputs, label: "-o", refused: 1},
	{name: "build --header", flags: []string{"oak build --header"},
		args: []string{"build", "--emit-c", "--header", outputX, "-o", "out.c", "."}, cwd: "over", src: "p.oak", inputs: overInputs, label: "--header", refused: 1},
	{name: "build --lean", flags: []string{"oak build --lean"},
		args: []string{"build", "--emit-c", "--lean", outputX, "-o", "out.c", "."}, cwd: "over", src: "p.oak", inputs: overInputs, label: "--lean", refused: 1},
	{name: "build --metal", flags: []string{"oak build --metal"},
		args: []string{"build", "--emit-c", "--metal", outputX, "-o", "out.c", "."}, cwd: "over", src: "p.oak", inputs: overInputs, label: "--metal", refused: 1},
	{name: "build --link oak -o", flags: []string{"oak build --output"},
		args: []string{"build", "--target", "darwin/arm64", "--link", "oak", "-o", outputX, "t.oak"}, cwd: "tiny", src: "t.oak", inputs: []string{"tiny/t.oak"}, label: "-o", refused: 1},
	{name: "build --link oak -o, an object", flags: []string{"oak build --output"},
		args: []string{"build", "--target", "freestanding/arm64", "--link", "oak", "-o", outputX, "t.oak"}, cwd: "tiny", src: "t.oak", inputs: []string{"tiny/t.oak"}, label: "-o", refused: 1},
	{name: "build --target core/wasm32 -o", flags: []string{"oak build --output"},
		args: []string{"build", "--target", "core/wasm32", "--wasm-exports", "add", "-o", outputX, "w.oak"}, cwd: "tiny", src: "w.oak", inputs: []string{"tiny/w.oak"}, label: "-o", refused: 1},
	{name: "protocol -o", flags: []string{"oak protocol --output"},
		args: []string{"protocol", "--tla", "Door", "-o", outputX, "door.oak"}, cwd: "proto", src: "door.oak", inputs: []string{"proto/door.oak"}, label: "-o", refused: 1},
	{name: "protocol --cfg", flags: []string{"oak protocol --cfg"},
		args: []string{"protocol", "--tla", "Door", "--cfg", outputX, "door.oak"}, cwd: "proto", src: "door.oak", inputs: []string{"proto/door.oak"}, label: "--cfg", refused: 1},
	{name: "protocol --out-dir", flags: []string{"oak protocol --out-dir"},
		args: []string{"protocol", "--conform", "Door", "--against", "hand.tla", "--tlc", "--out-dir", outputX, "door.oak"}, cwd: "proto", src: "door.oak",
		inputs: []string{"proto/door.oak", "proto/hand.tla"}, fresh: -1},
	{name: "prove --lean", flags: []string{"oak prove --lean"},
		args: []string{"prove", "--solver", "go", "--lean", outputX, "."}, cwd: "over", src: "p.oak", inputs: overInputs, label: "--lean", refused: 2},
	{name: "prove --cnf", flags: []string{"oak prove --cnf"},
		args: []string{"prove", "--solver", "go", "--cnf", outputX, "."}, cwd: "over", src: "p.oak", inputs: overInputs},
	{name: "prove --explore --replay-trace", flags: []string{"oak prove --replay-trace"},
		args: []string{"prove", "--explore", "--replay-trace", outputX, "lamp.oak"}, cwd: "proto", src: "lamp.oak", inputs: []string{"proto/lamp.oak"}, label: "--replay-trace", refused: 2, fresh: 1},
	{name: "test --emit-fuzz-harness", flags: []string{"oak test --emit-fuzz-harness"},
		args: []string{"test", "--fuzz", "^FuzzExport$", "--emit-fuzz-harness", outputX, "."}, cwd: "tests", src: "a_test.oak", inputs: []string{"tests/a_test.oak"}},
	{name: "test --campaign", flags: []string{"oak test --campaign"},
		args: []string{"test", "--run", "^PropertyAlwaysPasses$", "--runs", "5", "--campaign", outputX, "."}, cwd: "tests", src: "a_test.oak", inputs: []string{"tests/a_test.oak"}},
	{name: "mod pack -o", flags: []string{"oak mod pack --output"},
		args: []string{"mod", "pack", "-o", outputX, "."}, cwd: "over", src: "p.oak", inputs: overInputs, label: "-o", refused: 1},
	{name: "mod init [dir]", flags: []string{"oak mod init --dir"},
		args: []string{"mod", "init", "example.com/fresh", outputX}, cwd: "over", src: "p.oak", inputs: overInputs, fresh: 1},
}

// The kinds of path a row is run with.
var outputKinds = []struct {
	name string
	// path is the path under test, from the row's directory, and make
	// what the cell needs at it beyond the fixture.
	path func(row outputRow, dir string) string
	make func(row outputRow, dir string) error
	// same says that the path spells the source as the source is spelled,
	// once both are made absolute; the refusal then names the input once.
	same bool
}{
	{name: "a source of the package", path: func(row outputRow, _ string) string { return row.src }, same: true},
	{name: "a source of an imported package", path: func(row outputRow, _ string) string { return fromOver(row, "util/u.oak") }, same: true},
	{name: "the manifest", path: func(row outputRow, _ string) string { return fromOver(row, "oak.mod") }, same: true},
	{name: "a directory", path: func(outputRow, string) string { return "d" }},
	{name: "another file", path: func(outputRow, string) string { return "other.txt" }},
	{name: "a new path", path: func(outputRow, string) string { return "new.out" }},
	{name: "the source as ./name", path: func(row outputRow, _ string) string { return "./" + row.src }, same: true},
	{name: "the source through ..", path: func(row outputRow, _ string) string { return "d/../" + row.src }, same: true},
	{name: "a symbolic link to the source", path: func(outputRow, string) string { return "alias" },
		make: func(row outputRow, dir string) error { return os.Symlink(row.src, filepath.Join(dir, "alias")) }},
	{name: "a hard link to the source", path: func(outputRow, string) string { return "hard" },
		make: func(row outputRow, dir string) error {
			return os.Link(filepath.Join(dir, row.src), filepath.Join(dir, "hard"))
		}},
	{name: "the source in another case", path: func(row outputRow, _ string) string { return strings.ToUpper(row.src) }},
	{name: "the source by its absolute path", path: func(row outputRow, dir string) string { return filepath.Join(dir, row.src) }, same: true},
}

// fromOver spells a file of the module `over` from the row's directory.
func fromOver(row outputRow, file string) string {
	if row.cwd == "over" {
		return file
	}
	return "../over/" + file
}

// outputCell is a scratch copy of the fixture: its root, and the working
// directory the command runs in.
type outputCell struct {
	root, dir string
}

// newOutputCell writes the fixture under a directory of the test's own
// and makes the row's directory the working directory. hand, when it is
// not empty, is the TLA+ projection of the fixture's protocol, the
// hand-written module of the conformance row.
func newOutputCell(t *testing.T, cwd, hand string) outputCell {
	t.Helper()
	root := t.TempDir()
	// The paths of a cell are compared with what a command prints, which
	// spells the working directory as the system resolves it.
	if resolved, err := filepath.EvalSymlinks(root); err == nil {
		root = resolved
	}
	for name, text := range outputFixture {
		file := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if hand != "" {
		if err := os.WriteFile(filepath.Join(root, "proto", "hand.tla"), []byte(hand), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	dir := filepath.Join(root, cwd)
	t.Chdir(dir)
	return outputCell{root: root, dir: dir}
}

// snapshot is every entry of a cell, with the digest of each file and the
// target of each link, so that two of them tell what a command changed.
func (cell outputCell) snapshot(t *testing.T) map[string]string {
	t.Helper()
	entries := map[string]string{}
	err := filepath.WalkDir(cell.root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(cell.root, path)
		switch {
		case entry.IsDir():
			if entry.Name() == ".cache" {
				return filepath.SkipDir
			}
			entries[rel] = "directory"
		case entry.Type()&fs.ModeSymlink != 0:
			target, _ := os.Readlink(path)
			entries[rel] = "link to " + target
		default:
			data, err := os.ReadFile(path)
			if err != nil {
				return err
			}
			sum := sha256.Sum256(data)
			entries[rel] = fmt.Sprintf("file %d bytes %s", len(data), hex.EncodeToString(sum[:6]))
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return entries
}

// changes lists what differs between two snapshots of a cell.
func changes(before, after map[string]string) []string {
	var out []string
	for name, was := range before {
		switch is, ok := after[name]; {
		case !ok:
			out = append(out, name+": gone (was "+was+")")
		case is != was:
			out = append(out, name+": "+was+" -> "+is)
		}
	}
	for name, is := range after {
		if _, ok := before[name]; !ok {
			out = append(out, name+": new ("+is+")")
		}
	}
	sort.Strings(out)
	return out
}

// isAnInput reports whether path is one of the row's inputs, as files are
// compared: by what the names resolve to.
func (cell outputCell) isAnInput(path string, inputs []string) bool {
	target, err := os.Stat(path)
	if err != nil {
		return false
	}
	for _, input := range inputs {
		if info, err := os.Stat(filepath.Join(cell.root, input)); err == nil && os.SameFile(target, info) {
			return true
		}
	}
	return false
}

// runOutputCommand runs the command line in process, with a build cache
// that is off or the cell's own, and returns its status and what it
// printed on each stream.
func runOutputCommand(t *testing.T, cell outputCell, env map[string]string, cache bool, input string, args ...string) (int, string, string) {
	t.Helper()
	t.Setenv("OAKCACHE", "off")
	if cache {
		t.Setenv("OAKCACHE", filepath.Join(cell.root, ".cache"))
	}
	for name, value := range env {
		t.Setenv(name, strings.ReplaceAll(value, "@CWD", cell.dir))
	}
	var out, errs bytes.Buffer
	app := newApp(clix.WithAppIn(strings.NewReader(input)), clix.WithAppOut(&out), clix.WithAppErr(&errs))
	err := cliapp.RetiredFlag(app.Root, args)
	if err == nil {
		err = app.Run(context.Background(), args)
	}
	return cliapp.Exit(&errs, err), out.String(), errs.String()
}

// refusalLines are the lines of standard error that carry the code of
// this rule.
func refusalLines(stderr string) []string {
	var lines []string
	for _, line := range strings.Split(stderr, "\n") {
		if strings.HasPrefix(line, "error[OAK-C0501]: ") {
			lines = append(lines, line)
		}
	}
	return lines
}

// handWrittenDoor is the projection of the fixture's protocol, which the
// conformance row checks the protocol against as a hand-written module.
func handWrittenDoor(t *testing.T) string {
	t.Helper()
	cell := newOutputCell(t, "proto", "")
	status, out, errs := runOutputCommand(t, cell, nil, false, "", "protocol", "--tla", "Door", "door.oak")
	if status != 0 || !strings.Contains(out, "MODULE Door") {
		t.Fatalf("oak protocol --tla Door door.oak: status %d\n%s%s", status, out, errs)
	}
	return out
}

func TestNoCommandWritesOverWhatItRead(t *testing.T) {
	var hand string
	t.Run("the hand-written module", func(t *testing.T) { hand = handWrittenDoor(t) })
	ignoresCase := false
	t.Run("the volume", func(t *testing.T) {
		cell := newOutputCell(t, "over", "")
		_, err := os.Stat(filepath.Join(cell.dir, "P.OAK"))
		ignoresCase = err == nil
	})
	cells, refusals := 0, 0
	for _, row := range outputRows {
		for _, kind := range outputKinds {
			if kind.name == "the source in another case" && !ignoresCase {
				continue
			}
			cells++
			t.Run(row.name+"/"+kind.name, func(t *testing.T) {
				cell := newOutputCell(t, row.cwd, hand)
				path := kind.path(row, cell.dir)
				if kind.make != nil {
					if err := kind.make(row, cell.dir); err != nil {
						t.Fatal(err)
					}
				}
				args := make([]string, len(row.args))
				for i, arg := range row.args {
					args[i] = strings.ReplaceAll(arg, outputX, path)
				}
				if row.warm != nil {
					if status, out, errs := runOutputCommand(t, cell, row.env, true, "", row.warm...); status != 0 {
						t.Fatalf("oak %s: status %d\n%s%s", strings.Join(row.warm, " "), status, out, errs)
					}
				}
				input := cell.isAnInput(path, row.inputs)
				before := cell.snapshot(t)
				status, out, errs := runOutputCommand(t, cell, row.env, row.warm != nil, "", args...)
				changed := changes(before, cell.snapshot(t))
				command := "oak " + strings.Join(args, " ")

				// No cell leaves a file the command read with other bytes.
				for _, change := range changed {
					for _, in := range row.inputs {
						if strings.HasPrefix(change, in+": ") {
							t.Errorf("%s: status %d, and an input is not what it was: %s\n%s%s", command, status, change, out, errs)
						}
					}
				}
				lines := refusalLines(errs)
				switch {
				case input && row.label != "":
					// The path is an input: one line with the code, the
					// status of a path that cannot be written, and nothing
					// written or removed.
					refusals++
					want := fmt.Sprintf("error[OAK-C0501]: %s %s is a source file this command reads; nothing is written", row.label, path)
					switch {
					case kind.name == "the manifest":
						want = fmt.Sprintf("error[OAK-C0501]: %s %s is a manifest this command reads; nothing is written", row.label, path)
					case !kind.same:
						want = fmt.Sprintf("error[OAK-C0501]: %s %s is the source file %s, which this command reads; nothing is written", row.label, path, row.src)
					}
					if status != row.refused || len(lines) != 1 || lines[0] != want {
						t.Errorf("%s: status %d, want %d and the line\n  %s\ngot\n%s%s", command, status, row.refused, want, out, errs)
					}
					if len(changed) != 0 {
						t.Errorf("%s was refused and changed the directory:\n  %s", command, strings.Join(changed, "\n  "))
					}
				case len(lines) != 0:
					t.Errorf("%s: the path is no input, and it was refused as one:\n%s", command, errs)
				case kind.name == "a new path" && row.fresh >= 0:
					// What a successful command writes is what it wrote.
					if status != row.fresh {
						t.Errorf("%s: status %d, want %d\n%s%s", command, status, row.fresh, out, errs)
					}
					if _, err := os.Lstat(path); err != nil && row.name != "mod init [dir]" {
						t.Errorf("%s wrote nothing at %s\n%s%s", command, path, out, errs)
					}
				}
			})
		}
	}
	// A row that asks refuses the source by each of its spellings, and
	// the imported package's source and the manifest where the command
	// reads them.
	want := 0
	for _, row := range outputRows {
		if row.label == "" {
			continue
		}
		want += 6
		if ignoresCase {
			want++
		}
		if row.cwd == "over" {
			want += 2
		}
	}
	if refusals != want {
		t.Errorf("%d cells of %d were refused as an input, want %d", refusals, cells, want)
	}
}

// outputCase is a path that no flag names as it is written: a default
// name, a name the command makes from a flag's value, a file another flag
// names, the file of an environment variable, of a directive.
type outputCase struct {
	name string
	args []string
	cwd  string
	// make prepares the cell; it is given the root of the cell.
	make func(root string) error
	env  map[string]string
	// input is what the command is given on standard input (a session).
	input string
	// refused is the exit status of the refusal, and line the line of it;
	// an empty line says that the command is not refused.
	refused int
	line    string
	// status is the exit status where the command is not refused, and
	// inputs the files it reads, from the root of the cell.
	status int
	inputs []string
	// darwin says that the path is written on macOS alone.
	darwin bool
	// keeps is a file of the cell that the command leaves as it is, its
	// modification time included, and says what the command prints of it.
	keeps, says string
}

var outputCases = []outputCase{
	{name: "build: the one source has no suffix, and the default output is its name",
		args: []string{"build", "prog"}, cwd: "tiny",
		make: func(root string) error {
			return os.Rename(filepath.Join(root, "tiny/t.oak"), filepath.Join(root, "tiny/prog"))
		},
		refused: 1, line: "the default output prog is a source file this command reads; nothing is written", inputs: []string{"tiny/prog"}},
	{name: "build: the default output is a symbolic link to the source",
		args: []string{"build", "."}, cwd: "over",
		make:    func(root string) error { return os.Symlink("p.oak", filepath.Join(root, "over/over")) },
		refused: 1, line: "the default output over is the source file p.oak, which this command reads; nothing is written", inputs: overInputs},
	{name: "build: the default output is a hard link to the source",
		args: []string{"build", "."}, cwd: "over",
		make: func(root string) error {
			return os.Link(filepath.Join(root, "over/p.oak"), filepath.Join(root, "over/over"))
		},
		refused: 1, line: "the default output over is the source file p.oak, which this command reads; nothing is written", inputs: overInputs},
	{name: "build: nothing is at the default output",
		args: []string{"build", "."}, cwd: "over", inputs: overInputs},
	{name: "build --emit-c: the default output is a symbolic link to the source",
		args: []string{"build", "--emit-c", "."}, cwd: "over",
		make:    func(root string) error { return os.Symlink("p.oak", filepath.Join(root, "over/over.c")) },
		refused: 1, line: "the default output over.c is the source file p.oak, which this command reads; nothing is written", inputs: overInputs},
	{name: "build --emit-c: another file is at the default output",
		args: []string{"build", "--emit-c", "."}, cwd: "over",
		make: func(root string) error {
			return os.WriteFile(filepath.Join(root, "over/over.c"), []byte("int x;\n"), 0o644)
		}, inputs: overInputs},
	{name: "build --link oak -o name.o is written as name, a source",
		args: []string{"build", "--target", "darwin/arm64", "--link", "oak", "-o", "t.oak.o", "t.oak"}, cwd: "tiny",
		refused: 1, line: "the executable t.oak of -o t.oak.o is a source file this command reads; nothing is written", inputs: []string{"tiny/t.oak"}},
	{name: "build --link oak-image -o name is written as name.elf, a source",
		args: []string{"build", "--target", "freestanding/arm64", "--link", "oak-image", "-o", "x", "x.elf"}, cwd: "tiny",
		make: func(root string) error {
			return os.Rename(filepath.Join(root, "tiny/t.oak"), filepath.Join(root, "tiny/x.elf"))
		},
		refused: 1, line: "the executable x.elf of -o x is a source file this command reads; nothing is written", inputs: []string{"tiny/x.elf"}},
	{name: "build --debug: the debug map beside the output is the package directory",
		args: []string{"build", "--debug", "-o", "../prog", "."}, cwd: "prog.dSYM",
		make: func(root string) error {
			return os.Rename(filepath.Join(root, "over"), filepath.Join(root, "prog.dSYM"))
		},
		refused: 1, line: "the debug map ../prog.dSYM of -o ../prog is a directory that holds the manifest oak.mod, which this command reads; nothing is written",
		inputs: []string{"prog.dSYM/p.oak", "prog.dSYM/util/u.oak", "prog.dSYM/oak.mod"}, darwin: true},
	{name: "build: two outputs, and the second is a source: neither is written",
		args: []string{"build", "--emit-c", "--header", "fresh.h", "-o", "p.oak", "."}, cwd: "over",
		refused: 1, line: "-o p.oak is a source file this command reads; nothing is written", inputs: overInputs},
	{name: "the single-file mode: the C beside the source is a symbolic link to it",
		args: []string{"p.oak"}, cwd: "over",
		make:    func(root string) error { return os.Symlink("p.oak", filepath.Join(root, "over/p.c")) },
		refused: 1, line: "the default output p.c is the source file p.oak, which this command reads; nothing is written", inputs: overInputs},
	{name: "the single-file mode: the C beside the source is a hard link to it",
		args: []string{"p.oak"}, cwd: "over",
		make: func(root string) error {
			return os.Link(filepath.Join(root, "over/p.oak"), filepath.Join(root, "over/p.c"))
		},
		refused: 1, line: "the default output p.c is the source file p.oak, which this command reads; nothing is written", inputs: overInputs},
	{name: "the single-file mode: nothing is beside the source",
		args: []string{"p.oak"}, cwd: "over", inputs: overInputs},
	{name: "install: the executable in $OAKBIN is a symbolic link to the source",
		args: []string{"install", "."}, cwd: "over", env: map[string]string{"OAKBIN": "@CWD/bin"},
		make: func(root string) error {
			if err := os.Mkdir(filepath.Join(root, "over/bin"), 0o755); err != nil {
				return err
			}
			return os.Symlink("../p.oak", filepath.Join(root, "over/bin/over"))
		},
		refused: 1, line: "the executable @CWD/bin/over of $OAKBIN is the source file p.oak, which this command reads; nothing is written", inputs: overInputs},
	{name: "install: $OAKBIN is the package directory",
		args: []string{"install", "."}, cwd: "over", env: map[string]string{"OAKBIN": "@CWD"}, inputs: overInputs},
	{name: "mod pack: the default archive is a symbolic link to the source",
		args: []string{"mod", "pack", "."}, cwd: "over",
		make:    func(root string) error { return os.Symlink("p.oak", filepath.Join(root, "over/over-0.1.0.tar.gz")) },
		refused: 1, line: "the default output over-0.1.0.tar.gz is the source file p.oak, which this command reads; nothing is written", inputs: overInputs},
	{name: "mod pack: the archive of the run before is at the default name",
		args: []string{"mod", "pack", "."}, cwd: "over",
		make: func(root string) error {
			return os.WriteFile(filepath.Join(root, "over/over-0.1.0.tar.gz"), []byte("the archive of the run before\n"), 0o644)
		}, inputs: overInputs},
	{name: "mod pack -o: the snapshot of --previous",
		args: []string{"mod", "pack", "--previous", "prev.json", "-o", "prev.json", "."}, cwd: "over",
		make:    previousSnapshot,
		refused: 1, line: "-o prev.json is the file --previous names, which this command reads; nothing is written", inputs: append([]string{"over/prev.json"}, overInputs...)},
	{name: "prove --explore --replay-trace: the artifact beside the trace is a symbolic link to the source",
		args: []string{"prove", "--explore", "--replay-trace", "t.json", "lamp.oak"}, cwd: "proto",
		make:    func(root string) error { return os.Symlink("lamp.oak", filepath.Join(root, "proto/t.replay.json")) },
		refused: 2, line: "the replay artifact t.replay.json of --replay-trace t.json is the source file lamp.oak, which this command reads; nothing is written", inputs: []string{"proto/lamp.oak"}},
	{name: "prove --cnf: the clauses of a theorem are a symbolic link to the source",
		args: []string{"prove", "--solver", "go", "--cnf", "clauses", "."}, cwd: "over",
		make: func(root string) error {
			if err := os.Mkdir(filepath.Join(root, "over/clauses"), 0o755); err != nil {
				return err
			}
			return os.Symlink("../p.oak", filepath.Join(root, "over/clauses/align_down.cnf"))
		},
		refused: 2, line: "the clauses clauses/align_down.cnf of --cnf clauses is the source file p.oak, which this command reads; nothing is written", inputs: overInputs},
	{name: "prove --solver self --lean: the law file",
		args: []string{"prove", "--solver", "self", "--lean", "t.oak", "t.oak"}, cwd: "tiny",
		refused: 2, line: "--lean t.oak is a source file this command reads; nothing is written", inputs: []string{"tiny/t.oak"}},
	{name: "prove: OAK_SOLVER_DUMP names a source",
		args: []string{"prove", "--solver", "go", "."}, cwd: "over", env: map[string]string{"OAK_SOLVER_DUMP": "p.oak"},
		refused: 2, line: "OAK_SOLVER_DUMP=p.oak is a source file this command reads; nothing is written", inputs: overInputs},
	{name: "protocol --conform --out-dir: a generated module is the configuration of --against-cfg",
		args: []string{"protocol", "--conform", "Door", "--against", "hand.tla", "--against-cfg", "DoorRefinement.cfg", "--tlc", "--out-dir", ".", "door.oak"}, cwd: "proto",
		make: func(root string) error {
			return os.WriteFile(filepath.Join(root, "proto/DoorRefinement.cfg"), []byte("SPECIFICATION Spec\nCONSTANTS\n    Key = {0, 1, 2, 3, 4, 5, 6, 7, 8}\n"), 0o644)
		},
		refused: 2, line: "the module DoorRefinement.cfg of --out-dir . is the file --against-cfg names, which this command reads; nothing is written",
		inputs: []string{"proto/door.oak", "proto/hand.tla", "proto/DoorRefinement.cfg"}},
	{name: "protocol --conform --out-dir: the directory of the hand-written module, under its own name",
		args: []string{"protocol", "--conform", "Door", "--against", "Door.tla", "--tlc", "--out-dir", ".", "door.oak"}, cwd: "proto",
		make: func(root string) error {
			module := filepath.Join(root, "proto/Door.tla")
			if err := os.Rename(filepath.Join(root, "proto/hand.tla"), module); err != nil {
				return err
			}
			return os.Chtimes(module, longAgo, longAgo)
		},
		status: -1, inputs: []string{"proto/door.oak", "proto/Door.tla"},
		keeps: "proto/Door.tla", says: "Door.tla is the module that was given: it is read where it lies and was not written"},
	{name: "repl: :lean names a source the session imported",
		args: []string{"repl"}, cwd: "over",
		input:   "import(\"example.com/over/util\")\nutil.zero()\n:lean util/u.oak\n",
		refused: 1, line: ":lean util/u.oak is a source file this command reads; nothing is written", inputs: overInputs},
	{name: "repl: :lean check names a source the session imported",
		args: []string{"repl"}, cwd: "over",
		input:   "import(\"example.com/over/util\")\nutil.zero()\n:lean check util/u.oak\n",
		refused: 1, line: ":lean check util/u.oak is a source file this command reads; nothing is written", inputs: overInputs},
	{name: "repl: :lean names a new file",
		args: []string{"repl"}, cwd: "over",
		input: "import(\"example.com/over/util\")\nutil.zero()\n:lean fresh.lean\n", inputs: overInputs},
}

// longAgo is a modification time no command of a test gives a file.
var longAgo = time.Date(2001, 1, 1, 0, 0, 0, 0, time.UTC)

// previousSnapshot writes the API snapshot of the fixture's module beside
// it and then raises the module's version, so that `oak mod pack
// --previous` has a snapshot to hold the bump to.
func previousSnapshot(root string) error {
	var out, errs bytes.Buffer
	if status := oakCLI(&out, &errs, "mod", "api", filepath.Join(root, "over")); status != 0 {
		return fmt.Errorf("oak mod api: status %d\n%s", status, errs.String())
	}
	if err := os.WriteFile(filepath.Join(root, "over/prev.json"), out.Bytes(), 0o644); err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(root, "over/oak.mod"), []byte("module example.com/over\nversion 0.1.1\noak 0.1.0\n"), 0o644)
}

func TestNoCommandWritesOverWhatItReadByAPathNoFlagNames(t *testing.T) {
	var hand string
	t.Run("the hand-written module", func(t *testing.T) { hand = handWrittenDoor(t) })
	for _, c := range outputCases {
		t.Run(c.name, func(t *testing.T) {
			if c.darwin && runtime.GOOS != "darwin" {
				t.Skip("the debug map beside an executable is macOS's")
			}
			cell := newOutputCell(t, ".", hand)
			if c.make != nil {
				if err := c.make(cell.root); err != nil {
					t.Fatal(err)
				}
			}
			cell.dir = filepath.Join(cell.root, c.cwd)
			t.Chdir(cell.dir)
			before := cell.snapshot(t)
			status, out, errs := runOutputCommand(t, cell, c.env, false, c.input, c.args...)
			changed := changes(before, cell.snapshot(t))
			command := "oak " + strings.Join(c.args, " ")
			for _, change := range changed {
				for _, in := range c.inputs {
					if strings.HasPrefix(change, in+": ") {
						t.Errorf("%s: status %d, and an input is not what it was: %s\n%s%s", command, status, change, out, errs)
					}
				}
			}
			if c.keeps != "" {
				// The file is not written at all: a write of the bytes
				// that were read from it truncates it first.
				info, err := os.Stat(filepath.Join(cell.root, c.keeps))
				if err != nil || !info.ModTime().Equal(longAgo) {
					t.Errorf("%s: %s was written (%v, modified %v)\n%s%s", command, c.keeps, err, info.ModTime(), out, errs)
				}
				if !strings.Contains(out, c.says) {
					t.Errorf("%s does not say %q:\n%s%s", command, c.says, out, errs)
				}
			}
			lines := refusalLines(errs)
			if c.line == "" {
				if len(lines) != 0 || (c.status >= 0 && status != c.status) {
					t.Errorf("%s: status %d, want %d and no refusal\n%s%s", command, status, c.status, out, errs)
				}
				if len(changed) == 0 {
					t.Errorf("%s wrote nothing\n%s%s", command, out, errs)
				}
				return
			}
			want := "error[OAK-C0501]: " + strings.ReplaceAll(c.line, "@CWD", cell.dir)
			if status != c.refused || len(lines) != 1 || lines[0] != want {
				t.Errorf("%s: status %d, want %d and the line\n  %s\ngot\n%s%s", command, status, c.refused, want, out, errs)
			}
			if len(changed) != 0 {
				t.Errorf("%s was refused and changed the directory:\n  %s", command, strings.Join(changed, "\n  "))
			}
		})
	}
}

// What every flag that takes a value names, for each command of the live
// tree. A flag that names a path the command writes has a row of the
// table above, or the reason it needs none; every other flag is listed
// with what it names instead. A flag that is in neither list fails the
// test: whoever adds a flag says here whether the command writes what it
// names, and gives it a row if it does.
var flagsThatNameAPathWritten = map[string]string{
	"oak build --output":           "row",
	"oak build --header":           "row",
	"oak build --lean":             "row",
	"oak build --metal":            "row",
	"oak protocol --output":        "row",
	"oak protocol --cfg":           "row",
	"oak protocol --out-dir":       "row",
	"oak prove --lean":             "row",
	"oak prove --cnf":              "row",
	"oak prove --replay-trace":     "row",
	"oak test --emit-fuzz-harness": "row",
	"oak test --campaign":          "row",
	"oak mod pack --output":        "row",
	"oak mod init --dir":           "row",
	// What these are given is what they rewrite, which is what they are
	// for (docs/spec/115-tooling.md section 1b).
	"oak fmt --paths":      "rewrites the files it is given, with --write",
	"oak mod tidy --dir":   "rewrites the manifest of the directory, with --write",
	"oak mod edit --dir":   "rewrites the manifest of the directory",
	"oak mod vendor --dir": "replaces the vendor directory of the module",
	// The single-file mode writes the C beside the file it is given.
	"oak --file": "the default name beside the file (outputCases)",
}

// flagsThatNameNoPathWritten lists every other flag that takes a value,
// by what it names.
var flagsThatNameNoPathWritten = map[string][]string{
	"a package, a directory or a file the command reads": {
		"oak build --packages", "oak run --package", "oak install --package", "oak vet --packages", "oak test --packages",
		"oak list --package", "oak doc --args", "oak mod download --dir", "oak mod verify --dir", "oak mod graph --dir",
		"oak mod why --dir", "oak mod api --dir", "oak mod diff --previous", "oak mod diff --current", "oak mod bump --previous",
		"oak mod bump --current", "oak mod compat --snapshot", "oak mod compat --dir", "oak mod pack --dir", "oak mod pack --previous",
		"oak mod upgrade --dir", "oak mod upgrade --snapshots", "oak mod try --dir", "oak mod try --candidate", "oak protocol --source",
		"oak protocol --against", "oak protocol --against-cfg", "oak prove --package", "oak prove --replay", "oak prove --candidates",
		"oak prove --solver-module", "oak test --adapter", "oak test --replay",
	},
	"a program the command starts": {"oak test --cc", "oak prove --lean-binary"},
	"a name, a mode or a number": {
		"oak build --wasm-exports", "oak build --entry", "oak build --target", "oak build --cpu", "oak build --opt",
		"oak build --lean-namespace", "oak build --lean-floats", "oak build --profile", "oak build --asm", "oak build --link",
		"oak run --profile", "oak run --target", "oak run --cpu", "oak run --opt", "oak run --asm", "oak run --args",
		"oak install --profile", "oak install --target", "oak install --cpu", "oak install --opt", "oak vet --profile",
		"oak test --profile", "oak test --target", "oak test --cpu", "oak test --runs", "oak test --max-bytes", "oak test --seed",
		"oak test --shrink", "oak test --max-discards", "oak test --max-executions", "oak test --timeout", "oak test --timeout-retries", "oak test --build-timeout",
		"oak test --shrink-timeout", "oak test --run", "oak test --fuzz", "oak test --sim", "oak test --cover", "oak test --workers",
		"oak test --preemptions", "oak test --stale-reads", "oak doc --package", "oak mod init --module-path", "oak mod edit --require",
		"oak mod edit --droprequire", "oak mod edit --replace", "oak mod edit --dropreplace", "oak mod edit --module-version",
		"oak mod edit --profile", "oak mod why --import-path", "oak mod api --package", "oak mod api --package-version",
		"oak mod pack --url", "oak mod try --path", "oak env --names", "oak lsp --clientProcessId", "oak protocol --tla",
		"oak protocol --conform", "oak protocol --map", "oak prove --certify", "oak prove --require", "oak prove --cases",
		"oak prove --conflicts", "oak prove --timeout", "oak prove --solver", "oak prove --cross", "oak prove --synthesize",
		"oak prove --synthesis-rounds", "oak prove --max-states", "oak help --command", "oak autocomplete --shell",
	},
}

func TestEveryFlagThatNamesAPathIsInTheTable(t *testing.T) {
	rows := map[string]bool{}
	for _, row := range outputRows {
		for _, flag := range row.flags {
			rows[flag] = true
		}
	}
	other := map[string]string{}
	for what, flags := range flagsThatNameNoPathWritten {
		for _, flag := range flags {
			if _, twice := other[flag]; twice {
				t.Errorf("%s is listed twice", flag)
			}
			other[flag] = what
		}
	}
	seen := map[string]bool{}
	var walk func(cmd *clix.Command, path string)
	walk = func(cmd *clix.Command, path string) {
		if cmd.Hidden {
			return
		}
		for _, flag := range cmd.Flags.Flags() {
			if cliapp.IsSwitch(flag) {
				continue
			}
			name := path + " --" + flag.Name
			seen[name] = true
			reason, writes := flagsThatNameAPathWritten[name]
			_, reads := other[name]
			switch {
			case writes && reads:
				t.Errorf("%s is in both lists", name)
			case writes && reason == "row" && !rows[name]:
				t.Errorf("%s names a path the command writes and has no row in outputRows", name)
			case !writes && !reads:
				t.Errorf("%s takes a value and is in neither list of this file: if the command writes the path it names, add it to flagsThatNameAPathWritten and give it a row in outputRows; if not, add it to flagsThatNameNoPathWritten", name)
			}
		}
		for _, child := range cmd.Children {
			walk(child, path+" "+child.Name)
		}
	}
	walk(newApp().Root, "oak")
	for name := range flagsThatNameAPathWritten {
		if !seen[name] {
			t.Errorf("%s is listed and no command has it", name)
		}
	}
	for name := range other {
		if !seen[name] {
			t.Errorf("%s is listed and no command has it", name)
		}
	}
	for name := range rows {
		if _, listed := flagsThatNameAPathWritten[name]; !listed {
			t.Errorf("a row of outputRows names %s, which is not in flagsThatNameAPathWritten", name)
		}
	}
}
