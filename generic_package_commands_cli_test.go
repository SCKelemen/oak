package main

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// The commands of the oak command line over a module that holds a generic
// package (docs/spec/115-tooling.md section 1, "Generic packages";
// docs/spec/83-modules.md section 6.7). A generic package is a template and
// no root of a build (OAK-M0305), and twelve command lines that build each
// package of a module as a root refused the whole module for holding one:
// oak mod api, diff, bump and pack, oak doc and oak doc of a directory,
// oak list in three forms, oak mod why, oak vet ./... and oak build ./....
// All but the last now go on without it: they leave the package out and
// name it on standard error, and oak list lists it from its source. oak
// build over a pattern and oak run are as they were.
//
// The table is the one the change was made from: four modules, each a
// program and a package beside it, and with them nothing (the control), a
// generic package, a package that does not check, or a package that is a
// clause alone beside a directory of test files and an empty one. Every
// command line is run in each module, and its status and both streams are
// held. The control's rows are what the commands gave before the change,
// byte for byte, and the other modules state only where they differ from
// it.

// commandResult is what a command line gives: its exit status and its two
// streams. In a text, {m} is the module's name, <mod> its directory and
// <out> the scratch directory of the run.
type commandResult struct {
	status         int
	stdout, stderr string
}

const (
	commandTableSnapshot = `{
  "module": "example.com/{m}",
  "version": "0.1.0",
  "packages": {
    "example.com/{m}": {
      "package": "example.com/{m}",
      "version": "0.1.0",
      "exports": {}
    },
{special}    "example.com/{m}/geo": {
      "package": "example.com/{m}/geo",
      "version": "0.1.0",
      "exports": {
        "Point": {
          "kind": "struct",
          "type": "record{x:i32,y:i32}",
          "abi": "size=8;align=4;packed=false;declared-align=0;x@0:4;y@4:4"
        },
        "sum": {
          "kind": "function",
          "type": "fn(Point)->i32"
        }
      }
    }
  }
}
`
	commandTableGeo     = "package example.com/{m}/geo\n    pub Point: type = record{x:i32,y:i32}\n    pub sum: fn(Point)->i32\n\n"
	commandTableSum     = "package example.com/{m}/geo\n    pub sum: fn(Point)->i32\n\n"
	commandTableWhy     = "# example.com/{m}\nexample.com/{m}\nexample.com/{m}/geo\n"
	commandTablePacked  = "wrote <out>/{m}.tar.gz (<n> bytes, {n} packages)\nrequire example.com/{m} 0.1.0 <url> sha256:<digest>\n"
	commandTableLeftOut = "oak {command}: example.com/generic/pair (pair) is a generic package and is left out: it is built where a package imports it with arguments (docs/spec/83-modules.md section 6.7)\n"
	commandTableGeneric = "modules failed:\nerror[OAK-M0305]: <mod>/pair/pair.oak:1:1: generic package example.com/generic/pair cannot be the root of a build\n"
	commandTableRefused = "typecheck failed:\nerror[OAK-T1001]: <mod>/bad/bad.oak:3:28: [type error] undefined variable: missing\n"
)

// commandTableListed is `oak list --json` for packages given as path
// suffix, directory suffix and imports; an empty directory is an instance,
// which has none.
func commandTableListed(entries ...[3]string) string {
	var b strings.Builder
	b.WriteString("[\n")
	for i, entry := range entries {
		b.WriteString("  {\n    \"path\": \"example.com/{m}" + entry[0] + "\",\n")
		if entry[1] != "-" {
			b.WriteString("    \"dir\": \"<mod>" + entry[1] + "\",\n")
		}
		b.WriteString("    \"module\": \"example.com/{m}\",\n")
		if entry[2] == "" {
			b.WriteString("    \"imports\": []\n")
		} else {
			b.WriteString("    \"imports\": [\n      \"" + strings.Join(strings.Split(entry[2], " "), "\",\n      \"") + "\"\n    ]\n")
		}
		if i == len(entries)-1 {
			b.WriteString("  }\n")
		} else {
			b.WriteString("  },\n")
		}
	}
	b.WriteString("]\n")
	return b.String()
}

// commandTable is the command lines, in the order they are run, each with
// what the control module gives. A command that packs or lists the tree
// stands before the ones that write into it.
var commandTable = []struct {
	line string
	commandResult
}{
	{"mod api", commandResult{0, strings.Replace(commandTableSnapshot, "{special}", "", 1), ""}},
	{"mod api --package geo", commandResult{0, "{\n  \"package\": \"geo\",\n  \"version\": \"0.0.0\",\n  \"exports\": {}\n}\n", ""}},
	{"mod diff <out>/previous.json", commandResult{0, "required change: patch; required version: 0.1.1\n", ""}},
	{"mod bump <out>/previous.json", commandResult{1, "required change: patch; required version: 0.1.1\n", "oak mod bump: patch API change requires version 0.1.1; declared 0.1.0\n"}},
	{"mod pack -o <out>/{m}.tar.gz", commandResult{0, strings.Replace(commandTablePacked, "{n}", "2", 1), ""}},
	{"doc", commandResult{0, commandTableGeo, ""}},
	{"doc geo", commandResult{0, commandTableGeo, ""}},
	{"doc sum", commandResult{0, commandTableSum, ""}},
	{"doc --package example.com/{m}/geo", commandResult{0, commandTableGeo, ""}},
	{"doc geo.sum", commandResult{0, commandTableSum, ""}},
	{"list", commandResult{0, "example.com/{m}\n\texample.com/{m}/geo\nexample.com/{m}/geo\n", ""}},
	{"list --json", commandResult{0, commandTableListed([3]string{"", "", "example.com/{m}/geo"}, [3]string{"/geo", "/geo", ""}), ""}},
	{"list --deps", commandResult{0, "example.com/{m}\n\texample.com/{m}/geo\nexample.com/{m}/geo\n", ""}},
	{"list geo", commandResult{0, "example.com/{m}/geo\n", ""}},
	{"list ./geo/...", commandResult{0, "example.com/{m}/geo\n", ""}},
	{"mod why example.com/{m}/geo", commandResult{0, commandTableWhy, ""}},
	{"mod why example.com/{m}", commandResult{0, commandTableWhy, ""}},
	{"vet ./...", commandResult{0, ".: no recorded assumptions\ngeo: no recorded assumptions\n", ""}},
	{"vet .", commandResult{0, ".: no recorded assumptions\n", ""}},
	{"vet ./geo/...", commandResult{0, "geo: no recorded assumptions\n", ""}},
	{"vet geo", commandResult{0, "geo: no recorded assumptions\n", ""}},
	{"build --emit-c -o <out>/out.c .", commandResult{0, "Built . -> <out>/out.c\n", ""}},
	{"build ./...", commandResult{0, "Built . -> {m}\nChecked geo (library)\n", ""}},
	{"prove --solver go ./...", commandResult{2, "", "oak prove: stat ...: no such file or directory\n"}},
	{"prove --solver go .", commandResult{0, "oak prove: no theorems\n", ""}},
	{"test --list ./...", commandResult{2, "", "no matching Oak tests\n"}},
	{"mod tidy", commandResult{0, "oak.mod is tidy\n", ""}},
	{"mod graph", commandResult{0, "", ""}},
	{"mod bump", commandResult{2, "", "missing required flags: --previous\n"}},
	{"mod vendor", commandResult{0, "nothing to vendor\n", ""}},
	{"mod verify", commandResult{0, "all 0 cached module(s) verified\n", ""}},
	{"fmt -l .", commandResult{0, "", ""}},
	{"run .", commandResult{0, "", ""}},
	{"install ./...", commandResult{2, "", "oak install: ./... is a package pattern, and oak install installs one program: name its package directory\n"}},
}

// commandTableSpecial is where a module's rows are not the control's.
var commandTableSpecial = map[string]map[string]commandResult{
	// A generic package beside the two: every command that builds each
	// package as a root gives what the control gives and names the package
	// it left out. oak list lists it from its source, and the instance the
	// program makes under the instance's path. oak build over a pattern
	// refuses it, as before.
	"generic": {
		"mod api":                      {0, strings.Replace(commandTableSnapshot, "{special}", "", 1), strings.Replace(commandTableLeftOut, "{command}", "mod api", 1)},
		"mod diff <out>/previous.json": {0, "required change: patch; required version: 0.1.1\n", strings.Replace(commandTableLeftOut, "{command}", "mod diff", 1)},
		"mod bump <out>/previous.json": {1, "required change: patch; required version: 0.1.1\n", strings.Replace(commandTableLeftOut, "{command}", "mod bump", 1) + "oak mod bump: patch API change requires version 0.1.1; declared 0.1.0\n"},
		"mod pack -o <out>/{m}.tar.gz": {0, strings.Replace(commandTablePacked, "{n}", "2", 1), strings.Replace(commandTableLeftOut, "{command}", "mod pack", 1)},
		"doc":                          {0, commandTableGeo, strings.Replace(commandTableLeftOut, "{command}", "doc", 1)},
		"doc sum":                      {0, commandTableSum, strings.Replace(commandTableLeftOut, "{command}", "doc", 1)},
		"list":                         {0, "example.com/{m}\n\texample.com/{m}/geo\n\texample.com/{m}/pair@u8\nexample.com/{m}/geo\nexample.com/{m}/pair\nexample.com/{m}/pair@u8\n", ""},
		"list --json":                  {0, commandTableListed([3]string{"", "", "example.com/{m}/geo example.com/{m}/pair@u8"}, [3]string{"/geo", "/geo", ""}, [3]string{"/pair", "/pair", ""}, [3]string{"/pair@u8", "-", ""}), ""},
		"list --deps":                  {0, "example.com/{m}\n\texample.com/{m}/geo\n\texample.com/{m}/pair@u8\nexample.com/{m}/geo\nexample.com/{m}/pair\nexample.com/{m}/pair@u8\n", ""},
		"mod why example.com/{m}/geo":  {0, commandTableWhy, strings.Replace(commandTableLeftOut, "{command}", "mod why", 1)},
		"mod why example.com/{m}":      {0, commandTableWhy, strings.Replace(commandTableLeftOut, "{command}", "mod why", 1)},
		"vet ./...":                    {0, ".: no recorded assumptions\ngeo: no recorded assumptions\n", strings.Replace(commandTableLeftOut, "{command}", "vet", 1)},
		"build ./...":                  {1, "Built . -> {m}\nChecked geo (library)\n", commandTableGeneric},
	},
	// A package that does not check: the commands that build every package
	// fail on it, as before. oak doc of the directory beside it documents
	// that directory: it used to fail with the error of the other package.
	"refused": {
		"mod api":                      {1, "", "oak mod: package example.com/refused/bad: " + commandTableRefused},
		"mod diff <out>/previous.json": {1, "", "oak mod: package example.com/refused/bad: " + commandTableRefused},
		"mod bump <out>/previous.json": {1, "", "oak mod: package example.com/refused/bad: " + commandTableRefused},
		"mod pack -o <out>/{m}.tar.gz": {1, "", "oak mod pack: package example.com/refused/bad: " + commandTableRefused},
		"doc":                          {1, "", "oak doc: package example.com/refused/bad: " + commandTableRefused},
		"doc sum":                      {1, "", "oak doc: package example.com/refused/bad: " + commandTableRefused},
		"list":                         {0, "example.com/{m}\n\texample.com/{m}/geo\nexample.com/{m}/bad\nexample.com/{m}/geo\n", ""},
		"list --json":                  {0, commandTableListed([3]string{"", "", "example.com/{m}/geo"}, [3]string{"/bad", "/bad", ""}, [3]string{"/geo", "/geo", ""}), ""},
		"list --deps":                  {0, "example.com/{m}\n\texample.com/{m}/geo\nexample.com/{m}/bad\nexample.com/{m}/geo\n", ""},
		"vet ./...":                    {1, ".: no recorded assumptions\ngeo: no recorded assumptions\n", commandTableRefused},
		"build ./...":                  {1, "Built . -> {m}\nChecked geo (library)\n", commandTableRefused},
	},
	// A package that is a clause alone is one more package; a directory of
	// test files alone is one for oak test only, and an empty one for none.
	"empty": {
		"mod api":                      {0, strings.Replace(commandTableSnapshot, "{special}", "    \"example.com/{m}/clause\": {\n      \"package\": \"example.com/{m}/clause\",\n      \"version\": \"0.1.0\",\n      \"exports\": {}\n    },\n", 1), ""},
		"mod diff <out>/previous.json": {0, "example.com/{m}/clause: package added (minor)\nrequired change: minor; required version: 0.2.0\n", ""},
		"mod bump <out>/previous.json": {1, "example.com/{m}/clause: package added (minor)\nrequired change: minor; required version: 0.2.0\n", "oak mod bump: minor API change requires version 0.2.0; declared 0.1.0\n"},
		"mod pack -o <out>/{m}.tar.gz": {0, strings.Replace(commandTablePacked, "{n}", "3", 1), ""},
		"list":                         {0, "example.com/{m}\n\texample.com/{m}/geo\nexample.com/{m}/clause\nexample.com/{m}/geo\n", ""},
		"list --json":                  {0, commandTableListed([3]string{"", "", "example.com/{m}/geo"}, [3]string{"/clause", "/clause", ""}, [3]string{"/geo", "/geo", ""}), ""},
		"list --deps":                  {0, "example.com/{m}\n\texample.com/{m}/geo\nexample.com/{m}/clause\nexample.com/{m}/geo\n", ""},
		"vet ./...":                    {0, ".: no recorded assumptions\nclause: no recorded assumptions\ngeo: no recorded assumptions\n", ""},
		"build ./...":                  {0, "Built . -> {m}\nChecked clause (library)\nChecked geo (library)\n", ""},
		"test --list ./...":            {0, "LIST <mod>/onlytests/TestNothing (0 cases, 0 discarded, seed 1)\n", ""},
	},
}

// commandTableModule writes one module of the table in a directory of the
// module's name, which is the name `oak build` gives its program, and
// returns that directory with the files of the same module without its
// special package.
func commandTableModule(t *testing.T, name string) (module string, without map[string]string) {
	t.Helper()
	const geo = "package geo\n\npub Point: type = struct { x: i32, y: i32 }\npub sum: (p: Point): i32 = p.x + p.y\n"
	manifest := "module example.com/" + name + "\noak 0.1.0\nversion 0.1.0\n"
	program := "package main\n\nimport(\"example.com/" + name + "/geo\")\n\nmain: (): i32 = geo.sum(geo.Point { x: 20, y: 22 }) - 42\n"
	without = map[string]string{"oak.mod": manifest, "geo/geo.oak": geo, "main.oak": program}
	files := map[string]string{"oak.mod": manifest, "geo/geo.oak": geo, "main.oak": program}
	switch name {
	case "generic":
		files["main.oak"] = "package main\n\nimport(\"example.com/generic/geo\")\nbytes := import(\"example.com/generic/pair\")[u8]\n\nmain: (): i32 = geo.sum(geo.Point { x: 20, y: 22 }) - 41 - i32_bits_u32(bytes.one())\n"
		files["pair/pair.oak"] = "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n"
	case "refused":
		files["bad/bad.oak"] = "package bad\n\npub wrong: (n: u32): u32 = missing(n)\n"
	case "empty":
		files["clause/clause.oak"] = "package clause\n"
		files["onlytests/onlytests_test.oak"] = "package onlytests\n\nimport(testing)\n\nTestNothing: (): () { test_check(true, u32(1)) }\n"
	}
	placed := map[string]string{}
	for file, text := range files {
		placed[name+"/"+file] = text
	}
	module = filepath.Join(writeTree(t, placed), name)
	if name == "empty" {
		if err := os.Mkdir(filepath.Join(module, "nothing"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	return module, without
}

var (
	commandTableBytes  = regexp.MustCompile(`\(\d+ bytes, `)
	commandTableDigest = regexp.MustCompile(`sha256:[0-9a-f]{64}`)
)

// runCommandLine runs one command line of the table in the working
// directory and returns what it gave, with the module's directory, the
// scratch directory, and the size and digest of an archive written out of
// the text.
func runCommandLine(t *testing.T, line, name, module, out string) commandResult {
	t.Helper()
	fill := strings.NewReplacer("{m}", name, "<out>", out)
	var stdout, stderr bytes.Buffer
	status := oakCLI(&stdout, &stderr, strings.Fields(fill.Replace(line))...)
	clean := func(text string) string {
		for _, dir := range []struct{ path, name string }{{module, "<mod>"}, {out, "<out>"}} {
			if real, err := filepath.EvalSymlinks(dir.path); err == nil {
				text = strings.ReplaceAll(text, real, dir.name)
			}
			text = strings.ReplaceAll(text, dir.path, dir.name)
		}
		text = commandTableBytes.ReplaceAllString(text, "(<n> bytes, ")
		return commandTableDigest.ReplaceAllString(text, "sha256:<digest>")
	}
	return commandResult{status, clean(stdout.String()), clean(stderr.String())}
}

func TestCommandsOverAModuleWithAGenericPackage(t *testing.T) {
	if len(commandTableSpecial["control"]) != 0 {
		t.Fatal("the control module has rows of its own: its rows are the table's")
	}
	// Nothing is read from what an earlier run left: a program the build
	// cache holds is reported as cached.
	t.Setenv("OAKCACHE", t.TempDir())
	t.Setenv("OAKMODCACHE", t.TempDir())
	t.Setenv("OAKBIN", t.TempDir())
	for _, name := range []string{"control", "generic", "refused", "empty"} {
		t.Run(name, func(t *testing.T) {
			module, without := commandTableModule(t, name)
			out := t.TempDir()
			// The snapshot the module is compared with: the module without
			// its special package, at the same version.
			t.Chdir(writeTree(t, without))
			var previous, stderr bytes.Buffer
			if status := oakCLI(&previous, &stderr, "mod", "api"); status != 0 {
				t.Fatalf("oak mod api of the module without its special package: exit %d\n%s", status, stderr.String())
			}
			if err := os.WriteFile(filepath.Join(out, "previous.json"), previous.Bytes(), 0o644); err != nil {
				t.Fatal(err)
			}
			t.Chdir(module)
			special := commandTableSpecial[name]
			used := map[string]bool{}
			for _, row := range commandTable {
				want := row.commandResult
				if other, differs := special[row.line]; differs {
					want, used[row.line] = other, true
				}
				fill := strings.NewReplacer("{m}", name)
				want.stdout, want.stderr = fill.Replace(want.stdout), fill.Replace(want.stderr)
				got := runCommandLine(t, row.line, name, module, out)
				if got != want {
					t.Errorf("oak %s\n got: exit %d\n%s%s\nwant: exit %d\n%s%s", fill.Replace(row.line),
						got.status, indentStream("out", got.stdout), indentStream("err", got.stderr),
						want.status, indentStream("out", want.stdout), indentStream("err", want.stderr))
				}
			}
			for line := range special {
				if !used[line] {
					t.Errorf("the module states a row for %q, which is no command line of the table", line)
				}
			}
		})
	}
}

// indentStream renders a stream of a command for a failure message.
func indentStream(name, text string) string {
	if text == "" {
		return ""
	}
	return "  " + name + ": " + strings.ReplaceAll(strings.TrimSuffix(text, "\n"), "\n", "\n       ") + "\n"
}

// What names a generic package itself asks for it as the root of a build,
// and is refused as before (OAK-M0305): oak vet, oak doc --package and a
// qualified name, oak build and oak run. A pattern or a directory that
// reaches it leaves it out; oak list lists it; oak mod why finds the
// import of an instance of it.
func TestCommandsNamingAGenericPackage(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	module, _ := commandTableModule(t, "generic")
	out := t.TempDir()
	t.Chdir(module)
	leftOut := func(command string) string {
		return strings.Replace(commandTableLeftOut, "{command}", command, 1)
	}
	for _, c := range []struct {
		line string
		want commandResult
	}{
		{"vet ./pair", commandResult{1, "", commandTableGeneric}},
		{"vet pair", commandResult{1, "", commandTableGeneric}},
		{"vet ./pair/...", commandResult{0, "", leftOut("vet")}},
		{"vet ./geo/... ./pair", commandResult{1, "geo: no recorded assumptions\n", commandTableGeneric}},
		{"vet ./... ./pair", commandResult{1, ".: no recorded assumptions\ngeo: no recorded assumptions\n", commandTableGeneric}},
		{"vet ./geo/... ./pair/...", commandResult{0, "geo: no recorded assumptions\n", leftOut("vet")}},
		{"doc pair", commandResult{1, "(no public declarations)\n", leftOut("doc")}},
		{"doc one", commandResult{1, "", leftOut("doc") + "oak doc: no public declaration named \"one\"\n"}},
		{"doc --package example.com/generic/pair", commandResult{1, "", "oak doc: " + commandTableGeneric}},
		{"doc pair.one", commandResult{1, "", "oak doc: " + commandTableGeneric}},
		{"list pair", commandResult{0, "example.com/generic/pair\n", ""}},
		{"list ./pair/...", commandResult{0, "example.com/generic/pair\n", ""}},
		{"list --json pair", commandResult{0, commandTableListed([3]string{"/pair", "/pair", ""}), ""}},
		{"mod why example.com/generic/pair", commandResult{0, "# example.com/generic\nexample.com/generic\nexample.com/generic/pair@u8\n", leftOut("mod why")}},
		{"build --emit-c -o <out>/pair.c ./pair", commandResult{1, "", commandTableGeneric}},
		{"build --emit-c -o <out>/pair.c ./pair/...", commandResult{1, "", commandTableGeneric}},
		{"run ./pair", commandResult{1, "", commandTableGeneric}},
	} {
		c.want.stdout, c.want.stderr = strings.ReplaceAll(c.want.stdout, "{m}", "generic"), strings.ReplaceAll(c.want.stderr, "{m}", "generic")
		if got := runCommandLine(t, c.line, "generic", module, out); got != c.want {
			t.Errorf("oak %s\n got: exit %d\n%s%s\nwant: exit %d\n%s%s", c.line,
				got.status, indentStream("out", got.stdout), indentStream("err", got.stderr),
				c.want.status, indentStream("out", c.want.stdout), indentStream("err", c.want.stderr))
		}
	}
	// The line names the directory as the command line would: from the
	// package's own directory it is the working directory, and from
	// outside the module it is the whole path.
	t.Chdir(filepath.Join(module, "pair"))
	if got := runCommandLine(t, "vet ./...", "generic", module, out); got != (commandResult{0, "", strings.Replace(leftOut("vet"), "(pair)", "(.)", 1)}) {
		t.Errorf("oak vet ./... in the generic package's directory: exit %d\n%s%s", got.status, indentStream("out", got.stdout), indentStream("err", got.stderr))
	}
	t.Chdir(out)
	if got := runCommandLine(t, "mod api "+module, "generic", module, out); got.status != 0 || got.stderr != strings.Replace(leftOut("mod api"), "(pair)", "(<mod>/pair)", 1) {
		t.Errorf("oak mod api of a module elsewhere: exit %d\n%s", got.status, indentStream("err", got.stderr))
	}
}
