package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// These tests hold the command to stated counts on a fixture. None of them
// reads the counts of the repository: the command is a count and not a rule,
// and a theorem added to the tree must not fail a test.

// fixture is a small tree with one of everything the command counts, and
// beside each a text that only looks like it. A test writes it to a
// directory of its own: as files of the repository its Lean and its Oak
// would be counted with the tree's.
var fixture = map[string]string{
	// Seven theorems, among lines that only look like one: in comments, in
	// strings and in a macro's quotation, and words that begin like one.
	"spec/lean/Oak/Basic.lean": `/-
  A block comment.
  theorem in_a_comment : True := trivial
  /- A nested one: lemma in_a_nested_comment : True := trivial -/
  theorem after_the_nested_comment : True := trivial
-/
import Oak.Prelude

namespace Oak

-- theorem in_a_line_comment : True := trivial

/-- A doc comment whose second line starts with the word:
theorem in_a_doc_comment : True := trivial -/
theorem plain : 1 = 1 := rfl

def message : String := "
theorem in_a_string : True := trivial
"

def quoted : String := "say \"theorem\" once"

@[simp] theorem with_an_attribute (n : Nat) : n + 0 = n := by
  simp

@[simp]
private theorem under_an_attribute : True := trivial

protected lemma a_lemma : True := trivial

  theorem indented : True := trivial

mutual
  theorem even_one : True := trivial
  theorem odd_one : True := trivial
end

macro "trivial_theorem" n:ident : command => ` + "`" + `(
theorem $n : True := trivial
)

def theoremCount : Nat :=
  theorems.length

#print axioms plain

end Oak
`,
	// Generated: a decoder batch, and a fixture file with no final newline.
	"spec/lean/Oak/ArmDecoderPartition/Batch000.lean": `import Oak.ArmDecoder
theorem batch000_0 : decode 0x00000000 = none := by decide
theorem batch000_1 : decode 0x00000001 = none := by decide
`,
	"spec/lean/NativeBitwiseImageFixtures.lean": `theorem image_fixture : check image = true := by decide`,
	// Extracted from Oak source: definitions only.
	"spec/lean/Oak/Stdlib/BitsExtracted.lean": `namespace Oak.Stdlib
def popcount (x : UInt8) : Nat := x.toNat
end Oak.Stdlib
`,
	// A build directory is not part of the tree.
	"spec/lean/.lake/packages/std/Std.lean": "theorem vendored : True := trivial\n",
	// Lean outside spec/lean.
	"experiments/poc/proof/Sound.lean": `theorem sound : True := trivial
lemma helper : True := trivial
`,
	"docs/proofs/Note.lean": "def note : Nat := 0\n",

	// Three theorems, and five places where the word is something else.
	"spec/oak/laws.oak": `// A comment that looks like a theorem:
// in_a_comment: theorem (x: u8) { x == x }
/* and a block comment:
   in_a_block_comment: theorem (x: u8) { x == x } */
import(std)

add_commutes: theorem (x: u8, y: u8) { x + y == y + x }
wraps: theorem (x: u8) = x + u8(255) == x - u8(1)

split_over_lines:
    theorem (x: u8) { x == x }

note: string = "in_a_string: theorem (x: u8) { x == \"x\" }"

// The word is contextual: a function of that name, and a call of it.
theorem: (x: u8): u8 = x
uses: (x: u8): u8 = theorem(x)
`,
	"stdlib/bits.oak":        "popcount: (x: u8): u8 = x\n",
	"prove/solver/laws.oak":  "sound: theorem (x: u8) { x == x }\n",
	"examples/laws/main.oak": "one: theorem (x: u8) { x == x }\ntwo: theorem (x: u8) { x == x }\n",

	// Two jobs. The comments name tools that no job runs.
	".github/workflows/ci.yml": `name: CI

on:
  push:
    branches: [specification]

# Nothing here runs Apalache, Sail or lake.
jobs:
  # The tests model-check generated modules when a jar is present.
  test:
    runs-on: ubuntu-latest
    strategy:
      matrix:
        shard: [a, b, c]
    steps:
      - uses: actions/checkout@v4
      - name: Install the checker
        run: curl -fsSL -o /tmp/tla2tools.jar https://example.invalid/tla2tools.jar
      - name: Run tests
        run: go test ./...

  # Stateright and Sail are named above a job that runs neither.
  tables:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - name: Compare the generated tables
        run: |
          # lean --version
          git diff --exit-code -- spec/lean/Oak/Tables.lean
          go test ./codegen/lean -skip 'Lean$'
`,
	// Five jobs.
	".github/workflows/formal.yml": `name: Formal

on: [pull_request]

jobs:
  proofs:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - name: Build the proofs
        working-directory: spec/lean
        run: lake build Oak

  export:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - run: opam install --yes sail
      - run: sh spec/sail/setup.sh && lake build

  models:
    name: Sync models (TLC and Apalache)
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - run: sh spec/tla/sync/check.sh

  remap:
    runs-on: ubuntu-latest
    defaults:
      run:
        working-directory: spec/stateright
    steps:
      - run: cargo test --locked

  gate:
    needs: [proofs, models]
    runs-on: ubuntu-latest
    steps:
      - run: echo done
`,
	// Not a workflow.
	".github/dependabot.yml": "version: 2\n",

	"spec/tla/sync/Mutex.tla": `---- MODULE Mutex ----
VARIABLE owner
Init == owner = 0
====
`,
	"lib/net/formal/Dispatch.tla": "---- MODULE Dispatch ----\n====\n",
	"spec/sail/prelude.sail":      "default Order dec\n$include <prelude.sail>\nval main : unit -> unit\n",

	"asm/verify.go":          "package asm\n\nfunc step() {}\n",
	"asm/rules.go":           "package asm\n\nvar rules = 9\n\nfunc rule() {}\n",
	"asm/encode.go":          "package asm\n",
	"asm/verify_test.go":     "package asm\n\nfunc TestStep() {}\n",
	"asm/selfhost/native.go": "package selfhost\n",
	"compiler/verify.go":     "package compiler\n",
}

// fixtureCounts is what the command must report for the fixture.
const fixtureCounts = `{
  "lean": {
    "spec/lean": {
      "files": 4,
      "lines": 54,
      "theorems": 10
    },
    "generated": {
      "files": 2,
      "lines": 4,
      "theorems": 3
    },
    "hand_written": {
      "files": 2,
      "lines": 50,
      "theorems": 7
    },
    "extracted": {
      "files": 1,
      "lines": 3,
      "theorems": 0
    },
    "elsewhere": {
      "files": 2,
      "lines": 3,
      "theorems": 2
    },
    "elsewhere_by_directory": {
      "docs/proofs": {
        "files": 1,
        "lines": 1,
        "theorems": 0
      },
      "experiments/poc": {
        "files": 1,
        "lines": 2,
        "theorems": 2
      }
    }
  },
  "oak": {
    "spec/oak": {
      "files": 1,
      "theorems": 3
    },
    "stdlib": {
      "files": 0,
      "theorems": 0
    },
    "prove": {
      "files": 1,
      "theorems": 1
    },
    "elsewhere": {
      "files": 1,
      "theorems": 2
    }
  },
  "workflows": {
    "files": 2,
    "jobs": 7,
    "model_checkers": {
      "jobs": 3,
      "workflows": 2
    },
    "by_tool": {
      "Apalache": {
        "jobs": 1,
        "workflows": 1
      },
      "Lean": {
        "jobs": 2,
        "workflows": 1
      },
      "Sail": {
        "jobs": 1,
        "workflows": 1
      },
      "Stateright": {
        "jobs": 1,
        "workflows": 1
      },
      "TLC": {
        "jobs": 2,
        "workflows": 2
      }
    },
    "jobs_with_a_checker": [
      {
        "workflow": "ci.yml",
        "job": "test",
        "tools": [
          "TLC"
        ]
      },
      {
        "workflow": "formal.yml",
        "job": "export",
        "tools": [
          "Sail",
          "Lean"
        ]
      },
      {
        "workflow": "formal.yml",
        "job": "models",
        "tools": [
          "TLC",
          "Apalache"
        ]
      },
      {
        "workflow": "formal.yml",
        "job": "proofs",
        "tools": [
          "Lean"
        ]
      },
      {
        "workflow": "formal.yml",
        "job": "remap",
        "tools": [
          "Stateright"
        ]
      }
    ]
  },
  "tla": {
    "spec/tla": {
      "files": 1,
      "lines": 4
    },
    "elsewhere": {
      "files": 1,
      "lines": 2
    }
  },
  "sail": {
    "files": 1,
    "lines": 3
  },
  "instruction_semantics": {
    "asm/verify.go": {
      "files": 1,
      "lines": 3
    },
    "beside": {
      "files": 1,
      "lines": 5
    },
    "asm": {
      "files": 3,
      "lines": 9
    }
  }
}
`

// fixtureRow is the fixture's row of the record, without its date and its
// commit.
const fixtureRow = "4 | 54 | 10 | 7 | 2 | 2 | 3 | 0 | 1 | 2 | 3 | 1 | 2 | 1 | 4 | 1 | 3 | 3 | 5 | 3 |"

// tree writes files, keyed by slash-separated path, under a new directory.
func tree(t *testing.T, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	for name, text := range files {
		target := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(target, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

// output runs the command and returns what it printed.
func output(t *testing.T, args ...string) string {
	t.Helper()
	var out bytes.Buffer
	if err := run(args, &out); err != nil {
		t.Fatalf("retirement %s: %v", strings.Join(args, " "), err)
	}
	return out.String()
}

func TestFixtureCounts(t *testing.T) {
	root := tree(t, fixture)
	if got := output(t, "--dir", root, "--json"); got != fixtureCounts {
		t.Errorf("counts of the fixture:\n%s\nwant:\n%s", got, fixtureCounts)
	}
	if got, want := output(t, "--dir", root, "--row"), "| - | - | "+fixtureRow+"\n"; got != want {
		t.Errorf("row of the fixture:\n%swant:\n%s", got, want)
	}
	table := output(t, "--dir", root)
	for _, want := range []string{
		"  all                                                   4         54         10\n",
		"  experiments/poc                                       1          2          2\n",
		"  one of those three: a model checker                   3          2\n",
		"    formal.yml: export (Sail, Lean)\n",
		"  the files named beside it                             1          5\n",
	} {
		if !strings.Contains(table, want) {
			t.Errorf("the table lacks %q:\n%s", want, table)
		}
	}
}

func TestLeanTheorems(t *testing.T) {
	for _, c := range []struct {
		name, src string
		want      int
	}{
		{"theorem and lemma", "theorem a : True := trivial\nlemma b : True := trivial\n", 2},
		{"other declarations", "def a := 1\nabbrev b := a\nexample : True := trivial\naxiom c : True\n", 0},
		{"a longer word", "theorems : Nat\ntheorem_count : Nat\n", 0},
		{"a primed name", "theorem a' : True := trivial\n", 1},
		{"indented", "namespace N\n  theorem a : True := trivial\nend N\n", 1},
		{"attribute on the line", "@[simp, grind =] theorem a : True := trivial\n", 1},
		{"attribute on the line before", "@[simp]\n  @[grind]\ntheorem a : True := trivial\n", 1},
		{"modifiers", "private theorem a : True := trivial\nprotected noncomputable theorem b : True := trivial\n", 2},
		{"line comment", "-- theorem a : True := trivial\n", 0},
		{"block comment", "/- text\ntheorem a : True := trivial\n-/\ntheorem b : True := trivial\n", 1},
		{"nested comment", "/- /- -/\ntheorem a : True := trivial\n-/\n", 0},
		{"doc comment", "/-- about b:\ntheorem a : True := trivial -/\ntheorem b : True := trivial\n", 1},
		{"string over lines", "def s := \"\ntheorem a : True := trivial\n\"\ntheorem b : True := trivial\n", 1},
		{"escaped quote", "def s := \"\\\"\ntheorem a : True := trivial\n\"\n", 0},
		{"comment mark in a string", "def s := \"--\"\ntheorem a : True := trivial\n", 1},
		{"inside a bracket", "def t := [\ntheorem a : True := trivial\n]\ntheorem b : True := trivial\n", 1},
		{"inside a quotation", "macro \"m\" : command => `(\ntheorem a : True := trivial\n)\ntheorem b : True := trivial\n", 1},
		{"after a balanced declaration", "def t := (1 +\n  2)\ntheorem a : True := trivial\n", 1},
		{"after a command", "variable (n : Nat)\n#print axioms foo\nopen Nat in\ntheorem a : True := trivial\n", 1},
		{"with termination", "theorem a : True := by\n  trivial\ntermination_by x\ntheorem b : True := trivial\n", 2},
		{"no final newline", "theorem a : True := trivial", 1},
	} {
		if got := leanTheorems([]byte(c.src)); got != c.want {
			t.Errorf("%s: %d theorems, want %d in:\n%s", c.name, got, c.want, c.src)
		}
	}
}

func TestOakTheorems(t *testing.T) {
	for _, c := range []struct {
		name, src string
		want      int
	}{
		{"block and expression bodies", "a: theorem (x: u8) { x == x }\nb: theorem (x: u8) = x == x\n", 2},
		{"no space", "a:theorem(x: u8) { x == x }\n", 1},
		{"over lines", "a\n  :\n  theorem\n  (x: u8) { x == x }\n", 1},
		{"a comment between", "a: /* why */ theorem // here\n (x: u8) { x == x }\n", 1},
		{"line comment", "// a: theorem (x: u8) { x == x }\n", 0},
		{"block comment", "/* a: theorem (x: u8) { x == x }\n*/ b: theorem (x: u8) { x == x }\n", 1},
		{"string", "s: string = \"a: theorem (x: u8) \\\" { x == x }\"\n", 0},
		{"a function of that name", "theorem: (x: u8): u8 = x\n", 0},
		{"a call", "y: u8 = theorem(x)\n", 0},
		{"a type of that name", "x: theorem = 1\n", 0},
		{"a longer word", "a: theorems (x: u8) { x == x }\n", 0},
		{"a theorem of that name", "theorem: theorem (x: u8) { x == x }\n", 1},
		{"no name", ": theorem (x: u8) { x == x }\n", 0},
		{"a number for a name", "1: theorem (x: u8) { x == x }\n", 0},
		{"unterminated comment", "/* a: theorem (x: u8) { x == x }\n", 0},
	} {
		if got := oakTheorems([]byte(c.src)); got != c.want {
			t.Errorf("%s: %d theorems, want %d in:\n%s", c.name, got, c.want, c.src)
		}
	}
}

func TestWorkflowTools(t *testing.T) {
	job := func(steps string) string {
		return "jobs:\n  one:\n    runs-on: ubuntu-latest\n    steps:\n" + steps
	}
	for _, c := range []struct {
		name, workflow string
		want           string
	}{
		{"the jar", job("      - run: java -cp /tmp/tla2tools.jar tlc2.TLC Spec\n"), "TLC"},
		{"the jar in a variable", job("      - env:\n          OAK_TLA2TOOLS_JAR: ${{ runner.temp }}/t.jar\n"), "TLC"},
		{"the name of a step", job("      - name: Check the models with TLC\n        run: sh check.sh\n"), "TLC"},
		{"Apalache", job("      - run: apalache-mc check Spec.tla\n"), "Apalache"},
		{"Stateright", job("      - run: cargo test\n        working-directory: spec/stateright\n"), "Stateright"},
		{"Sail", job("      - run: opam install libsail\n"), "Sail"},
		{"lake", job("      - run: cd spec/lean && lake build\n"), "Lean"},
		{"lean", job("      - run: |\n          lean --version\n"), "Lean"},
		{"the name of a step with Lean", job("      - name: Recheck the certificates with Lean\n        run: sh check.sh\n"), "Lean"},
		{"Lean in brackets", job("      - name: Check the proofs (Lean)\n        run: sh check.sh\n"), "Lean"},
		{"lake in quotes", job("      - run: \"lake build\"\n"), "Lean"},
		{"a toolchain download", job("      - run: curl -L https://github.com/leanprover/elan/releases/download/v4/elan.tar.gz\n"), "Lean"},
		{"a Lean file is not Lean", job("      - run: git diff --exit-code -- spec/lean/Oak/Tables.lean\n"), ""},
		{"a package is not Lean", job("      - run: go test ./codegen/lean -run 'TestLeanExtract'\n"), ""},
		{"a cache key is not Lean", job("      - run: echo ${{ hashFiles('spec/lean/lake-manifest.json') }}\n"), ""},
		{"a variable is not Lean", job("      - env:\n          LEAN_NUM_THREADS: '2'\n          OAK_REQUIRE_WASM_LEAN: '1'\n"), ""},
		{"a pattern of test names is not Lean", job("      - run: go test ./compiler -skip '^TestWasm(Module|Typing)Lean$'\n"), ""},
		{"a comment", job("      # TLC, Apalache, Stateright, Sail and lake\n      - run: go test ./...\n"), ""},
		{"before the jobs", "env:\n  TOOL: tla2tools.jar\n" + job("      - run: go test ./...\n"), ""},
		{"after the jobs", job("      - run: go test ./...\n") + "defaults:\n  run:\n    shell: lake\n", ""},
	} {
		got := newCounts()
		got.addWorkflow("w.yml", []byte(c.workflow))
		var tools string
		if len(got.Workflows.Checked) > 0 {
			tools = strings.Join(got.Workflows.Checked[0].Tools, ",")
		}
		if got.Workflows.Jobs != 1 || tools != c.want {
			t.Errorf("%s: %d jobs with %q, want one with %q in:\n%s", c.name, got.Workflows.Jobs, tools, c.want, c.workflow)
		}
	}
}

// gitIn runs git in a fixture repository, for a commit of the given date.
// Neither it nor the command under test sees the configuration of the
// machine, or a repository that the environment names.
func gitIn(t *testing.T, dir, date string, args ...string) {
	t.Helper()
	for _, variable := range os.Environ() {
		if name, _, _ := strings.Cut(variable, "="); strings.HasPrefix(name, "GIT_") {
			t.Setenv(name, "") // restores it after the test
			os.Unsetenv(name)
		}
	}
	for name, value := range map[string]string{
		"GIT_CONFIG_GLOBAL": os.DevNull, "GIT_CONFIG_SYSTEM": os.DevNull,
		"GIT_AUTHOR_NAME": "Fixture", "GIT_AUTHOR_EMAIL": "fixture@example.invalid", "GIT_AUTHOR_DATE": date,
		"GIT_COMMITTER_NAME": "Fixture", "GIT_COMMITTER_EMAIL": "fixture@example.invalid", "GIT_COMMITTER_DATE": date,
	} {
		t.Setenv(name, value)
	}
	cmd := exec.Command("git", args...)
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("git %s: %v\n%s", strings.Join(args, " "), err, out)
	}
}

// TestCommit counts the fixture as a commit: the counts are the directory's,
// with the commit and its date, and a file that is not committed is not
// counted. A second commit that adds a theorem changes the counts and fails
// nothing.
func TestCommit(t *testing.T) {
	files := map[string]string{}
	for name, text := range fixture {
		if !strings.Contains(name, "/.lake/") {
			files[name] = text
		}
	}
	root := tree(t, files)
	gitIn(t, root, "2026-12-01T12:34:56+01:00", "init", "--quiet")
	gitIn(t, root, "2026-12-01T12:34:56+01:00", "add", "--all")
	gitIn(t, root, "2026-12-01T12:34:56+01:00", "commit", "--quiet", "--message", "fixture")
	t.Chdir(root)

	var got counts
	if err := json.Unmarshal([]byte(output(t, "--json")), &got); err != nil {
		t.Fatal(err)
	}
	if len(got.Commit) != 40 || got.Date != "2026-12-01T11:34:56Z" {
		t.Errorf("commit %q of %q, want 40 digits and the date in UTC", got.Commit, got.Date)
	}
	first := got.Commit
	got.Commit, got.Date = "", ""
	if plain, err := json.MarshalIndent(got, "", "  "); err != nil || string(plain)+"\n" != fixtureCounts {
		t.Errorf("counts of the commit (%v):\n%s\nwant those of the directory:\n%s", err, plain, fixtureCounts)
	}
	row := "| 2026-12-01 11:34 | `" + first[:10] + "` | " + fixtureRow + "\n"
	if got := output(t, "--row"); got != row {
		t.Errorf("row of the commit:\n%swant:\n%s", got, row)
	}

	more := map[string]string{
		"spec/lean/Oak/More.lean": "theorem more : True := trivial\ntheorem again : True := trivial\n",
		"asm/verify.go":           fixture["asm/verify.go"] + "\nfunc stepFloat() {}\n",
	}
	for name, text := range more {
		if err := os.WriteFile(filepath.Join(root, filepath.FromSlash(name)), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if got := output(t, "--row"); got != row {
		t.Errorf("a change that is not committed was counted:\n%swant:\n%s", got, row)
	}
	gitIn(t, root, "2026-12-02T00:00:00Z", "add", "--all")
	gitIn(t, root, "2026-12-02T00:00:00Z", "commit", "--quiet", "--message", "more")

	want := "Retirement counts from `" + first[:10] + "` to `"
	const rows = "` (`go run ./tools/retirement --diff`):\n" + `
| Count | Before | After | Change |
| --- | ---: | ---: | ---: |
| Lean files under ` + "`spec/lean`" + ` | 4 | 5 | +1 |
| Lean lines under ` + "`spec/lean`" + ` | 54 | 56 | +2 |
| Lean theorems under ` + "`spec/lean`" + ` | 10 | 12 | +2 |
| Lean theorems under ` + "`spec/lean`" + ` that are hand-written | 7 | 9 | +2 |
| Lines of ` + "`asm/verify.go`" + ` | 3 | 5 | +2 |

The other 15 counts did not change.
`
	if got := output(t, "--diff", first); !strings.HasPrefix(got, want) || !strings.HasSuffix(got, rows) {
		t.Errorf("difference between the commits:\n%s\nwant:\n%s…%s", got, want, rows)
	}
	if got := output(t, "--diff", "HEAD"); !strings.HasSuffix(got, "\n\nNone of the 20 counts changed.\n") {
		t.Errorf("difference between a commit and itself:\n%s", got)
	}
	if got := output(t, "--rev", first, "--diff", "HEAD"); !strings.Contains(got, "| 12 | 10 | -2 |") {
		t.Errorf("difference from the later commit to the earlier:\n%s", got)
	}
}

func TestModes(t *testing.T) {
	for _, args := range [][]string{
		{"--json", "--row"},
		{"--diff", "HEAD", "--json"},
		{"--diff", "HEAD", "--dir", "."},
		{"--rev", "--help"},
		{"--rev", ""},
		{"HEAD"},
	} {
		if err := run(args, &bytes.Buffer{}); err == nil {
			t.Errorf("retirement %s: no error", strings.Join(args, " "))
		}
	}
}

func TestGroup(t *testing.T) {
	for n, want := range map[int]string{0: "0", 999: "999", 1000: "1,000", 17030: "17,030", 284652: "284,652", 1234567: "1,234,567"} {
		if got := group(n); got != want {
			t.Errorf("group(%d) = %q, want %q", n, got, want)
		}
	}
	if got := change(17030, 17644) + " " + change(5, 3) + " " + change(1000, 1000); got != "+614 -2 +0" {
		t.Errorf("changes %q", got)
	}
}

// TestRecord holds the record to the form the command prints: its heading is
// the command's, and each row has a cell for each column. It reads no count.
func TestRecord(t *testing.T) {
	record := filepath.Join("..", "..", "docs", "notes", "retirement-counts.md")
	data, err := os.ReadFile(record)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(string(data), "\n")
	at := -1
	for i, line := range lines {
		if line == recordHeader() {
			at = i
		}
	}
	if at < 0 {
		t.Fatalf("%s has no table with the heading that --row fills:\n%s", record, recordHeader())
	}
	cells := strings.Count(recordHeader(), "|")
	rows := 0
	for _, line := range lines[at+2:] {
		if !strings.HasPrefix(line, "|") {
			break
		}
		rows++
		if got := strings.Count(line, "|"); got != cells {
			t.Errorf("%s: a row has %d cells, the heading %d:\n%s", record, got-1, cells-1, line)
		}
	}
	if rows == 0 {
		t.Errorf("%s: the table has no row", record)
	}
}
