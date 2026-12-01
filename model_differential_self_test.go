package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// TestOakShellAgreesWithTheInterpreterOnModelBodies runs the shell written
// in Oak over the model differential's bodies, as asm's
// TestModelDifferentialDump writes them (OAK_MODEL_DIFF_DUMP=<dir>; skipped
// when unset). The shell parses, types and lowers each body itself
// (prove/solver/tree.oak, syntax.oak, lower.oak), so it meets none of the
// fixes made to the Go model; the bodies that caught the model's classes
// (a conditional typed by its context, a saturating or trapping call's
// type, a literal-only float intrinsic) caught the shell's too, until
// #1257 and #1262 (which also widens a float intrinsic's f32 argument
// beside an f64, read as its zero-extended pattern). Each row is a theorem
// named by what it must be (k<body>_<row>_t true, _f its false twin, _trap
// a row where the interpreter traps): a true row refuted, or a false or a
// trapping row decided, fails the test. An open row is counted by reason;
// the shell may decline as often as it likes. OAK_MODEL_DIFF_DEFAULT=1 runs
// the default mode too, whose Oak lowering is the same and whose rows the
// Go ladder cross-checks.
func TestOakShellAgreesWithTheInterpreterOnModelBodies(t *testing.T) {
	dir := os.Getenv("OAK_MODEL_DIFF_DUMP")
	if dir == "" {
		t.Skip("OAK_MODEL_DIFF_DUMP is not set")
	}
	files, err := filepath.Glob(filepath.Join(dir, "*.oak"))
	if err != nil || len(files) == 0 {
		t.Fatalf("no law files under %s (run asm's TestModelDifferentialDump with OAK_MODEL_DIFF_DUMP first)", dir)
	}
	sort.Strings(files)
	modes := [][]string{{"--solver", "self", "--cross", "none"}}
	if os.Getenv("OAK_MODEL_DIFF_DEFAULT") != "" {
		modes = append(modes, nil)
	}
	row := regexp.MustCompile(`^(decided|refuted|open)\s+(k(\d+)_\d+_(t|f|trap)): (.*)$`)
	reason := regexp.MustCompile(`\(reason \d+\)`)
	type tally struct{ decided, refuted, open int }
	for _, mode := range modes {
		counts := map[string]*tally{"t": {}, "f": {}, "trap": {}}
		opens := map[string]int{}
		var wrong []string
		for _, file := range files {
			source, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
			if !row.MatchString(strings.SplitN(text, "\n", 2)[0]) && strings.Contains(text, "outside the Oak parser's subset") {
				opens["the whole file "+reason.FindString(text)]++
				continue
			}
			// A file the front end rejects prints no rows, and its rows
			// are not counted: that is a dump the test does not run, not
			// rows the shell declined.
			found := 0
			for _, line := range strings.Split(text, "\n") {
				m := row.FindStringSubmatch(line)
				if m == nil {
					continue
				}
				found++
				status, body, kind, detail := m[1], m[3], m[4], m[5]
				c := counts[kind]
				switch status {
				case "decided":
					c.decided++
				case "refuted":
					c.refuted++
				default:
					c.open++
					why := reason.FindString(detail)
					if why == "" {
						why = regexp.MustCompile(`[0-9]+`).ReplaceAllString(detail, "N")
						if len(why) > 90 {
							why = why[:90]
						}
					}
					opens[why]++
				}
				if (kind == "t" && status == "refuted") || (kind != "t" && status == "decided") {
					wrong = append(wrong, fmt.Sprintf("%s\n    %s\n    %s", filepath.Base(file), mdBodyOf(string(source), "body"+body), line))
				}
			}
			if found == 0 {
				head := text
				if len(head) > 600 {
					head = head[:600]
				}
				t.Errorf("%v: %s: no rows:\n%s", mode, filepath.Base(file), head)
			}
		}
		t.Logf("%v: true rows %d decided, %d open, %d refuted; false twins %d refuted, %d open, %d decided; trap rows %d refuted, %d open, %d decided",
			mode, counts["t"].decided, counts["t"].open, counts["t"].refuted, counts["f"].refuted, counts["f"].open, counts["f"].decided, counts["trap"].refuted, counts["trap"].open, counts["trap"].decided)
		var whys []string
		for why := range opens {
			whys = append(whys, why)
		}
		sort.Slice(whys, func(i, j int) bool { return opens[whys[i]] > opens[whys[j]] })
		for i, why := range whys {
			if i == 25 {
				break
			}
			t.Logf("  open %7d  %s", opens[why], why)
		}
		for i, w := range wrong {
			if i == 60 {
				t.Errorf("%v: and %d more", mode, len(wrong)-60)
				break
			}
			t.Errorf("%v: settled against the interpreter: %s", mode, w)
		}
	}
}

// mdBodyOf is the declaration of the named function in a dumped file: its
// line, or its block through the closing brace.
func mdBodyOf(source, name string) string {
	lines := strings.Split(source, "\n")
	for i, line := range lines {
		if !strings.HasPrefix(line, name+": (") {
			continue
		}
		if !strings.HasSuffix(line, "{") {
			return line
		}
		out := []string{line}
		for _, next := range lines[i+1:] {
			out = append(out, next)
			if next == "}" {
				break
			}
		}
		return strings.Join(out, "\n    ")
	}
	return name + ": (not found)"
}
