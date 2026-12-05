package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// A value parameter's argument is the number the program wrote, held to
// the parameter's kind wherever it is given (docs/spec/20-types.md section
// 11.0). The corpus holds each case of it to `oak vet`, the build and
// `oak prove` at its defaults (regressions/cases/post-review/d95-*.oak).
// This holds both deciders to the same headers: found after the review,
// `oak prove` decided that a parameter written 18446744073709551615 is -1
// for a program no build through C made, and refused a `u64` parameter
// the top of its kind.

var (
	valueArgumentFrontend = regexp.MustCompile(`(?m)^// frontend: (accept|reject)(?: (OAK-[A-Z][0-9]+))?$`)
	valueArgumentTheorem  = regexp.MustCompile(`(?m)^// prove: (\S+) (\S+)$`)
)

func TestValueArgumentCasesOnBothProvers(t *testing.T) {
	cases, err := filepath.Glob(filepath.Join("regressions", "cases", "post-review", "d95-*.oak"))
	if err != nil {
		t.Fatal(err)
	}
	if len(cases) < 13 {
		t.Fatalf("%d cases of D95 in the corpus: some were lost", len(cases))
	}
	accepted, refused := 0, 0
	for _, path := range cases {
		source, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		frontend := valueArgumentFrontend.FindStringSubmatch(string(source))
		if frontend == nil {
			t.Fatalf("%s: no frontend line", path)
		}
		theorems := valueArgumentTheorem.FindAllStringSubmatch(string(source), -1)
		if !strings.Contains(string(source), ": theorem ") {
			// Nothing for a decider to say.
			continue
		}
		for _, solver := range []string{"go", "oak"} {
			t.Run(strings.TrimSuffix(filepath.Base(path), ".oak")+"/--solver "+solver, func(t *testing.T) {
				_, out := oak(t, "prove", "--solver", solver, "--timeout", "2m", path)
				if frontend[1] == "reject" {
					// The checker refuses the program for every command,
					// and no theorem of it is decided.
					if !strings.Contains(out, frontend[2]) {
						t.Errorf("want %s in\n%s", frontend[2], out)
					}
					if settled := regexp.MustCompile(`(?m)^(decided|proved|refuted)\s`).FindString(out); settled != "" {
						t.Errorf("a theorem of a refused program is %s\n%s", strings.TrimSpace(settled), out)
					}
					return
				}
				for _, theorem := range theorems {
					row := regexp.MustCompile(`(?m)^(decided|proved|refuted|open)\s+` + regexp.QuoteMeta(theorem[2]) + `:`).FindStringSubmatch(out)
					if row == nil {
						t.Errorf("no row for %s in\n%s", theorem[2], out)
						continue
					}
					stated := false
					for _, status := range strings.Split(theorem[1], "|") {
						stated = stated || status == row[1]
					}
					if !stated {
						t.Errorf("%s is %s, want %s\n%s", theorem[2], row[1], theorem[1], out)
					}
				}
			})
		}
		if frontend[1] == "reject" {
			refused++
		} else {
			accepted++
		}
	}
	if accepted < 7 || refused < 3 {
		t.Errorf("%d accepted and %d refused cases state a theorem: want the four families at the top of u64, the pairs and the control, and the three refusals that a decider settled", accepted, refused)
	}
}
