package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/instanceorder"
)

// Both provers decide a theorem about an instance of a generic type under
// every order of the declarations that make it, as `oak vet` accepts the
// program and a build gives its value under each
// (docs/spec/83-modules.md section 2; the table is
// internal/instanceorder). The interpreter reads a program's declarations
// in the order they stand in, so an order is a lane of its own for the
// provers: every row is put to `oak prove` at its defaults and to
// `oak prove --solver go`. A row that is a package of two files is
// `oak prove` of a directory.
//
// A row marked with a defect's label is one whose theorem the provers
// leave open for another reason than its order: it may be open, or
// decided once that defect is closed, and is never refuted.
func TestBothProversDecideAnInstanceInEveryOrderOfItsDeclarations(t *testing.T) {
	dir := t.TempDir()
	decided, open := 0, 0
	for _, row := range instanceorder.Rows() {
		target := filepath.Join(dir, row.Name)
		if err := os.MkdirAll(target, 0o755); err != nil {
			t.Fatal(err)
		}
		for name, text := range row.Files {
			if err := os.WriteFile(filepath.Join(target, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		if _, one := row.Files["main.oak"]; one {
			target = filepath.Join(target, "main.oak")
		}
		for _, mode := range [][]string{nil, {"--solver", "go"}} {
			_, text := oak(t, append(append([]string{"prove"}, mode...), target)...)
			verdict := ""
			for _, line := range strings.Split(text, "\n") {
				if fields := strings.Fields(line); len(fields) >= 2 && fields[1] == "kept:" {
					verdict = fields[0]
				}
			}
			switch {
			case verdict == "decided" || verdict == "proved":
				decided++
			case row.Open != "" && verdict == "open":
				open++
			default:
				t.Errorf("%s, oak prove %s: kept is %q, and it is decided in the order %s of the same program\n%s",
					row.Name, strings.Join(mode, " "), verdict, row.Canonical, strings.TrimSpace(text))
			}
		}
	}
	t.Logf("%d verdicts decided, %d left open for another defect", decided, open)
}
