package compiler

import (
	"errors"
	"os"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/regressions"
)

// A diagnostic about text the compiler generated stands at the declaration
// that asked for the text (docs/spec/15-diagnostics.md section 10). The
// kernel of a literals declaration is such text: a name it declares that
// the program declares too was reported at the program, which has no
// place, so OAK-M0304 named no file, line or column for it (found after
// the review, D93: 156 of 198 rows of that code in a table of generated
// names). It stands at the first literals declaration, which brings the
// kernel in, and a note says where the program declares the name.
func TestLiteralsKernelNameIsReportedAtItsDeclaration(t *testing.T) {
	for _, tc := range []struct {
		file, src, want string
	}{
		{"type.oak", "Words: literals = { \"alpha\", \"beta\" }\n\nLiteralsCarry: type = struct { n: u32 }\n\nmain: (): u32 = u32(0)\n",
			"error[OAK-M0304]: type.oak:1:1: the literals kernel declares LiteralsCarry, which the program already declares\n  = note: the program declares LiteralsCarry at type.oak:3:1"},
		{"binding.oak", "LiteralsCarry: u32 = 3\n\nWords: literals = { \"alpha\", \"beta\" }\n\nmain: (): u32 = u32(0)\n",
			"error[OAK-M0304]: binding.oak:3:1: the literals kernel declares LiteralsCarry, which the program already declares\n  = note: the program declares LiteralsCarry at binding.oak:1:1"},
		// Two declarations bring one kernel in: the first is its place.
		{"two.oak", "main: (): u32 = u32(0)\n\nFirst: literals = { \"alpha\", \"beta\" }\n\nSecond: literals = { \"gamma\", \"delta\" }\n\nLiteralsCarry: (n: u32): u32 = n\n",
			"error[OAK-M0304]: two.oak:3:1: the literals kernel declares LiteralsCarry, which the program already declares\n  = note: the program declares LiteralsCarry at two.oak:7:1"},
	} {
		_, err := New().WithFile(tc.file, tc.src).Check().Get()
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) || len(rejected.Diagnostics) != 1 {
			t.Fatalf("%s: want one diagnostic, got %v", tc.file, err)
		}
		d := rejected.Diagnostics[0]
		if d.Code != CodeLiteralsShape || !d.HasPosition() {
			t.Errorf("%s: %s with a place %v, want %s at a place", tc.file, d.Code, d.HasPosition(), CodeLiteralsShape)
		}
		if rendered := d.Rendered(modules.DemangleText); rendered != tc.want {
			t.Errorf("%s:\n%s\nwant:\n%s", tc.file, rendered, tc.want)
		}
	}
}

// corpusRefusalsWithoutAPlaceOrACode are the cases of the regression
// corpus whose refusal does not carry what every other refusal of the
// corpus carries, each with the reason. A case leaves the list when its
// diagnostic gains what it lacks: the test fails for a case listed here
// whose refusals are all in order.
var corpusRefusalsWithoutAPlaceOrACode = map[string]string{
	"post-review/d45-variant-label-does-not-name-a-private-sum":             "OAK-T0000, the checker's fallback: `cannot infer ADT type for variant` has no code of its own yet",
	"post-review/d60-store-through-a-view-in-an-arm-earlier-arms-cover":     "OAK-T0000, the checker's fallback: `cannot write through a read-only view` has no code of its own yet",
	"post-review/d95-type-argument-above-the-signed-range-at-a-signed-kind": "OAK-T0000, the checker's fallback: `invalid type annotation` has no code of its own yet, beside OAK-T1501 at the argument",
	"post-review/d95-type-argument-handed-on-past-its-kind":                 "OAK-T0000, the checker's fallback: `cannot instantiate … with these arguments` has no code of its own yet, beside OAK-T1501 at the argument",
	"type-system/f05-const-argument-of-sum-type":                            "OAK-T0000, the checker's fallback: `invalid type annotation` has no code of its own yet",
	"type-system/f05-generic-type-without-arguments":                        "OAK-T0000, the checker's fallback: `invalid type annotation` has no code of its own yet",
	"type-system/f05-type-argument-count":                                   "OAK-T0000, the checker's fallback: `invalid type annotation` has no code of its own yet",
}

// placedRefusal is how a command prints an error that names its place: the
// code, then the file, the line and the column.
var placedRefusal = regexp.MustCompile(`^error\[OAK-[A-Z][0-9]{4}\]: [^\n]*?[^:\n]:[0-9]+:[0-9]+: `)

// TestCorpusRefusalsNameAFileAPlaceAndACode holds every case of the
// regression corpus that the front end is to reject, compiled as `oak vet`
// reads it, to what a refusal owes its reader (docs/spec/15-diagnostics.md
// sections 2 and 10): each error names a file, a line and a column, and
// carries a code of its own, not the fallback of a family. The diagnostic
// corpus has held its own cases to a line and a column since the review
// (TestDiagnosticCorpusErrorsNameAPlace); nothing held the reproductions
// of the regression corpus, which are the programs people wrote.
//
// The tables of generated programs kept in the tree are not walked here.
// Eight of them were written out and given to `oak vet` one by one on the
// tree this test was written on: bodytemplates 1,404 programs, unitplaces
// 1,000, neverflow 598, pkgreach 220, indexreading 218, tryshapes 166,
// ruledout 100, indexedsums 99. Of the 3,805, 1,191 were refused with
// 2,551 errors, every one with a file, a line and a column, and 117 of
// them under OAK-T0000. At the rate of this test they would take most of
// a minute here, each through an adapter of its own.
func TestCorpusRefusalsNameAFileAPlaceAndACode(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	for name, reason := range corpusRefusalsWithoutAPlaceOrACode {
		if reason == "" {
			t.Errorf("%s is listed as an exception with no reason", name)
		}
	}
	refused, errorsSeen := 0, 0
	lacking := map[string][]string{}
	for _, c := range cases {
		if c.Frontend.Accept {
			continue
		}
		// A case is one file, given to the command by itself: the root
		// package of one file, as `oak vet <file>` loads it.
		source, err := os.ReadFile(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		_, err = New().WithFile(c.Path, string(source)).WithCodegenChecks().SemanticModel().Get()
		if err == nil {
			// TestCorpus holds the verdict; a case the front end accepts
			// here has no refusal to read.
			continue
		}
		refused++
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			lacking[c.Name] = append(lacking[c.Name], "refused with no diagnostic: "+err.Error())
			continue
		}
		for _, d := range rejected.Diagnostics {
			if d == nil || d.Severity != diagnostic.SeverityError {
				continue
			}
			errorsSeen++
			rendered := d.Rendered(modules.DemangleText)
			switch {
			case strings.HasSuffix(d.Code, "0000"):
				lacking[c.Name] = append(lacking[c.Name], "the fallback code of a family: "+rendered)
			case !d.HasPosition() || !placedRefusal.MatchString(rendered):
				lacking[c.Name] = append(lacking[c.Name], "no file, line and column: "+rendered)
			}
		}
	}
	if refused < 150 || errorsSeen < refused {
		t.Fatalf("%d cases of the corpus were refused with %d errors: the corpus was not read", refused, errorsSeen)
	}
	names := make([]string, 0, len(lacking))
	for name := range lacking {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		if corpusRefusalsWithoutAPlaceOrACode[name] == "" {
			t.Errorf("%s: %s", name, strings.Join(lacking[name], "\n\t"))
		}
	}
	for name := range corpusRefusalsWithoutAPlaceOrACode {
		if len(lacking[name]) == 0 {
			t.Errorf("%s is listed as an exception, and every error of its refusal names a file, a line, a column and a code of its own: take it off the list", name)
		}
	}
	t.Logf("%d cases refused with %d errors; %d cases are listed exceptions", refused, errorsSeen, len(corpusRefusalsWithoutAPlaceOrACode))
}
