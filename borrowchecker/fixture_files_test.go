package borrowchecker

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The fixture files under testdata are source files, so they hold what a
// file holds (docs/spec/83-modules.md section 2): a statement at the top
// level of one is a syntax error (OAK-P1007), because a build would check
// it and leave it out of the program. Both files held such statements, an
// assignment, a block and a loop, which no borrow check of a compiled
// program could have reached; each now stands in a function.
//
// No test reads the expectations these files state: the harness that did
// is retired (testdata/legacy/README.md), and the cases wait to be ported.
// This keeps them files until then.
func TestFixtureFilesHoldNoTopLevelStatement(t *testing.T) {
	for _, name := range []string{"borrow_negative.oak", "borrow_positive.oak"} {
		t.Run(name, func(t *testing.T) {
			text, err := os.ReadFile(filepath.Join("testdata", name))
			if err != nil {
				t.Fatal(err)
			}
			p := parser.New(scanner.New(string(text)))
			program := p.ParseProgram()
			if errs := p.Errors(); len(errs) != 0 {
				t.Fatalf("the file does not parse: %v", errs)
			}
			p.RejectTopLevelStatements(program)
			for _, d := range p.Diagnostics() {
				t.Errorf("%s", d.PlainText())
			}
		})
	}
}
