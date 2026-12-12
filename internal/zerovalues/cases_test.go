package zerovalues_test

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/scanner"
)

var (
	caseFrontend = regexp.MustCompile(`(?m)^// frontend: (.*)$`)
	caseTheorem  = regexp.MustCompile(`(?m)^// prove: (\S+) (\S+)$`)
)

// The cases of the corpus that hold this table's findings
// (regressions/cases/post-review/d99-*.oak, and d113-*.oak for the type
// of a sealed import) are run on the commands by the corpus, which builds
// each of them. This holds them in process, where a change to the
// interpreter is tried first: `oak vet` says of each what its header
// says, `main()` gives the header's exit status in the interpreter where
// the program is one a compiled lane takes, and the Go ladder says of
// each theorem what the header states. The test reads the cases from the
// tree.
func TestTheCorpusCasesAreHeldInProcess(t *testing.T) {
	var cases []string
	for _, of := range []struct {
		label string
		least int
	}{{"d99", 11}, {"d113", 1}} {
		found, err := filepath.Glob(filepath.Join("..", "..", "regressions", "cases", "post-review", of.label+"-*.oak"))
		if err != nil {
			t.Fatal(err)
		}
		if len(found) < of.least {
			t.Fatalf("%d cases of %s in the corpus: some were lost", len(found), strings.ToUpper(of.label))
		}
		cases = append(cases, found...)
	}
	theorems := 0
	for _, path := range cases {
		source, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		name := strings.TrimSuffix(filepath.Base(path), ".oak")
		frontend := caseFrontend.FindStringSubmatch(string(source))
		if frontend == nil {
			t.Errorf("%s: no frontend line", name)
			continue
		}
		vet := "accept"
		if _, err := compiler.New().WithFile(path, string(source)).WithCodegenChecks().SemanticModel().Get(); err != nil {
			vet = "reject " + refusal(err)
		}
		if vet != frontend[1] {
			t.Errorf("%s: `oak vet` says %s, and the header %s", name, vet, frontend[1])
		}
		checked, err := compiler.New().WithFile(path, string(source)).Check().Get()
		if err != nil {
			t.Errorf("%s: the provers' check refuses the program: %v", name, err)
			continue
		}
		env := object.NewEnvironment()
		env.SetCheckedTypes(checked.TypeChecker)
		if failed, isErr := evaluator.Eval(checked.Tree.Root, env).(*object.Error); isErr {
			t.Errorf("%s: the program does not load: %s", name, failed.Message)
		} else if vet == "accept" {
			if value := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env); value.Inspect() != "42" {
				t.Errorf("%s: main() is %s in the interpreter, want 42", name, value.Inspect())
			}
		}
		model, err := compiler.New().WithSyntaxRewrite(prove.Obligations).WithFile(path, string(source)).Check().Get()
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		results, err := prove.Theorems(model, 0)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		said := map[string]string{}
		for _, result := range results {
			said[result.Name] = string(result.Status)
			if result.Status != prove.Decided {
				said[result.Name] += ": " + strings.Join(strings.Fields(result.Detail), " ")
			}
		}
		stated := caseTheorem.FindAllStringSubmatch(string(source), -1)
		if len(stated) == 0 || len(stated) != len(results) {
			t.Errorf("%s: the header states %d theorems and the program has %d", name, len(stated), len(results))
		}
		for _, line := range stated {
			if said[line[2]] != line[1] {
				t.Errorf("%s: %s is %q, and the header states %s", name, line[2], said[line[2]], line[1])
			}
		}
		theorems += len(stated)
	}
	if theorems < 46 {
		t.Errorf("the cases state %d theorems: some were lost", theorems)
	}
}
