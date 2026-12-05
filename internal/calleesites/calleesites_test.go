package calleesites

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The reader is held to what it says it finds, on sources written for it:
// a callee read as a name by an assertion and by a case of a type switch,
// a method named by its receiver's type, a function that reads the
// binding, and a read of the callee that is no reading of a name.
func TestReadFindsTheReadingsOfACalleeAsAName(t *testing.T) {
	dir := t.TempDir()
	write := func(name, text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte("package stage\n\n"+text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("callee.go", `func builtinCallee(call *ast.InvocationExpression) (string, bool) {
	callee, named := call.Function.(*ast.Identifier)
	if !named || call.CheckedBinding != ast.CallIntrinsic {
		return "", false
	}
	return callee.Value, true
}

func bySpelling(call *ast.InvocationExpression) (string, bool) {
	callee, named := call.Function.(*ast.Identifier)
	return callee.Value, named
}
`)
	write("stage.go", `func asserts(call *ast.InvocationExpression) bool {
	id, ok := call.Function.(*ast.Identifier)
	return ok && id.Value == "len"
}

func (c *checker) switches(call *ast.InvocationExpression) bool {
	switch call.Function.(type) {
	case *ast.Identifier:
		return true
	}
	return false
}

func walks(call *ast.InvocationExpression) { walk(call.Function) }

func asks(call *ast.InvocationExpression) bool {
	name, builtin := builtinCallee(call)
	return builtin && name == "len"
}
`)
	write("stage_test.go", `func inATest(call *ast.InvocationExpression) bool {
	_, ok := call.Function.(*ast.Identifier)
	return ok
}
`)
	sites, err := ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]int{"builtinCallee": 1, "bySpelling": 1, "asserts": 1, "checker.switches": 1}
	if len(sites.Named) != len(want) {
		t.Errorf("the functions that read a callee as a name: got %v, want %v", sites.Named, want)
	}
	for name, count := range want {
		if sites.Named[name] != count {
			t.Errorf("%s: %d readings of a callee as a name, want %d", name, sites.Named[name], count)
		}
	}
	if !sites.Binding["builtinCallee"] || sites.Binding["bySpelling"] || sites.Binding["asserts"] {
		t.Errorf("the functions that read the binding: got %v, want builtinCallee alone", sites.Binding)
	}
	if sites.File["asserts"] != "stage.go" || sites.File["builtinCallee"] != "callee.go" {
		t.Errorf("the files of the functions: got %v", sites.File)
	}

	// The rule: a decider reads the binding, and every other reading is
	// recorded exactly.
	held := sites.Hold([]string{"builtinCallee"}, map[string]Record{
		"bySpelling":       {Sites: 1, What: "written for the test"},
		"asserts":          {Sites: 1, What: "written for the test"},
		"checker.switches": {Sites: 1, What: "written for the test"},
	})
	if len(held) != 0 {
		t.Errorf("the sources meet the rule, and Hold reports %v", held)
	}
	for name, test := range map[string]struct {
		deciders []string
		recorded map[string]Record
		want     string
	}{
		"a decider that reads no binding": {[]string{"builtinCallee", "bySpelling"}, map[string]Record{"asserts": {1, "x"}, "checker.switches": {1, "x"}}, "bySpelling decides what a call is and does not read what the checker bound"},
		"a decider that is gone":          {[]string{"builtinCallee", "gone"}, map[string]Record{"bySpelling": {1, "x"}, "asserts": {1, "x"}, "checker.switches": {1, "x"}}, "gone is named as a function that decides"},
		"a reading that is not recorded":  {[]string{"builtinCallee"}, map[string]Record{"bySpelling": {1, "x"}, "checker.switches": {1, "x"}}, "asserts reads the callee of a call as a name"},
		"a count that moved":              {[]string{"builtinCallee"}, map[string]Record{"bySpelling": {1, "x"}, "asserts": {2, "x"}, "checker.switches": {1, "x"}}, "asserts reads the callee of a call as a name at 1 places, and 2 are recorded"},
		"a record whose function is gone": {[]string{"builtinCallee"}, map[string]Record{"bySpelling": {1, "x"}, "asserts": {1, "x"}, "checker.switches": {1, "x"}, "walks": {1, "x"}}, "walks is recorded and no longer reads"},
		"a record without a reason":       {[]string{"builtinCallee"}, map[string]Record{"bySpelling": {1, "x"}, "asserts": {1, " "}, "checker.switches": {1, "x"}}, "asserts is recorded without what its read does"},
	} {
		problems := sites.Hold(test.deciders, test.recorded)
		if len(problems) != 1 || !strings.Contains(problems[0], test.want) {
			t.Errorf("%s: Hold reports %v, want one line that holds %q", name, problems, test.want)
		}
	}
}
