package compiler

import (
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/declorder"
)

// A generic function is called from anywhere its name is in scope. A
// package has one scope (docs/spec/83-modules.md section 2), whatever the
// order of its declarations and of its files, and a function declared in a
// body is in scope from its declaration to the end of its block
// (docs/spec/10-syntax.md section 3). Each generated program calls one
// kind of generic function from one place; its oracle is the same program
// with everything declared first, which is the order every kind was
// accepted in. The program must give what its oracle gives, on the
// interpreter and in every build, and a call that does not satisfy the
// function's contract must be refused as its oracle is.
//
// A generic function with a constraint was made a template where its
// declaration was checked, so a call checked before it was left as it was
// written: `oak vet` accepted the program and the C compiler stopped at an
// undeclared function. An interface was declared where its declaration
// was checked, so a function or a call above it named a requirement that
// was not found. A function with a region parameter declared in a body
// kept the parameter, which no argument determines.
func TestGenericFunctionIsCalledWhereverItIsInScope(t *testing.T) {
	programs := declorder.Programs()
	for _, program := range programs {
		t.Run(program.Name, func(t *testing.T) {
			t.Parallel()
			name := "declorder_" + strings.NewReplacer(" ", "_", "/", "_", ",", "").Replace(program.Name)
			compilation := func(files map[string]string, tests bool) func() Compilation {
				if _, directory := files["oak.mod"]; !directory {
					return func() Compilation { return New().WithSource("main.oak", files["main.oak"]) }
				}
				root := writeModule(t, files)
				return func() Compilation { return New().WithPackageDir(root).WithTestFiles(tests) }
			}
			oracle := compilation(program.OracleFiles, false)
			comp := compilation(program.Files, program.Tests)
			source := declarationOrderSource(program.Files)

			if program.Refused != "" {
				for lane, check := range map[string]func(Compilation) error{
					"a check":         func(c Compilation) error { _, err := c.Check().Get(); return err },
					"a check for vet": func(c Compilation) error { _, err := c.WithCodegenChecks().Check().Get(); return err },
					"a build":         func(c Compilation) error { _, err := c.EmitC().Get(); return err },
				} {
					if err := check(oracle()); err == nil || !strings.Contains(err.Error(), program.Refused) {
						t.Fatalf("%s of the oracle: want %s, got %v\n%s", lane, program.Refused, err, declarationOrderSource(program.OracleFiles))
					}
					if err := check(comp()); err == nil || !strings.Contains(err.Error(), program.Refused) {
						t.Errorf("%s: want %s as for its oracle, got %v\n%s", lane, program.Refused, err, source)
					}
				}
				return
			}
			want := int64(program.Value)

			// The oracle says what the source says, on the interpreter
			// and in a build. Each lane is a subtest: one that refuses a
			// program stops there, and the others still say what they
			// give.
			t.Run("oracle", func(t *testing.T) {
				if got := interpretCheckedCompilation(t, oracle()); got != want {
					t.Errorf("the oracle interpreted %d, want %d\n%s", got, want, declarationOrderSource(program.OracleFiles))
				}
				if _, code, abnormal := buildAndRunFrom(t, name+"_oracle", oracle()); abnormal || int64(code) != want {
					t.Errorf("the oracle built to exit=(%d, abnormal=%v), want %d", code, abnormal, want)
				}
			})
			t.Run("interpreter", func(t *testing.T) {
				if got := interpretCheckedCompilation(t, comp()); got != want {
					t.Errorf("interpreted %d, and its oracle %d\n%s", got, want, source)
				}
			})
			t.Run("vet", func(t *testing.T) {
				if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
					t.Errorf("a check for vet refuses what its oracle is accepted with: %v\n%s", err, source)
				}
			})
			t.Run("c", func(t *testing.T) {
				if _, code, abnormal := buildAndRunFrom(t, name, comp()); abnormal || int64(code) != want {
					t.Errorf("built to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, source)
				}
			})
			t.Run("c at -O0", func(t *testing.T) {
				if _, code, abnormal := buildAndRunFrom(t, name+"_o0", comp(), "-O0"); abnormal || int64(code) != want {
					t.Errorf("built at -O0 to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, source)
				}
			})
			t.Run("native", func(t *testing.T) {
				if code, abnormal := buildNativeAndRun(t, name+"_native", comp()); abnormal || int64(code) != want {
					t.Errorf("built with native bodies to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, source)
				}
			})
		})
	}
	// Eighteen kinds of declaration by seventeen places, less the four
	// kinds that stay at package level in the two places inside a body,
	// and the seven that need no type in the place between a function and
	// its types.
	if len(programs) != 291 {
		t.Errorf("%d programs, want 291", len(programs))
	}
}

// declarationOrderSource is the text of a program's files, in the order of
// their names, which is the order a package's files are read in.
func declarationOrderSource(files map[string]string) string {
	var names []string
	for name := range files {
		if name != "oak.mod" {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	var out strings.Builder
	for _, name := range names {
		out.WriteString("--- " + name + "\n" + files[name])
	}
	return out.String()
}
