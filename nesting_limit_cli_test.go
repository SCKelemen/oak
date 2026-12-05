package main

import (
	"fmt"
	"os/exec"
	"path/filepath"
	"runtime/debug"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/parser"
)

// The parser's limits on every command that compiles source
// (docs/spec/10-syntax.md section 15). The review's inputs ended each of
// these commands with a Go stack overflow, which cannot be recovered: two
// megabytes of `[`, three million parentheses, two million unary operators
// and a chain of half a million field accesses. A hundred thousand of each
// is enough here, because the commands run on a stack of 64 MiB, one
// eighth of what a goroutine's stack can grow to.

// commandStack is the stack every command of these tests runs on, but the
// one that reads a chain of early returns as long as its limit allows.
const commandStack = 64 << 20

// onCommandStack runs f with the goroutine stack limited to commandStack.
func onCommandStack(f func()) {
	onStack(commandStack, f)
}

// onStack runs f with the goroutine stack limited to size bytes.
func onStack(size int, f func()) {
	previous := debug.SetMaxStack(size)
	defer debug.SetMaxStack(previous)
	f()
}

// errorLines returns the lines of a command's output that report an error.
func errorLines(output string) []string {
	var lines []string
	for _, line := range strings.Split(output, "\n") {
		if strings.HasPrefix(line, "error[") {
			lines = append(lines, line)
		}
	}
	return lines
}

// TestNestingPastTheLimitIsOneError nests each of the review's shapes a
// hundred times past the limit. Every command reports the limit once, with
// the code and the place of the token that passes it, and exits as it does
// for any syntax error.
func TestNestingPastTheLimitIsOneError(t *testing.T) {
	const (
		limit = parser.MaxNestingDepth
		units = 100 * limit
	)
	cases := []struct {
		name, source string
		column       int // of the token that passes the limit, on line 1
	}{
		// The statement is level 1 and its value level 2. A parenthesis, a
		// bracket and a minus each open one more level, so the one that
		// stands past the limit is as many as the limit has levels.
		{"parentheses", "main: (): i32 = " + strings.Repeat("(", units) + "0" + strings.Repeat(")", units) + "\n", 16 + limit},
		{"brackets", strings.Repeat("[", units), limit},
		{"negations", "main: (): i32 = " + strings.Repeat("-", units) + "1\n", 16 + limit},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			root := writeTree(t, map[string]string{
				"deep.oak":            tc.source,
				"pkg/main.oak":        tc.source,
				"tests/deep_test.oak": tc.source,
			})
			t.Chdir(root)
			out := filepath.Join(root, "out")
			pkg, tests := filepath.Join(root, "pkg"), filepath.Join(root, "tests")
			for _, run := range []struct {
				args   []string
				file   string
				status int
			}{
				{[]string{"vet", "deep.oak"}, "deep.oak", 1},
				{[]string{"build", "-o", out, "deep.oak"}, "deep.oak", 1},
				{[]string{"run", "deep.oak"}, "deep.oak", 1},
				{[]string{"prove", "deep.oak"}, "deep.oak", 2},
				{[]string{"vet", pkg}, filepath.Join(pkg, "main.oak"), 1},
				{[]string{"build", "-o", out, pkg}, filepath.Join(pkg, "main.oak"), 1},
				{[]string{"prove", pkg}, filepath.Join(pkg, "main.oak"), 2},
				{[]string{"test", tests}, filepath.Join(tests, "deep_test.oak"), 2},
			} {
				command := "oak " + strings.Join(run.args, " ")
				var (
					status int
					output string
				)
				onCommandStack(func() { status, output = oak(t, run.args...) })
				if status != run.status {
					t.Errorf("%s: exit status %d, want %d\n%s", command, status, run.status, clipOutput(output))
				}
				errors := errorLines(output)
				want := fmt.Sprintf("error[%s]: %s:1:%d: nesting is deeper than %d levels here", parser.CodeNestingLimit, run.file, tc.column, parser.MaxNestingDepth)
				if len(errors) != 1 || !strings.HasPrefix(errors[0], want) {
					t.Errorf("%s: want one error, a line that begins %q, got %d:\n%s", command, want, len(errors), clipOutput(output))
				}
			}
		})
	}
}

// clipOutput keeps a failure message readable when a command prints more
// than it should.
func clipOutput(output string) string {
	if len(output) > 2000 {
		return output[:2000] + "\n... (" + fmt.Sprint(len(output)) + " bytes)"
	}
	return output
}

// TestNestingAtTheLimitCompiles is the other side of the limit: a program
// nested as deep as the parser accepts goes through every pass behind the
// parser, on the same stack, and the program it builds runs. The limit
// leaves the value of a top-level function two levels fewer than it has
// (the function is level 1 and its value level 2), for parentheses and for
// the branches of a chain of conditionals alike.
func TestNestingAtTheLimitCompiles(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	const limit = parser.MaxNestingDepth
	programs := []struct {
		name  string
		units int
		build func(n int) string
	}{
		{"parentheses", limit - 2, func(n int) string {
			return "main: (): i32 = " + strings.Repeat("(", n) + "42" + strings.Repeat(")", n) + "\n"
		}},
		{"a chain of conditionals", limit - 2, func(n int) string {
			return "pick: (c: Bool): i32 = " + strings.Repeat("c ? 1 | ", n) + "42\nmain: (): i32 = pick(false)\n"
		}},
	}
	for _, program := range programs {
		t.Run(program.name, func(t *testing.T) {
			root := writeTree(t, map[string]string{
				"limit.oak":  program.build(program.units) + "\nholds: theorem (x: u8) { main() == 42 }\n",
				"deeper.oak": program.build(program.units + 1),
			})
			t.Chdir(root)
			out := filepath.Join(root, "limit")
			for _, args := range [][]string{
				{"vet", "limit.oak"},
				{"prove", "--solver", "go", "limit.oak"},
				{"build", "-o", out, "limit.oak"},
			} {
				var (
					status int
					output string
				)
				onCommandStack(func() { status, output = oak(t, args...) })
				if status != 0 || len(errorLines(output)) != 0 {
					t.Fatalf("oak %s: exit status %d\n%s", strings.Join(args, " "), status, clipOutput(output))
				}
			}
			if status := exitCode(t, exec.Command(out).Run()); status != 42 {
				t.Errorf("the program built at the limit exits %d, want 42", status)
			}
			status, output := oak(t, "vet", "deeper.oak")
			if errors := errorLines(output); status != 1 || len(errors) != 1 || !strings.Contains(errors[0], parser.CodeNestingLimit) {
				t.Errorf("one unit past the limit: exit status %d, want 1 and %s alone:\n%s", status, parser.CodeNestingLimit, clipOutput(output))
			}
		})
	}
}

// guardClauses is a function of n guard clauses one after another, which
// answers i+1 for the argument i that clause i tests and 0 for any other.
func guardClauses(n int) string {
	var source strings.Builder
	source.WriteString("pick: (x: u32): u32 {\n")
	for i := 0; i < n; i++ {
		fmt.Fprintf(&source, "  x == u32(%d) ? { return u32(%d) }\n", i, i+1)
	}
	source.WriteString("  u32(0)\n}\n")
	return source.String()
}

// TestGuardClausesInARowCompile: a run of guard clauses is flat in the
// source. The statements follow one another, and the nesting is what the
// lowering of early returns makes of them (section 2e), so the nesting
// limit does not count it. Three thousand guard clauses in a row, about
// three times as many as the limit has levels, go through every pass
// behind the parser on the same stack, and the program they build answers
// for the first clause, for the last, and for an argument no clause tests.
// The C they are emitted as is flat too (docs/spec/90-backend.md section
// 15a): with a block for each clause the C compiler refused the 2,048th.
func TestGuardClausesInARowCompile(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	const clauses = 3000
	if clauses < parser.MaxNestingDepth {
		t.Fatalf("%d guard clauses are fewer than the nesting limit has levels", clauses)
	}
	program := guardClauses(clauses) + fmt.Sprintf(`
main: (): i32 {
  (pick(u32(0)) == u32(1) && pick(u32(%d)) == u32(%d) && pick(u32(%d)) == u32(0)) ? 42 | 1
}

holds: theorem (x: u8) { main() == 42 }
`, clauses-1, clauses, clauses)
	root := writeTree(t, map[string]string{"guards.oak": program})
	t.Chdir(root)
	out := filepath.Join(root, "guards")
	for _, args := range [][]string{
		{"vet", "guards.oak"},
		{"prove", "--solver", "go", "guards.oak"},
		{"build", "-o", out, "guards.oak"},
	} {
		var (
			status int
			output string
		)
		onCommandStack(func() { status, output = oak(t, args...) })
		if status != 0 || len(errorLines(output)) != 0 {
			t.Fatalf("oak %s: exit status %d\n%s", strings.Join(args, " "), status, clipOutput(output))
		}
	}
	if status := exitCode(t, exec.Command(out).Run()); status != 42 {
		t.Errorf("the program of %d guard clauses exits %d, want 42", clauses, status)
	}
}

// TestALineOfOperatorsCompiles: a line of operators is flat in the source
// too. `a + b + c` is a tree as deep as the line is long only because each
// operator holds what stands on its left, so the nesting limit does not
// count it. A line of 1,200 additions, more than the limit has levels,
// goes through every pass behind the parser and the program it builds
// runs, and so does a line of 4,000. The terms of these lines are
// literals, which the C backend folds; a line over names is emitted
// through temporaries past the depth a C compiler reads
// (docs/spec/90-backend.md section 15a), and the tests of the code
// generator build and run one of 2,000 for each operator.
func TestALineOfOperatorsCompiles(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	const built, checked = 1200, 4000
	if built < parser.MaxNestingDepth {
		t.Fatalf("a line of %d operators is shorter than the nesting limit has levels", built)
	}
	line := func(operators int) string {
		return "main: (): i32 = " + strings.Repeat("0 + ", operators) + "42\n\nholds: theorem (x: u8) { main() == 42 }\n"
	}
	root := writeTree(t, map[string]string{"line.oak": line(built), "longer.oak": line(checked)})
	t.Chdir(root)
	out, longer := filepath.Join(root, "line"), filepath.Join(root, "longer")
	for _, args := range [][]string{
		{"vet", "line.oak"},
		{"prove", "--solver", "go", "line.oak"},
		{"build", "-o", out, "line.oak"},
		{"vet", "longer.oak"},
		{"prove", "--solver", "go", "longer.oak"},
		{"build", "-o", longer, "longer.oak"},
	} {
		var (
			status int
			output string
		)
		onCommandStack(func() { status, output = oak(t, args...) })
		if status != 0 || len(errorLines(output)) != 0 {
			t.Fatalf("oak %s: exit status %d\n%s", strings.Join(args, " "), status, clipOutput(output))
		}
	}
	if status := exitCode(t, exec.Command(out).Run()); status != 42 {
		t.Errorf("the program of a line of %d operators exits %d, want 42", built, status)
	}
	if status := exitCode(t, exec.Command(longer).Run()); status != 42 {
		t.Errorf("the program of a line of %d operators exits %d, want 42", checked, status)
	}
}

// TestRunsPastTheirLimitAreOneError: what stands in a row has limits of
// its own, because every pass behind the parser descends the tree it makes
// by recursion: a line of parser.MaxOperatorChain operators, and
// parser.MaxReturnChain guard clauses one after another. One more is one
// error, at the operator or the clause, with the code of the nesting
// limit, and the command exits as it does for any syntax error.
// The lowering of early returns descends once for each clause it accepts,
// so the commands run on a stack of 128 MiB here, a quarter of what a
// goroutine's stack can grow to.
func TestRunsPastTheirLimitAreOneError(t *testing.T) {
	const (
		operators = parser.MaxOperatorChain
		clauses   = parser.MaxReturnChain
	)
	root := writeTree(t, map[string]string{
		"line.oak": "main: (): i32 = a" + strings.Repeat(".a", 2*operators) + "\n",
		"long.oak": guardClauses(clauses+1) + "\nmain: (): i32 = 0\n",
	})
	t.Chdir(root)
	for _, tc := range []struct {
		file, want string
	}{
		// The first access is at column 18 and each is two characters:
		// the one after as many as the limit allows is the one too many.
		{"line.oak", fmt.Sprintf("error[%s]: line.oak:1:%d: more than %d operators, calls and accesses follow one another here", parser.CodeNestingLimit, 18+2*operators, operators)},
		// Clause k is on line k+1, two columns in.
		{"long.oak", fmt.Sprintf("error[%s]: long.oak:%d:3: the early returns of this function nest what follows them deeper here than %d in a row would", parser.CodeNestingLimit, clauses+2, clauses)},
	} {
		for _, run := range []struct {
			args   []string
			status int
		}{
			{[]string{"vet", tc.file}, 1},
			{[]string{"build", "-o", filepath.Join(root, "out"), tc.file}, 1},
			{[]string{"prove", tc.file}, 2},
		} {
			command := "oak " + strings.Join(run.args, " ")
			var (
				status int
				output string
			)
			onStack(128<<20, func() { status, output = oak(t, run.args...) })
			if status != run.status {
				t.Errorf("%s: exit status %d, want %d\n%s", command, status, run.status, clipOutput(output))
			}
			if errors := errorLines(output); len(errors) != 1 || !strings.HasPrefix(errors[0], tc.want) {
				t.Errorf("%s: want one error, a line that begins %q, got %d:\n%s", command, tc.want, len(errors), clipOutput(output))
			}
		}
	}
}

// TestSyntaxErrorsStopAtTheLimit: a file of a hundred thousand mistakes is
// told about parser.MaxSyntaxErrors of them, by every command, and the last
// one says that the parser stopped. In a package each file has its own
// count.
func TestSyntaxErrorsStopAtTheLimit(t *testing.T) {
	const mistakes = 100000
	flood := strings.Repeat("}\n", mistakes)
	root := writeTree(t, map[string]string{
		"flood.oak":    flood,
		"pkg/a.oak":    flood,
		"pkg/b.oak":    flood,
		"pkg/main.oak": "main: (): i32 = 0\n",
	})
	t.Chdir(root)
	out := filepath.Join(root, "out")
	pkg := filepath.Join(root, "pkg")
	note := fmt.Sprintf("  = note: %d syntax errors is the limit for one file: the parser stops here and reports nothing after it", parser.MaxSyntaxErrors)
	for _, run := range []struct {
		args   []string
		files  int
		status int
	}{
		{[]string{"vet", "flood.oak"}, 1, 1},
		{[]string{"build", "-o", out, "flood.oak"}, 1, 1},
		{[]string{"run", "flood.oak"}, 1, 1},
		{[]string{"prove", "flood.oak"}, 1, 2},
		{[]string{"vet", pkg}, 2, 1},
		{[]string{"build", "-o", out, pkg}, 2, 1},
	} {
		command := "oak " + strings.Join(run.args, " ")
		var (
			status int
			output string
		)
		onCommandStack(func() { status, output = oak(t, run.args...) })
		if status != run.status {
			t.Errorf("%s: exit status %d, want %d", command, status, run.status)
		}
		errors := errorLines(output)
		if len(errors) != run.files*parser.MaxSyntaxErrors {
			t.Errorf("%s: %d errors, want %d for each of %d file(s):\n%s", command, len(errors), parser.MaxSyntaxErrors, run.files, clipOutput(output))
			continue
		}
		for _, line := range errors {
			if !strings.HasPrefix(line, "error["+parser.CodeStrayToken+"]: ") {
				t.Errorf("%s: want every error to be %s, got %s", command, parser.CodeStrayToken, line)
				break
			}
		}
		if got := strings.Count(output, note); got != run.files {
			t.Errorf("%s: the note that the parser stopped is printed %d times, want %d:\n%s", command, got, run.files, clipOutput(output))
		}
		// The note follows the last error of its file, line 20.
		last := fmt.Sprintf(":%d:1: ", parser.MaxSyntaxErrors)
		for _, block := range strings.Split(output, "\nerror[")[1:] {
			if strings.Contains(block, note) != strings.Contains(strings.SplitN(block, "\n", 2)[0], last) {
				t.Errorf("%s: the note is not on the error of line %d:\n%s", command, parser.MaxSyntaxErrors, clipOutput("error["+block))
				break
			}
		}
	}
}
