package codegen_test

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
)

// A name of the program that a header of the unit defines as an
// object-like macro is refused, and never built into another name
// (docs/spec/90-backend.md, "C identifier mangling"; library request D73).
// The unit holds one line for each value name it writes as the program
// spelled it, after the last header and before the first line that comes
// from the program, and a C compiler that folds the line's comparison
// stops there when the name is a macro (codegen/name_stops.go).
//
// The tests of this file hold the lines themselves, on any host: that
// every such name has its line, where the lines stand, what a C compiler
// says at one, and how those words are read. The macros are the tests'
// own, given to the C compiler as arguments. What the host's headers
// define is asked of the host in header_names_e2e_test.go.

var (
	stopLine      = regexp.MustCompile(`^OAK_NAME_IS_FREE\(([A-Za-z_][A-Za-z0-9_]*)\);$`)
	cIdentifier   = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*`)
	cBlockComment = regexp.MustCompile(`(?s)/\*.*?\*/`)
)

// unitStops reads the stop lines of an emitted unit: the names, and the
// numbers of the first line of their block (its comment) and of the last
// (its #endif), counted from 1. A unit without the block gives no names.
func unitStops(t *testing.T, generated string) (names []string, first, last int) {
	t.Helper()
	lines := strings.Split(generated, "\n")
	for number, line := range lines {
		if strings.HasPrefix(line, "/* names of the program") {
			if first != 0 {
				t.Fatalf("the unit has two blocks of stop lines, at lines %d and %d", first, number+1)
			}
			first = number + 1
		}
		if m := stopLine.FindStringSubmatch(line); m != nil {
			if first == 0 {
				t.Fatalf("line %d is a stop line above the block's comment", number+1)
			}
			names = append(names, m[1])
			last = number + 1
		}
	}
	if first == 0 {
		return nil, 0, 0
	}
	if last == 0 || last >= len(lines) || lines[last] != "#endif" {
		t.Fatalf("the block of stop lines that begins at line %d does not end in #endif", first)
	}
	last++
	want := []string{
		"#if defined(__clang__) || defined(__GNUC__)",
		"#define OAK_NAME_(...) #__VA_ARGS__",
		"#define OAK_NAME_IS_FREE(name) typedef char oak_name_is_free_##name[ __builtin_strcmp(OAK_NAME_(name), #name) == 0 ? 1 : -1 ]",
	}
	at := last - 1 - len(names) - len(want)
	for i, line := range want {
		if at+i < 0 || lines[at+i] != line {
			t.Fatalf("line %d of the unit is %q, want %q", at+i+1, lines[max(at+i, 0)], line)
		}
	}
	if !sort.StringsAreSorted(names) {
		t.Errorf("the stop lines are not in the order of their names: %v", names)
	}
	for i := 1; i < len(names); i++ {
		if names[i] == names[i-1] {
			t.Errorf("%s has two stop lines", names[i])
		}
	}
	return names, first, last
}

// cTokens are the identifiers of C text outside comments and literals.
func cTokens(text string) map[string]bool {
	text = cBlockComment.ReplaceAllString(text, " ")
	tokens := map[string]bool{}
	for _, line := range strings.Split(text, "\n") {
		line = cComment.ReplaceAllString(cLiteral.ReplaceAllString(line, `""`), "")
		for _, token := range cIdentifier.FindAllString(line, -1) {
			tokens[token] = true
		}
	}
	return tokens
}

// stopLinePrograms are the feature programs the tests of this file emit:
// every name each declares itself carries zq or Zq.
func stopLinePrograms() map[string]string {
	programs := map[string]string{"features": strings.NewReplacer("//@declarations", "", "//@calls", "").Replace(reservedNamesProgram)}
	for name, source := range helperPrograms {
		programs["helpers: "+name] = source
	}
	for name, source := range lateHeaderPrograms {
		programs[name] = source
	}
	base, _ := calledProgram(calledPositions[0], []calledCell{{name: "zq_held", arity: 1, index: 1}})
	programs["every header"] = base
	// A target constant's static stands under a prefix of the emitter's
	// (docs/spec/92-ffi.md section 2.11), so its Oak name is no name the
	// unit writes and has no line, whether it is the macro the constant
	// reads, as it usually is, or another: a line for CLOCK_REALTIME would
	// stop every C compiler at the constant's own header.
	programs["target constants"] = `
CLOCK_REALTIME: c.Int = c.const("CLOCK_REALTIME", "<time.h>")
zq_monotonic: c.Int = c.const("CLOCK_MONOTONIC", "<time.h>")

zq_same: (zq_id: c.Int): Bool = i32(zq_id) == i32(CLOCK_REALTIME)

main: (): i32 {
  zq_same(zq_monotonic) ? 7 | 42
}
`
	return programs
}

// Every value name a unit writes as the program spelled it has its stop
// line, and the unit has a line for no other name. The feature programs
// mark their own names, so the test reads both sets off the emitted text:
// an identifier of the unit that begins with the mark is a variable, a
// field or a payload member written as the program wrote it, since every
// other name of the program stands behind a prefix of the emitter's. A
// place of the emitter that writes a field or a variable without the
// spelling that remembers it (cVariable, cMember) fails here by being
// emitted.
func TestEveryNameAUnitWritesAsTheProgramDidHasItsStopLine(t *testing.T) {
	dir := t.TempDir()
	total := 0
	for name, source := range stopLinePrograms() {
		generated, err := emitProgram(dir, source)
		if err != nil {
			t.Errorf("%s: the program does not compile: %v", name, err)
			continue
		}
		names, first, last := unitStops(t, generated)
		if len(names) == 0 {
			t.Errorf("%s: the unit has no stop lines", name)
			continue
		}
		lines := strings.Split(generated, "\n")
		written := cTokens(strings.Join(lines[last:], "\n"))
		above := cTokens(strings.Join(lines[:first-1], "\n"))
		stopped := map[string]bool{}
		for _, stop := range names {
			stopped[stop] = true
			if !written[stop] {
				t.Errorf("%s: the unit has a stop line for %s and writes no such identifier below it", name, stop)
			}
		}
		for token := range written {
			if programMark.MatchString(token[:min(len(token), 2)]) && !stopped[token] {
				t.Errorf("%s: the unit writes %s as the program spelled it and has no stop line for it", name, token)
			}
		}
		for token := range above {
			if programMark.MatchString(token[:min(len(token), 2)]) {
				t.Errorf("%s: the unit writes %s above its stop lines", name, token)
			}
		}
		total += len(names)
	}
	if total < 100 {
		t.Fatalf("only %d stop lines were read from the units; the reading is broken", total)
	}
}

// The stop lines stand after the last header of a unit and before its
// first line from the program: a macro a header defines is in force where
// the lines ask, and none is defined between them and the names they ask
// about.
func TestTheStopLinesStandBetweenTheHeadersAndTheProgram(t *testing.T) {
	dir := t.TempDir()
	for name, source := range stopLinePrograms() {
		generated, err := emitProgram(dir, source)
		if err != nil {
			t.Errorf("%s: the program does not compile: %v", name, err)
			continue
		}
		_, first, last := unitStops(t, generated)
		if first == 0 {
			t.Errorf("%s: the unit has no stop lines", name)
			continue
		}
		seen := map[string]bool{}
		for number, line := range strings.Split(generated, "\n") {
			if m := includeLine.FindStringSubmatch(line); m != nil {
				if !seen[m[1]] && number+1 > first {
					t.Errorf("%s: the unit first includes <%s> at line %d, below its stop lines (%d to %d)", name, m[1], number+1, first, last)
				}
				seen[m[1]] = true
			}
		}
		if len(seen) == 0 {
			t.Errorf("%s: no header of the unit was read; the reading is broken", name)
		}
	}
}

// compilerFolds reports whether cc is one of the compilers the guard of
// the stop lines admits, by the macros it predefines.
func compilerFolds(t *testing.T, cc, dir string) bool {
	t.Helper()
	probe := filepath.Join(dir, "probe.c")
	if err := os.WriteFile(probe, []byte("#if defined(__clang__) || defined(__GNUC__)\nint oak_folds;\n#endif\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	out, err := exec.CommandContext(ctx, cc, "-E", probe).Output()
	return err == nil && strings.Contains(string(out), "oak_folds")
}

// stopLineProgram declares one local for each shape of macro the tests
// give the C compiler as an argument.
const stopLineProgram = `
main: (): i32 {
  zq_alias: u32 = 1
  zq_number: u32 = 2
  zq_text: u32 = 3
  zq_list: u32 = 4
  zq_nothing: u32 = 5
  zq_bracket: u32 = 6
  zq_called: u32 = 7
  zq_same: u32 = 8
  zq_plain: u32 = 14
  i32_bits_u32(zq_alias + zq_number + zq_text + zq_list + zq_nothing + zq_bracket + zq_called + zq_same + zq_plain - 8)
}
`

// checkC runs the C compiler over an emitted unit without linking it and
// returns what it said and whether it accepted the unit.
func checkC(t *testing.T, cc, dir, generated string, arguments ...string) (words string, accepted bool) {
	t.Helper()
	input := filepath.Join(dir, "unit.c")
	if err := os.WriteFile(input, []byte(generated), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	arguments = append(append([]string{"-std=c99"}, arguments...), "-c", "-o", filepath.Join(dir, "unit.o"), input)
	out, err := exec.CommandContext(ctx, cc, arguments...).CombinedOutput()
	if ctx.Err() != nil {
		t.Fatalf("the C compiler did not finish: %v", ctx.Err())
	}
	return string(out), err == nil
}

// A stop line stops the C compiler exactly where its name is an
// object-like macro that is not the name itself, whatever the macro's
// replacement is: another identifier, a number, a string, a list with a
// comma, nothing at all. A function-like macro of the name and a macro
// defined as its own name are no macro of it, as they are none where the
// name stands as a variable. The stopped names are read from the
// compiler's words (codegen.StoppedNames).
func TestAStopLineStopsTheCCompilerAtAnObjectLikeMacro(t *testing.T) {
	cc := hostCompiler(t)
	dir := t.TempDir()
	if !compilerFolds(t, cc, dir) {
		t.Skip("the host's C compiler is neither GCC nor Clang: the stop lines are left out")
	}
	generated, err := compiler.New().WithSource("stops.oak", stopLineProgram).EmitC().Get()
	if err != nil {
		t.Fatalf("the program does not compile: %v", err)
	}
	if status, output, stopped := runC(t, cc, dir, "plain", generated); status != 42 || output != "" {
		t.Fatalf("without a macro: status %d, output %q, want 42\n%s", status, output, stopped)
	}
	// The flags of a build, and stricter ones: the lines are no reason
	// for a C compiler to speak.
	for _, flags := range [][]string{{"-O1"}, {"-O1", "-pedantic"}} {
		if words, accepted := checkC(t, cc, dir, generated, flags...); !accepted || strings.Contains(words, "oak_name_is_free_") || strings.Contains(words, "OAK_NAME") {
			t.Errorf("without a macro, cc %v: accepted %v, and the C compiler says of the stop lines:\n%s", flags, accepted, firstLines(words, 12))
		}
	}
	for _, tt := range []struct {
		name      string
		arguments []string
		want      []string
	}{
		{"object-like macros", []string{"-Dzq_alias=zq_other", "-Dzq_number=12", `-Dzq_text="/tmp/"`, "-Dzq_list=1, 2", "-Dzq_nothing=", "-Dzq_called(x)=x", "-Dzq_same=zq_same"},
			[]string{"zq_alias", "zq_list", "zq_nothing", "zq_number", "zq_text"}},
		{"a macro that leaves the line no declaration", []string{"-Dzq_bracket=("}, []string{"zq_bracket"}},
		{"a function-like macro and a macro of its own name", []string{"-Dzq_called(x)=x", "-Dzq_same=zq_same"}, nil},
	} {
		words, accepted := checkC(t, cc, dir, generated, tt.arguments...)
		got := codegen.StoppedNames(words, "unit.c", generated)
		if strings.Join(got, " ") != strings.Join(tt.want, " ") {
			t.Errorf("%s: the C compiler stopped at %v, want %v; it said:\n%s", tt.name, got, tt.want, firstLines(words, 20))
		}
		if accepted != (len(tt.want) == 0) {
			t.Errorf("%s: the C compiler accepted the unit: %v", tt.name, accepted)
		}
	}
}

// The words of both compilers are read, and nothing else is read as a
// stop: an error about another line, a note, a name the unit has no line
// for.
func TestStoppedNamesReadsTheWordsOfBothCompilers(t *testing.T) {
	unit := strings.Join([]string{
		"#include <stdint.h>",
		"#define OAK_NAME_(...) #__VA_ARGS__",
		"#define OAK_NAME_IS_FREE(name) typedef char oak_name_is_free_##name[ __builtin_strcmp(OAK_NAME_(name), #name) == 0 ? 1 : -1 ]",
		"OAK_NAME_IS_FREE(count);",
		"OAK_NAME_IS_FREE(sv_onstack);",
		"OAK_NAME_IS_FREE(total);",
		"#endif",
		"static int total = 1;",
	}, "\n")
	for _, tt := range []struct {
		name, words string
		want        []string
	}{
		{"Clang", `/tmp/oak-build-1/program.c:5:1: error: 'oak_name_is_free_sv_onstack' declared as an array with a negative size
    5 | OAK_NAME_IS_FREE(sv_onstack);
      | ^~~~~~~~~~~~~~~~~~~~~~~~~~~~
/tmp/oak-build-1/program.c:3:70: note: expanded from macro 'OAK_NAME_IS_FREE'
    3 | #define OAK_NAME_IS_FREE(name) typedef char oak_name_is_free_##name[ __builtin_strcmp(OAK_NAME_(name), #name) == 0 ? 1 : -1 ]
      |                                                                      ^~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
1 error generated.
`, []string{"sv_onstack"}},
		{"GCC", `program.c:3:45: error: size of array 'oak_name_is_free_count' is negative
    3 | #define OAK_NAME_IS_FREE(name) typedef char oak_name_is_free_##name[ __builtin_strcmp(OAK_NAME_(name), #name) == 0 ? 1 : -1 ]
      |                                             ^~~~~~~~~~~~~~~~~
program.c:4:1: note: in expansion of macro 'OAK_NAME_IS_FREE'
    4 | OAK_NAME_IS_FREE(count);
      | ^~~~~~~~~~~~~~~~
program.c:3:45: error: size of array 'oak_name_is_free_total' is negative
`, []string{"count", "total"}},
		{"Clang, a replacement that leaves no declaration", `program.c:6:1: error: expected ')'
    6 | OAK_NAME_IS_FREE(total);
`, []string{"total"}},
		{"GCC, a replacement that leaves no declaration", `program.c:3:125: error: expected ')' before ']' token
program.c:6:1: note: in expansion of macro 'OAK_NAME_IS_FREE'
`, []string{"total"}},
		{"an error of another line", "program.c:8:12: error: redefinition of 'total'\n", nil},
		{"a name without a line", "program.c:9:1: error: 'oak_name_is_free_other' declared as an array with a negative size\n", nil},
		{"a warning", "program.c:5:1: warning: 'oak_name_is_free_sv_onstack' is unused\n", nil},
		{"another file", "other.c:5:1: error: expected ')'\n", nil},
		{"nothing", "", nil},
	} {
		if got := codegen.StoppedNames(tt.words, "program.c", unit); strings.Join(got, " ") != strings.Join(tt.want, " ") {
			t.Errorf("%s: read %v, want %v", tt.name, got, tt.want)
		}
	}
}
