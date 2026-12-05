package compiler

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/internal/builtinnamed"
	"github.com/SCKelemen/oak/internal/ice"
)

const (
	// envBuiltinNamed asks for the whole table of types declared under a
	// builtin type's name: all checks every row, and anything else, or
	// nothing, the rows of four spellings.
	envBuiltinNamed = "OAK_BUILTINNAMED"
	// envBuiltinNamedOut names a file that takes one line for each row:
	// its name and columns, what the checker says of the row, of its
	// reading and of its twin, whether the C emitted for the row is the
	// reading's and the twin's, and a digest of that C.
	envBuiltinNamedOut = "OAK_BUILTINNAMED_OUT"
	// envBuiltinNamedKeep names a directory that takes each row's three
	// programs, <row>.named.oak, <row>.twin.oak and <row>.reading.oak.
	envBuiltinNamedKeep = "OAK_BUILTINNAMED_KEEP"
	// envBuiltinNamedJobs is how many rows are checked at a time.
	envBuiltinNamedJobs = "OAK_BUILTINNAMED_JOBS"
)

// builtinNamedResult is what the front end and the C emitter make of one
// row, of its twin and of its reading.
type builtinNamedResult struct {
	row builtinnamed.Row
	// named, twin and reading are "ok", "refused: " and the first error
	// of the check, "build: " and the first error of a build's own
	// stages, or "internal: " and the compiler's own failure.
	named, twin, reading string
	// asReading and asTwin are "same" where the C emitted for the row is
	// the C emitted for the other program with its name replaced,
	// "differs: " and the first line that differs, and "-" where one of
	// the two emits none.
	asReading, asTwin string
	// digest is a digest of the C emitted for the row, as it is, and ""
	// where none is: two compilers that give a row one digest emit one
	// program for it.
	digest string
}

// builtinNamedProgram checks source as `oak vet` does and emits its C as
// a build does.
func builtinNamedProgram(source string) (verdict, emitted string) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			verdict = "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			emitted = ""
			ice.Resume(outer)
		}
	}()
	if _, err := New().WithSource("row.oak", source).WithCodegenChecks().SemanticModel().Get(); err != nil {
		return "refused: " + firstErrorLine(err), ""
	}
	text, err := New().WithSource("row.oak", source).WithCodegenChecks().EmitC().Get()
	if err != nil {
		return "build: " + firstErrorLine(err), ""
	}
	return "ok", text
}

// builtinNamedWord replaces name by replacement in line wherever name is
// a whole part of an identifier or a word of a string: not inside a run
// of letters and digits.
func builtinNamedWord(line, name, replacement string) string {
	if name == "" || !strings.Contains(line, name) {
		return line
	}
	letter := func(c byte) bool {
		return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9'
	}
	var b strings.Builder
	for i := 0; i < len(line); {
		if strings.HasPrefix(line[i:], name) && (i == 0 || !letter(line[i-1])) &&
			(i+len(name) == len(line) || !letter(line[i+len(name)])) {
			b.WriteString(replacement)
			i += len(name)
			continue
		}
		b.WriteByte(line[i])
		i++
	}
	return b.String()
}

// builtinNamedOwn matches a line of the emitted C that is the program's
// own: it names one of the row's declarations. The lines before the first
// of them are the support code every program is emitted with.
var builtinNamedOwn = regexp.MustCompile(`oak_(id_)?(Record|Carrier|Box|Opt|row|kept|take|give|same|keep|pair|twice|boxed|converted|width|main)\b`)

// builtinNamedDeclared reports a line of the emitted C that defines the
// type the row declares under name: its typedef, its tag or its
// constructor, and not a support function that is named after the builtin
// (oak_f16_round_f32).
func builtinNamedDeclared(line, name string) bool {
	for _, form := range []string{"oak_" + name + ";", "oak_" + name + " {", "oak_" + name + "_tag", "oak_" + name + "_" + name + "("} {
		if strings.Contains(line, form) {
			return true
		}
	}
	return false
}

// builtinNamedLines is the program's own part of the emitted C, without
// the lines that name a place of the source. own is the name of the row's
// declaration in this text and row.Spelling the builtin's: own is written
// as the spelling, and so are the two forms the emitter gives a name of
// the program that is also a name of C (oak_id_<name> for a member,
// oak_0_<name> for a type). A refinement's C name is a typedef of its
// base, and a value of it is spelled by either (the base where the
// refinement is named like a builtin type), so both are written as the
// base.
func builtinNamedLines(text, own string, row builtinnamed.Row) (program []string) {
	started := false
	for _, line := range strings.Split(text, "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "//") || strings.HasPrefix(trimmed, "#line") {
			continue
		}
		if own != row.Spelling {
			line = builtinNamedWord(line, own, row.Spelling)
		}
		line = builtinNamedWord(line, "oak_id_"+row.Spelling, row.Spelling)
		line = builtinNamedWord(line, "oak_0_"+row.Spelling, "oak_"+row.Spelling)
		if !started && (builtinNamedOwn.MatchString(line) || builtinNamedDeclared(line, row.Spelling)) {
			started = true
		}
		if !started {
			continue
		}
		if row.Kind == builtinnamed.Refinement {
			line = builtinNamedWord(line, "oak_"+row.Spelling, row.Base)
		}
		program = append(program, line)
	}
	return withoutTheRowsStopLine(program, row.Spelling)
}

// nameStopsComment begins the block of stop lines of a unit
// (codegen/name_stops.go).
const nameStopsComment = "/* names of the program (docs/spec/90-backend.md"

// emptyNameStops is the block of stop lines without a line, as the
// emitter writes it: its comment, its guard, its two definitions, its end
// and the empty line after. It is read off the unit of a program that
// writes one name, so that it moves with the emitter.
var emptyNameStops = sync.OnceValue(func() []string {
	unit, err := New().WithSource("shell.oak", "main: (): i32 {\n  zq_only: i32 = 42\n  zq_only\n}\n").EmitC().Get()
	if err != nil {
		return nil
	}
	var shell []string
	inside := false
	for _, line := range strings.Split(unit, "\n") {
		if strings.HasPrefix(line, nameStopsComment) {
			inside = true
		}
		if !inside || line == "OAK_NAME_IS_FREE(zq_only);" {
			continue
		}
		shell = append(shell, line)
		if line == "" {
			return shell
		}
	}
	return nil
})

// withoutTheRowsStopLine leaves out of the lines of a unit the one stop
// line that a row and its reading cannot share, and nothing else. A unit
// holds one stop line for each value name it writes as the program
// spelled it (docs/spec/90-backend.md, "C identifier mangling"), and a
// name the emitter writes under its own form has none: a member spelled
// like a builtin type is oak_id_<name> and has no line, and the same
// member under the reading's name has one. spelling is that name as both
// units read once their names are written alike. Where the line was the
// only one of its block, the block is left as its shell, which the other
// unit, with no name to ask about, does not have: one shell is taken out,
// and only where every line of it is the emitter's (emptyNameStops). Every
// other stop line, a block that is there twice or not at all, and a block
// that holds a line of the program are compared like any line.
func withoutTheRowsStopLine(program []string, spelling string) []string {
	own := "OAK_NAME_IS_FREE(" + spelling + ");"
	kept := make([]string, 0, len(program))
	dropped := false
	for _, line := range program {
		if !dropped && line == own {
			dropped = true
			continue
		}
		kept = append(kept, line)
	}
	shell := emptyNameStops()
	for i, line := range kept {
		if !strings.HasPrefix(line, nameStopsComment) {
			continue
		}
		if len(shell) != 0 && i+len(shell) <= len(kept) && slices.Equal(kept[i:i+len(shell)], shell) {
			kept = append(kept[:i:i], kept[i+len(shell):]...)
		}
		break
	}
	return kept
}

// builtinNamedCompare reports whether the C emitted for a row is the C
// emitted for another of its programs, in which the declaration is named
// own: the program's own lines are the same, line for line. The support
// code before them is not compared. It is chosen by the names a program
// spells (a declaration named `f32` brings the float support whether or
// not a float is computed), and the commands of the table, which run the
// C compiler, are what holds it.
func builtinNamedCompare(namedC, otherC, own string, row builtinnamed.Row) string {
	got := builtinNamedLines(namedC, row.Spelling, row)
	want := builtinNamedLines(otherC, own, row)
	for i := 0; i < len(want) || i < len(got); i++ {
		var w, g string
		if i < len(want) {
			w = want[i]
		}
		if i < len(got) {
			g = got[i]
		}
		if w != g {
			return "differs: " + strings.Join(strings.Fields(g), " ") + " <> " + strings.Join(strings.Fields(w), " ")
		}
	}
	return "same"
}

func checkBuiltinNamedRow(row builtinnamed.Row) builtinNamedResult {
	result := builtinNamedResult{row: row, asReading: "-", asTwin: "-"}
	own := builtinnamed.Own(row.Spelling)
	var namedC, twinC, readingC string
	result.named, namedC = builtinNamedProgram(row.Named)
	if namedC != "" {
		result.digest = fmt.Sprintf("%x", sha256.Sum256([]byte(namedC)))[:16]
	}
	result.twin, twinC = builtinNamedProgram(row.Twin)
	if row.Reading == row.Twin {
		result.reading, readingC = result.twin, twinC
	} else {
		result.reading, readingC = builtinNamedProgram(row.Reading)
	}
	if result.named == "ok" && result.reading == "ok" {
		result.asReading = builtinNamedCompare(namedC, readingC, own, row)
	}
	if result.named == "ok" && result.twin == "ok" {
		result.asTwin = builtinNamedCompare(namedC, twinC, own, row)
	}
	return result
}

// builtinNamedShort are the spellings a default run checks: a fixed width,
// a width of the target's, a float and Bool.
var builtinNamedShort = map[string]bool{"u8": true, "int": true, "f32": true, "Bool": true}

func checkBuiltinNamed(t *testing.T) []builtinNamedResult {
	t.Helper()
	rows := builtinnamed.Rows()
	if os.Getenv(envBuiltinNamed) != "all" {
		var short []builtinnamed.Row
		for _, row := range rows {
			if builtinNamedShort[row.Spelling] {
				short = append(short, row)
			}
		}
		rows = short
	}
	jobs := runtime.GOMAXPROCS(0)
	if jobs > 6 {
		jobs = 6
	}
	if text := os.Getenv(envBuiltinNamedJobs); text != "" {
		n, err := strconv.Atoi(text)
		if err != nil || n < 1 {
			t.Fatalf("%s=%q is not a number of rows to check at a time", envBuiltinNamedJobs, text)
		}
		jobs = n
	}
	if keep := os.Getenv(envBuiltinNamedKeep); keep != "" {
		if err := os.MkdirAll(keep, 0o755); err != nil {
			t.Fatal(err)
		}
		for _, row := range rows {
			for suffix, text := range map[string]string{".named.oak": row.Named, ".twin.oak": row.Twin, ".reading.oak": row.Reading} {
				if err := os.WriteFile(filepath.Join(keep, row.Name+suffix), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
		}
	}
	results := make([]builtinNamedResult, len(rows))
	next := make(chan int)
	var wait sync.WaitGroup
	for worker := 0; worker < jobs; worker++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for index := range next {
				results[index] = checkBuiltinNamedRow(rows[index])
			}
		}()
	}
	for index := range rows {
		next <- index
	}
	close(next)
	wait.Wait()
	if out := os.Getenv(envBuiltinNamedOut); out != "" {
		var b strings.Builder
		for _, result := range results {
			row := result.row
			fmt.Fprintf(&b, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.Name, row.Kind, row.Spelling, row.Position, row.Form,
				result.named, result.reading, result.twin, result.asReading, result.asTwin, result.digest)
		}
		if err := os.WriteFile(out, []byte(b.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return results
}

// builtinNamedCode is the code of a refusal and the line and column it is
// placed at, or the verdict as it is.
var builtinNamedCode = regexp.MustCompile(`OAK-[A-Z][0-9]+\]: [0-9]+:[0-9]+`)

// TestATypeUnderABuiltinsNameIsReadOnceByEveryStage holds the table of
// library request D70 (internal/builtinnamed): a type declared under the
// name of a builtin type, in every position a type is written.
//
// Whether a declaration may take such a name is not settled, and the test
// holds nothing about which of the two the name should mean. It holds
// that every stage reads the name as the type checker does: a row is
// refused where its reading is refused, with the same code at the same
// line and column, and a row that is accepted is emitted as its reading
// is, but for the name, so the C compiler takes the one where it takes the
// other. No row reaches the compiler's own failure.
//
// What the comparison cannot see is a row whose reading fails as it does:
// `size_of[uint]()` was written by its Oak spelling beside every kind of
// declaration and beside none, and the C compiler stopped on each. The
// table is run on the commands for that (`oak vet`, a build, a native
// build, `oak run`, both provers), which this test does not do.
//
// Four spellings run by default. The whole table runs on request:
//
//	OAK_BUILTINNAMED=all go test ./compiler -run TestATypeUnderABuiltinsNameIsReadOnceByEveryStage -count=1
func TestATypeUnderABuiltinsNameIsReadOnceByEveryStage(t *testing.T) {
	results := checkBuiltinNamed(t)
	counts := map[string]int{}
	var wrong []string
	for _, result := range results {
		name := result.row.Name
		code := func(verdict string) string {
			if found := builtinNamedCode.FindString(verdict); found != "" {
				return strings.Replace(found, "]:", " at", 1)
			}
			return verdict
		}
		switch {
		case strings.HasPrefix(result.named, "internal") || strings.HasPrefix(result.reading, "internal") || strings.HasPrefix(result.twin, "internal"):
			counts["the compiler's own failure"]++
			wrong = append(wrong, name+": the compiler's own failure: "+result.named+" / "+result.reading+" / "+result.twin)
		case result.named != "ok" && result.reading != "ok":
			if code(result.named) != code(result.reading) {
				counts["refused otherwise than its reading"]++
				wrong = append(wrong, name+": refused with "+code(result.named)+", and its reading with "+code(result.reading))
				continue
			}
			counts["refused as its reading"]++
		case result.named != "ok":
			counts["refused where its reading is accepted"]++
			wrong = append(wrong, name+": "+result.named+", and its reading is accepted")
		case result.reading != "ok":
			counts["accepted where its reading is refused"]++
			wrong = append(wrong, name+": accepted, and its reading is "+result.reading)
		case result.asReading != "same":
			counts["emitted otherwise than its reading"]++
			wrong = append(wrong, name+": emitted otherwise than its reading: "+result.asReading)
		default:
			counts["emitted as its reading"]++
		}
	}
	var kinds []string
	for kind := range counts {
		kinds = append(kinds, fmt.Sprintf("%s %d", kind, counts[kind]))
	}
	sort.Strings(kinds)
	t.Logf("%d rows: %s", len(results), strings.Join(kinds, ", "))
	for i, line := range wrong {
		if i == 12 {
			t.Errorf("and %d more", len(wrong)-i)
			break
		}
		t.Error(line)
	}
}

// TestADeclarationThatReachesItsOwnBuiltinNameStaysRefused holds the two
// kinds of program that the search for a type that holds itself still
// refuses beside the rule of section 11.0c of docs/spec/20-types.md. A
// name of a builtin type written in a declaration under a name of its own
// holds no declaration (the rows of a held record, internal/builtinnamed).
// Inside a declaration under a builtin's name the search follows the name
// as it did, so a declaration that writes its own builtin name, and a
// cycle among declarations under builtin names, are OAK-T0902 although
// each name is the builtin where it is written. They are held back, not
// read otherwise: accepted, each builds and gives its value, and the
// default mode of `oak prove` does not end on it, a stack overflow in its
// walk for the witness pass (road map decision Q74; requests note, D70).
// The test is here so that a change which accepts them meets that.
func TestADeclarationThatReachesItsOwnBuiltinNameStaysRefused(t *testing.T) {
	for _, c := range []struct{ name, source, cycle string }{
		{"a refinement of a builtin under its own name", "u8: type = u8 where value > 5\nmain: (): i32 = 42\n", "(u8 -> u8)"},
		{"two refinements under each other's names", "u8: type = u16 where value > 5\nu16: type = u8 where value > 5\nmain: (): i32 = 42\n", "(u8 -> u16 -> u8)"},
		{"a struct under a builtin's name with a field of the name", "u32: type = struct { next: u32 }\nmain: (): i32 = 42\n", "(u32 -> u32)"},
		{"two structs under builtin names through a generic record", "Box[T]: type = struct { v: T, n: u32 }\nu8: type = struct { c: u16 }\nu16: type = struct { b: Box[u8] }\nmain: (): i32 = 42\n", "(u8 -> u16 -> Box -> u8)"},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("row.oak", c.source).WithCodegenChecks().SemanticModel().Get()
			if err == nil {
				t.Fatalf("accepted:\n%s", c.source)
			}
			if text := err.Error(); !strings.Contains(text, "OAK-T0902") || !strings.Contains(text, c.cycle) {
				t.Fatalf("want OAK-T0902 with %s, got: %v", c.cycle, err)
			}
		})
	}
}

// TestARefusalOfABuiltinsNameSaysWhichTypeItNames holds the words of the
// refusal of a record whose field is annotated with a name of the
// target's width in a program that declares a type under the name
// (docs/spec/20-types.md section 11.0c). The record is refused as it is
// without the declaration, at the field's type, with the same code and
// line, and a note says that two types are spelled so and which of them a
// type position names. Without the declaration there is no such note.
func TestARefusalOfABuiltinsNameSaysWhichTypeItNames(t *testing.T) {
	// A source handed over without a file has a line and a column alone;
	// a file of a package is named before them.
	const note = "two types are spelled int in this program: the builtin type, and the type declared at 1:1. " +
		"Where a type is written the name is the builtin type (type 1 of the 2 spelled this way), whatever the program declares under it; " +
		"the declared type is what its own constructors make (docs/spec/20-types.md section 11.0c)"
	for _, c := range []struct {
		name, source, code, line string
		noted                    bool
	}{
		{
			name:   "a_field_beside_a_type_that_is_another_type",
			source: "int: type = i64\nRecord: type = struct { held: int, other: u32 }\nmain: (): i32 = 42\n",
			code:   CodeRecordLayout, line: "record Record has no layout: field held: the type int has no established placement", noted: true,
		},
		{
			name:   "a_field_beside_a_refinement_of_the_stored_size",
			source: "int: type = i32 where value > 5\nRecord: type = struct { held: int, other: u32 }\nmain: (): i32 = 42\n",
			code:   CodeRecordLayout, line: "record Record has no layout: field held: the type int has no established placement", noted: true,
		},
		{
			name:   "the_size_of_such_a_record",
			source: "int: type = struct { a: i32 }\nRecord: type = struct { held: int, other: u32 }\nmain: (): i32 = i32_bits_u32(size_of[Record]())\n",
			code:   CodeLayoutQuery, line: "size_of[Record]() has no value in Oak's layout model: record Record has no layout: field held: the type int has no established placement", noted: true,
		},
		{
			name:   "the_same_field_without_the_declaration",
			source: "Other: type = i64\nRecord: type = struct { held: int, other: u32 }\nmain: (): i32 = 42\n",
			code:   CodeRecordLayout, line: "record Record has no layout: field held: the type int has no established placement",
		},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("row.oak", c.source).WithCodegenChecks().SemanticModel().Get()
			if err == nil {
				t.Fatalf("accepted:\n%s", c.source)
			}
			var refused *DiagnosticError
			if !errors.As(err, &refused) {
				t.Fatalf("refused otherwise than with diagnostics: %v", err)
			}
			var texts []string
			for _, d := range refused.Diagnostics {
				texts = append(texts, d.Code+": "+d.PlainText())
			}
			text := strings.Join(texts, "\n")
			if !strings.Contains(text, c.code) || !strings.Contains(text, c.line) {
				t.Errorf("refused otherwise than with %s and %q:\n%s", c.code, c.line, text)
			}
			if got := strings.Contains(text, note); got != c.noted {
				t.Errorf("the note that names the two types: present %v, want %v:\n%s", got, c.noted, text)
			}
		})
	}
}
