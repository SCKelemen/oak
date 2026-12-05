package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/internal/builtinnamed"
)

const (
	// envDeriveNamedOut names a file that takes one line for each row of
	// the derive table: its name and columns, what the checker says of
	// the row and of its reading, whether the C emitted for the row is
	// its reading's, and the class the test counts the row in.
	envDeriveNamedOut = "OAK_DERIVENAMED_OUT"
	// envDeriveNamedKeep names a directory that takes each row's two
	// programs, <row>.named.oak and <row>.reading.oak.
	envDeriveNamedKeep = "OAK_DERIVENAMED_KEEP"
)

// deriveNamedResult is what the front end and the C emitter make of one
// row of the derive table and of its reading.
type deriveNamedResult struct {
	row builtinnamed.DeriveRow
	// named and reading are "ok", "refused: " and the first error of the
	// check, "build: " and the first error of a build's own stages, or
	// "internal: " and the compiler's own failure.
	named, reading string
	// emitted is "same" where the C emitted for the row is the C emitted
	// for its reading with the declaration's name replaced, "differs: "
	// and the first line that differs, and "-" where one of the two
	// emits none.
	emitted string
}

// deriveNamedOwn matches a line of the emitted C that is the program's
// own: it names one of the row's declarations or a function the derive
// wrote. The lines before the first of them are the support code every
// program is emitted with.
var deriveNamedOwn = regexp.MustCompile(`oak_(id_)?(Rec|Shape|Box\w*|Ordering|same|hash|cmp|show|clean|told_apart|spread|ordered|checked|main)\b|oak___derive_`)

// deriveNamedLines is the program's own part of the emitted C, as the
// first table reads it (builtinNamedLines), begun at the first line that
// names a declaration of a derive row.
func deriveNamedLines(text, own string, row builtinnamed.DeriveRow) (program []string) {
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
		if !started && (deriveNamedOwn.MatchString(line) || builtinNamedDeclared(line, row.Spelling)) {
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

// deriveNamedCompare reports whether the C emitted for a row is the C
// emitted for its reading, in which the declaration is named own: the
// program's own lines are the same, line for line.
func deriveNamedCompare(namedC, readingC, own string, row builtinnamed.DeriveRow) string {
	got := deriveNamedLines(namedC, row.Spelling, row)
	want := deriveNamedLines(readingC, own, row)
	if len(want) == 0 {
		return "differs: the reading's C has no line of the program's own"
	}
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

func checkDeriveNamedRow(row builtinnamed.DeriveRow) deriveNamedResult {
	result := deriveNamedResult{row: row, emitted: "-"}
	var namedC, readingC string
	result.named, namedC = builtinNamedProgram(row.Named)
	result.reading, readingC = builtinNamedProgram(row.Reading)
	if result.named == "ok" && result.reading == "ok" {
		result.emitted = deriveNamedCompare(namedC, readingC, builtinnamed.Own(row.Spelling), row)
	}
	return result
}

// deriveNamedWritesACallOf reports a row whose derived function holds a
// call of the row's own spelling, written by the derive. A derive writes
// its typed constants and its widenings as calls of a type's name: the
// word a member is hashed as and the salt of a variant are `u64(...)`,
// the zero a reserved field is compared with is a call of the field's
// type (`u8(0)`), and a formatter widens a member to `u64(...)` or
// `i64(...)` and writes its punctuation as `u32(...)`. A call of a
// refinement's name is the refinement's construction
// (docs/spec/20-types.md section 12), so beside a refinement under that
// spelling the generated call is the construction, in a program that
// never wrote it: the hash and the formatter are refused in the generated
// text, and the check of a reserved field traps on the zero it is
// compared with, which `where value > 5` leaves out.
//
// That is generated text that a declaration of the program captures and
// no look-up of a written type, and this change does not repair it (road
// map decision Q74). The test counts these rows by what they are and
// does not hold them to their reading.
func deriveNamedWritesACallOf(row builtinnamed.DeriveRow) bool {
	if row.Kind != builtinnamed.Refinement {
		return false
	}
	switch row.Derive {
	case "hash":
		return row.Spelling == "u64" && row.Position != "request"
	case "format":
		return row.Spelling == "u64" || row.Spelling == "i64" || row.Spelling == "u32"
	case "reserved_zero":
		return row.Position == "reserved-member" && row.Spelling != "Bool"
	}
	return false
}

// deriveNamedInTheLibrary reports a formatter beside a refinement that is
// not its reading in the text of the library. A formatter is written over
// the standard library's text builder, so the row imports the library,
// and the library is Oak that the program's declarations stand beside. A
// refinement under a builtin's name takes the calls of that name in the
// library's text, and the import is refused before the derive is read
// (`u8`, `u16`, `u32`, `i32`: requests note, D70; road map decision Q74).
// Where the library never calls the name, the expansion of its helpers
// holds an argument of the name in a temporary where the reading
// substitutes it (`Bool`), so the C of the library's functions is not the
// reading's line for line. In neither is the difference the derive's. The
// test counts these rows and does not hold them to their reading in
// process; the formatters beside the other kinds of declaration, and the
// other derives beside a refinement, are held.
func deriveNamedInTheLibrary(result deriveNamedResult) bool {
	if result.row.Derive != "format" || result.row.Kind != builtinnamed.Refinement {
		return false
	}
	if result.named != "ok" {
		return strings.Contains(result.named, "<stdlib>")
	}
	return result.reading == "ok"
}

func checkDeriveNamed(t *testing.T) []deriveNamedResult {
	t.Helper()
	rows := builtinnamed.DeriveRows()
	if os.Getenv(envBuiltinNamed) != "all" {
		var short []builtinnamed.DeriveRow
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
	if keep := os.Getenv(envDeriveNamedKeep); keep != "" {
		if err := os.MkdirAll(keep, 0o755); err != nil {
			t.Fatal(err)
		}
		for _, row := range rows {
			for suffix, text := range map[string]string{".named.oak": row.Named, ".reading.oak": row.Reading} {
				if err := os.WriteFile(filepath.Join(keep, row.Name+suffix), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
		}
	}
	results := make([]deriveNamedResult, len(rows))
	next := make(chan int)
	var wait sync.WaitGroup
	for worker := 0; worker < jobs; worker++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for index := range next {
				results[index] = checkDeriveNamedRow(rows[index])
			}
		}()
	}
	for index := range rows {
		next <- index
	}
	close(next)
	wait.Wait()
	return results
}

// TestADeriveReadsABuiltinsNameAsChecked holds the derive table of
// library request D80 (internal/builtinnamed, DeriveRows): a type
// declared under the name of a builtin type, beside a derived function
// whose request writes the name as the type it is derived for, as the
// member of a record, as the payload of a variant, and as the argument of
// an instance.
//
// The name written alone where a type stands is the builtin type for the
// checker (docs/spec/20-types.md section 11.0c), and the test holds that
// it is for the derive: a row is refused where its reading is refused,
// with the same code at the same line and column, and a row that is
// accepted is emitted as its reading is, but for the name. So a builtin
// that no derive has a rule for is refused beside the declaration as it
// is without it (OAK-M0203), and one that a derive compares, hashes,
// orders or renders is compared, hashed, ordered and rendered as the
// builtin.
//
// Two kinds of row are counted where they are not their reading, and not
// held to it, each for text that the derive's look-ups do not own: a
// derived function that holds a call of the row's spelling beside a
// refinement under it (deriveNamedWritesACallOf), and a formatter beside
// a refinement, which imports the library (deriveNamedInTheLibrary).
//
// Four spellings run by default. The whole table runs on request:
//
//	OAK_BUILTINNAMED=all go test ./compiler -run TestADeriveReadsABuiltinsNameAsChecked -count=1
func TestADeriveReadsABuiltinsNameAsChecked(t *testing.T) {
	results := checkDeriveNamed(t)
	counts := map[string]int{}
	classes := make([]string, len(results))
	var wrong []string
	for index, result := range results {
		name := result.row.Name
		note := func(kind, line string) {
			counts[kind]++
			classes[index] = kind
			if line != "" {
				wrong = append(wrong, line)
			}
		}
		code := func(verdict string) string {
			if found := builtinNamedCode.FindString(verdict); found != "" {
				return strings.Replace(found, "]:", " at", 1)
			}
			return verdict
		}
		asReading := result.named != "ok" && result.reading != "ok" && code(result.named) == code(result.reading)
		switch {
		case strings.HasPrefix(result.named, "internal") || strings.HasPrefix(result.reading, "internal"):
			note("the compiler's own failure", name+": the compiler's own failure: "+result.named+" / "+result.reading)
		case asReading:
			note("refused as its reading", "")
		case result.named == "ok" && result.reading == "ok" && result.emitted == "same":
			note("emitted as its reading", "")
		case deriveNamedInTheLibrary(result):
			note("a formatter beside a refinement, not its reading in the library's text", "")
		case deriveNamedWritesACallOf(result.row):
			note("a generated call of the name, which the declaration captures", "")
		case result.named != "ok" && result.reading != "ok":
			note("refused otherwise than its reading", name+": refused with "+code(result.named)+", and its reading with "+code(result.reading))
		case result.named != "ok":
			note("refused where its reading is accepted", name+": "+result.named+", and its reading is accepted")
		case result.reading != "ok":
			note("accepted where its reading is refused", name+": accepted, and its reading is "+result.reading)
		default:
			note("emitted otherwise than its reading", name+": emitted otherwise than its reading: "+result.emitted)
		}
	}
	if out := os.Getenv(envDeriveNamedOut); out != "" {
		var b strings.Builder
		for index, result := range results {
			row := result.row
			fmt.Fprintf(&b, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.Name, row.Kind, row.Spelling, row.Derive, row.Position,
				result.named, result.reading, result.emitted, classes[index])
		}
		if err := os.WriteFile(out, []byte(b.String()), 0o644); err != nil {
			t.Fatal(err)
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
