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
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// envModuleNamedOut names a file that takes one line for each row of
	// the module table: its name and columns, what the checker says of
	// the row's module and of its twin's, whether the C emitted for the
	// row is its twin's, and the class the test counts the row in.
	envModuleNamedOut = "OAK_MODULENAMED_OUT"
	// envModuleNamedKeep names a directory that takes each row's two
	// modules, <row>.named/ and <row>.twin/.
	envModuleNamedKeep = "OAK_MODULENAMED_KEEP"
)

// moduleNamedResult is what the front end and the C emitter make of one
// row of the module table and of its twin.
type moduleNamedResult struct {
	row builtinnamed.ModuleRow
	// named and twin are "ok", "refused: " and the first error of the
	// check, "build: " and the first error of a build's own stages, or
	// "internal: " and the compiler's own failure.
	named, twin string
	// emitted is "same" where the C emitted for the row is the C emitted
	// for its twin with the declaration's name replaced, "differs: " and
	// the first line that differs, and "-" where one of the two emits
	// none.
	emitted string
}

// moduleNamedWrite writes a module's files under dir.
func moduleNamedWrite(dir string, files map[string]string) error {
	for name, text := range files {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			return err
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			return err
		}
	}
	return nil
}

// moduleNamedProgram checks the module at dir as `oak vet` does and emits
// its C as a build does.
func moduleNamedProgram(dir string) (verdict, emitted string) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			verdict = "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			emitted = ""
			ice.Resume(outer)
		}
	}()
	clean := func(err error) string {
		return strings.ReplaceAll(firstErrorLine(err), dir+string(filepath.Separator), "")
	}
	if _, err := New().WithPackageDir(dir).WithCodegenChecks().SemanticModel().Get(); err != nil {
		return "refused: " + clean(err), ""
	}
	text, err := New().WithPackageDir(dir).WithCodegenChecks().EmitC().Get()
	if err != nil {
		return "build: " + clean(err), ""
	}
	return "ok", text
}

// moduleNamedCode is the code of a refusal and the file, line and column
// it is placed at, or the verdict as it is.
var moduleNamedCode = regexp.MustCompile(`OAK-[A-Z][0-9]+\]: (?:[^ :]+:)?[0-9]+:[0-9]+`)

// moduleNamedOwn matches a line of the emitted C that is the program's
// own: it names one of the row's declarations, in the root or in a
// package of the module.
var moduleNamedOwn = "Record|Carrier|Box|row|kept|take|give|same|inner|run|one|echo|main"

// moduleNamedLines is the program's own part of the emitted C, as the
// first table reads it (builtinNamedLines), begun at the first line that
// names a declaration of the row. own is the name of the row's
// declaration in this text.
func moduleNamedLines(text, own string, row builtinnamed.ModuleRow) (program []string) {
	started := false
	names := strings.Split(moduleNamedOwn, "|")
	mentions := func(line string) bool {
		for _, name := range names {
			if strings.Contains(line, "_"+name) && builtinNamedWord(line, name, "") != line {
				return true
			}
		}
		return false
	}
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
		if !started && (mentions(line) || strings.Contains(line, "_"+row.Spelling+";") || strings.Contains(line, "_"+row.Spelling+" {")) {
			started = true
		}
		if !started {
			continue
		}
		// A refinement's C name is a typedef of its base, and a value of
		// it is spelled by either: both are written as the base.
		if row.Kind == builtinnamed.Refinement {
			line = builtinNamedWord(line, "oak_"+row.Spelling, row.Base)
		}
		program = append(program, line)
	}
	return withoutTheRowsStopLine(program, row.Spelling)
}

// moduleNamedCompare reports whether the C emitted for a row is the C
// emitted for its twin, in which the declaration is named own.
func moduleNamedCompare(namedC, twinC, own string, row builtinnamed.ModuleRow) string {
	got := moduleNamedLines(namedC, row.Spelling, row)
	want := moduleNamedLines(twinC, own, row)
	if len(want) == 0 {
		return "differs: the twin's C has no line of the program's own"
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

func checkModuleNamedRow(row builtinnamed.ModuleRow, dir string) moduleNamedResult {
	result := moduleNamedResult{row: row, emitted: "-"}
	named, twin := filepath.Join(dir, row.Name+".named"), filepath.Join(dir, row.Name+".twin")
	if err := moduleNamedWrite(named, row.Named); err != nil {
		result.named = "internal: " + err.Error()
		return result
	}
	if err := moduleNamedWrite(twin, row.Twin); err != nil {
		result.twin = "internal: " + err.Error()
		return result
	}
	var namedC, twinC string
	result.named, namedC = moduleNamedProgram(named)
	result.twin, twinC = moduleNamedProgram(twin)
	if result.named == "ok" && result.twin == "ok" {
		result.emitted = moduleNamedCompare(namedC, twinC, builtinnamed.Own(row.Spelling), row)
	}
	return result
}

// moduleNamedGeneratedCall reports a row that is refused, where its twin
// is accepted, for text the compiler generates. The projection of a
// protocol writes its typed constants as calls of a type's name
// (`u32(n)`), and a call of a refinement's name is the refinement's
// construction (docs/spec/20-types.md section 12): in the root, beside a
// refinement declared under `u32`, the projection of any protocol is
// refused at the protocol's declaration, in a program that never wrote
// the call. That is generated text which a declaration of the program
// captures, and no reading of a name the program wrote; the table counts
// these rows and does not hold them to their twin. In a package that is
// not the root the declaration stands under an internal name, the
// generated call does not reach it, and the row is its twin.
func moduleNamedGeneratedCall(result moduleNamedResult) bool {
	row := result.row
	return row.Position == "protocol-data" && row.Kind == builtinnamed.Refinement && row.Spelling == "u32" &&
		result.twin == "ok" && strings.Contains(result.named, "OAK-T1101")
}

func checkModuleNamed(t *testing.T) []moduleNamedResult {
	t.Helper()
	rows := append(builtinnamed.ModuleRows(), builtinnamed.ModuleCycleRows()...)
	if os.Getenv(envBuiltinNamed) != "all" {
		var short []builtinnamed.ModuleRow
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
	dir := os.Getenv(envModuleNamedKeep)
	if dir == "" {
		dir = t.TempDir()
	} else if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	results := make([]moduleNamedResult, len(rows))
	next := make(chan int)
	var wait sync.WaitGroup
	for worker := 0; worker < jobs; worker++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for index := range next {
				results[index] = checkModuleNamedRow(rows[index], dir)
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

// TestAModuleReadsABuiltinsNameAsOneFileDoes holds the module table of
// library request D85 (internal/builtinnamed, ModuleRows): a type declared
// under the name of a builtin type, and a text that writes the name alone
// where a type stands, placed in a module five ways: in the root as one
// file, in the root beside a second package that writes the builtin, in a
// package that is not the root, and in a root that imports the name or
// opens its package.
//
// The name written alone where a type stands is the builtin type
// (docs/spec/20-types.md section 11.0c), and the test holds that it is in
// every placement: the row's module is refused where its twin's is, with
// the same code at the same line and column, and where both are accepted
// the C emitted for the row is its twin's but for the name. The twin is
// the same module with the declaration under a name of its own, which the
// text never writes; so a row that is its twin means the builtin.
//
// A row written for the declaration stores a value the declaration makes
// in a position that writes the builtin's name. It is refused in one
// file, where the position is the builtin, and the test holds that every
// placement refuses it as its twin, which makes the value by the
// declaration under a name of its own. In a package the position was the
// declaration, and such a text was accepted there.
//
// The rows of a protocol beside a refinement under `u32` in the root are
// counted and not held (moduleNamedGeneratedCall).
//
// A type is read through the forms that hold another type inside them,
// and the table has a position for each that a package can use: a
// function type, a record type written in place, the signature an import
// is sealed to, and the kind of a value parameter.
//
// Four spellings run by default. The whole table runs on request:
//
//	OAK_BUILTINNAMED=all go test ./compiler -run TestAModuleReadsABuiltinsNameAsOneFileDoes -count=1
func TestAModuleReadsABuiltinsNameAsOneFileDoes(t *testing.T) {
	// After the colon of a type parameter the checker asks its integer
	// kinds by their spelling and takes any other name for a requirement
	// the program declares, so the table has rows of that position under
	// the kinds alone, and its list of them is the checker's.
	for _, spelling := range builtinnamed.Spellings() {
		if builtinnamed.ValueParameterKind(spelling.Name) != typechecker.ConstParameterKind(spelling.Name) {
			t.Errorf("%s: the table says %v that it is the kind of a value parameter, and the checker %v", spelling.Name, builtinnamed.ValueParameterKind(spelling.Name), typechecker.ConstParameterKind(spelling.Name))
		}
	}
	results := checkModuleNamed(t)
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
			if found := moduleNamedCode.FindString(verdict); found != "" {
				return strings.Replace(found, "]:", " at", 1)
			}
			return verdict
		}
		switch {
		case strings.HasPrefix(result.named, "internal") || strings.HasPrefix(result.twin, "internal"):
			note("the compiler's own failure", name+": the compiler's own failure: "+result.named+" / "+result.twin)
		case result.named != "ok" && result.twin != "ok":
			if code(result.named) != code(result.twin) {
				note("refused otherwise than its twin", name+": refused with "+code(result.named)+", and its twin with "+code(result.twin))
			} else {
				note("refused as its twin", "")
			}
		case result.named != "ok" && moduleNamedGeneratedCall(result):
			// Counted, and no reading of a written name: see
			// moduleNamedGeneratedCall.
			note("refused for a generated call that the declaration captures", "")
		case result.named != "ok":
			note("refused where its twin is accepted", name+": "+result.named+", and its twin is accepted")
		case result.twin != "ok":
			note("accepted where its twin is refused", name+": accepted, and its twin is "+result.twin)
		case result.emitted != "same":
			note("emitted otherwise than its twin", name+": emitted otherwise than its twin: "+result.emitted)
		default:
			note("emitted as its twin", "")
		}
	}
	if out := os.Getenv(envModuleNamedOut); out != "" {
		var b strings.Builder
		for index, result := range results {
			row := result.row
			fmt.Fprintf(&b, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.Name, row.Placement, row.Kind, row.Spelling, row.Position, row.Form,
				result.named, result.twin, result.emitted, classes[index])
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
