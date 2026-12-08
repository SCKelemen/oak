package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/internal/builtinnamed"
	"github.com/SCKelemen/oak/internal/ice"
)

const (
	// envProtocolNamedOut names a file that takes one line for each row
	// of the protocol table: its name and columns, what the checker says
	// of the row and of its reading, whether the module, the
	// configuration and the emitted C of the row are its reading's, and
	// the first line of each that is not.
	envProtocolNamedOut = "OAK_PROTOCOLNAMED_OUT"
	// envProtocolNamedKeep names a directory that takes each row's two
	// programs, <row>.named.oak and <row>.reading.oak, and the module
	// and the configuration written for each.
	envProtocolNamedKeep = "OAK_PROTOCOLNAMED_KEEP"
)

// protocolNamedResult is what the front end, the C emitter and the
// model-checker projection make of one row of the protocol table and of
// its reading.
type protocolNamedResult struct {
	row builtinnamed.ProtocolRow
	// named and reading are "ok", "refused: " and the first error of the
	// check, "build: " and the first error of a build's own stages, or
	// "internal: " and the compiler's own failure.
	named, reading string
	// module, config and emitted are "same" where the row's text is its
	// reading's with the declaration's name replaced, "differs: " and
	// the first line that differs, "fails: " and the projection's error
	// where it writes no module for the row and one for its reading (and
	// "fails alike" where for neither), and "-" where one of the two
	// programs has none to compare.
	module, config, emitted string
}

// protocolNamedTexts is the module and the configuration `oak protocol
// --tla` writes for source, as the command makes them: from the parsed
// program, without checking it (internal/protocolcmd).
func protocolNamedTexts(source string) (module, config, failure string) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			module, config = "", ""
			failure = "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			ice.Resume(outer)
		}
	}()
	tree, err := New().WithSource("row.oak", source).Parse().Get()
	if err != nil {
		return "", "", "parse: " + firstErrorLine(err)
	}
	for _, decl := range Protocols(tree) {
		if decl.Name.Value != builtinnamed.ProtocolName {
			continue
		}
		theorems := InvariantTheorems(tree.Root, decl)
		decls := ProtocolDeclarationsOf(tree.Root)
		module, err := ProtocolTLADeclared(decl, "row.oak", decls, theorems)
		if err != nil {
			return "", "", strings.Join(strings.Fields(err.Error()), " ")
		}
		return module, ProtocolTLCConfigDeclared(decl, decls, theorems), ""
	}
	return "", "", "the row declares no protocol " + builtinnamed.ProtocolName
}

// protocolNamedSame compares a text written for a row with the text
// written for its reading, in which the declaration is named own: line
// for line, with own written as the spelling.
func protocolNamedSame(named, reading, own, spelling string) string {
	got := strings.Split(named, "\n")
	want := strings.Split(reading, "\n")
	for i := 0; i < len(want) || i < len(got); i++ {
		var w, g string
		if i < len(want) {
			w = builtinNamedWord(want[i], own, spelling)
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

func checkProtocolNamedRow(row builtinnamed.ProtocolRow, keep string) protocolNamedResult {
	result := protocolNamedResult{row: row, module: "-", config: "-", emitted: "-"}
	own := builtinnamed.Own(row.Spelling)
	var namedC, readingC string
	result.named, namedC = builtinNamedProgram(row.Named)
	result.reading, readingC = builtinNamedProgram(row.Reading)
	if result.named == "ok" && result.reading == "ok" {
		// The comparison of the emitted C is the first table's
		// (builtinNamedCompare), which reads these three columns of a row.
		result.emitted = builtinNamedCompare(namedC, readingC, own, builtinnamed.Row{Spelling: row.Spelling, Kind: row.Kind, Base: row.Base})
	}
	namedModule, namedConfig, namedFailure := protocolNamedTexts(row.Named)
	readingModule, readingConfig, readingFailure := protocolNamedTexts(row.Reading)
	if keep != "" {
		for suffix, text := range map[string]string{
			".named.oak": row.Named, ".reading.oak": row.Reading,
			".named.tla": namedModule + namedFailure, ".reading.tla": readingModule + readingFailure,
			".named.cfg": namedConfig, ".reading.cfg": readingConfig,
		} {
			_ = os.WriteFile(filepath.Join(keep, row.Name+suffix), []byte(text), 0o644)
		}
	}
	switch {
	case namedFailure != "" && readingFailure != "":
		result.module, result.config = "fails alike", "fails alike"
		if builtinNamedWord(readingFailure, own, row.Spelling) != namedFailure {
			result.module = "fails otherwise: " + namedFailure + " <> " + readingFailure
		}
	case namedFailure != "":
		result.module, result.config = "fails: "+namedFailure, "-"
	case readingFailure != "":
		result.module, result.config = "written where the reading's fails: "+readingFailure, "-"
	default:
		result.module = protocolNamedSame(namedModule, readingModule, own, row.Spelling)
		result.config = protocolNamedSame(namedConfig, readingConfig, own, row.Spelling)
	}
	return result
}

// protocolNamedCaptured reports a row that is refused, where its reading
// is accepted, for a call the projection itself writes. The projection of
// a protocol is Oak that the compiler generates and the checker then
// types, and it writes its typed constants as calls of a type's name:
// `u32(n)` in every projection (compiler/protocols.go), `u8(0)` in the
// static projection's handle (compiler/protocol_static.go), and in the
// typed-command derive `u32(n)` and the carrier's own name
// (compiler/derive_testing.go). A call of a refinement's name is the
// refinement's construction (docs/spec/20-types.md section 12), so beside
// `u32: type = u8 where value > 5` the projection's `u32(4294967295)` is
// refused as a literal that does not fit a byte (OAK-T1501), at the
// protocol's declaration, in a program that never wrote the call. Any
// protocol beside a refinement under `u32` is refused so.
//
// That is no reader of a written type and this change does not repair it:
// it is generated text that a declaration of the program captures (road
// map decision Q74). The calls the projection writes of a builtin
// function (`assert`, `len`, and the derive's `test_range`, `test_bool`,
// `test_u32`, `u8_trunc_u32`, `u16_trunc_u32`) are not captured by a
// function the program declares under the name: beside one named `assert`
// the generated assertion still traps.
func protocolNamedCaptured(result protocolNamedResult) bool {
	return result.row.Kind == builtinnamed.Refinement && result.row.Spelling == "u32" &&
		result.reading == "ok" && strings.Contains(result.named, "OAK-T1501") && strings.Contains(result.named, "4294967295")
}

func checkProtocolNamed(t *testing.T) []protocolNamedResult {
	t.Helper()
	rows := builtinnamed.ProtocolRows()
	if os.Getenv(envBuiltinNamed) != "all" {
		var short []builtinnamed.ProtocolRow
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
	keep := os.Getenv(envProtocolNamedKeep)
	if keep != "" {
		if err := os.MkdirAll(keep, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	results := make([]protocolNamedResult, len(rows))
	next := make(chan int)
	var wait sync.WaitGroup
	for worker := 0; worker < jobs; worker++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for index := range next {
				results[index] = checkProtocolNamedRow(rows[index], keep)
			}
		}()
	}
	for index := range rows {
		next <- index
	}
	close(next)
	wait.Wait()
	if out := os.Getenv(envProtocolNamedOut); out != "" {
		var b strings.Builder
		for _, result := range results {
			row := result.row
			fmt.Fprintf(&b, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.Name, row.Kind, row.Spelling, row.Position,
				result.named, result.reading, result.module, result.config, result.emitted)
		}
		if err := os.WriteFile(out, []byte(b.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return results
}

// TestAProtocolsModuleTakesAPayloadsTypeAsWritten holds the program the
// class was found with (requests note, D75). The step's payload is
// annotated `u8`, and the program declares a refinement under that name.
// The built machine takes every u8: it reaches the level 3, and `oak
// prove` refutes the theorem (the corpus case
// d75-payload-annotated-u8-beside-a-refinement-named-u8). The module said
// otherwise: it gave the payload the refinement's set, `To == {value \in
// -128..127 : (value > 5)}`, listed the invariant and assigned no
// constant, so that in it the level is 9 or above 5 and the invariant
// holds. The payload's domain is the builtin's: a constant the
// configuration assigns, as it is without the declaration. The same for
// the field of a record payload.
func TestAProtocolsModuleTakesAPayloadsTypeAsWritten(t *testing.T) {
	const scalar = `u8: type = i8 where value > 5
Gate: protocol = {
  data { level: u16 }
  init { level: u16(9) }
  initial Idle
  set(to: u8): Idle -> Idle then { data.level = u16(to) }
}
level_stays_high: invariant (s: GateState, d: GateData) { d.level > u16(5) }
main: (): i32 = 42
`
	const record = `u8: type = u16 where value > 5
Reading: type = struct { held: u8, other: u16 }
Gate: protocol = {
  data { level: u16 }
  init { level: u16(9) }
  initial Idle
  load(from: Reading): Idle -> Idle then { data.level = u16(from.held) }
}
main: (): i32 = 42
`
	for _, c := range []struct {
		name, source string
		module       []string
		config       []string
		never        []string
	}{
		{"a payload", scalar,
			[]string{"CONSTANTS To", "(\\E to \\in To : Set(to))", "Invariant_level_stays_high =="},
			[]string{"INVARIANT Invariant_level_stays_high", "To = {0, 1, 2, 3}"},
			[]string{"To == {value", "-128..127"}},
		{"a field of a record payload", record,
			[]string{"CONSTANTS FromHeld, FromOther", "From == [held: FromHeld, other: FromOther]"},
			[]string{"FromHeld = {0, 1, 2, 3}", "FromOther = {0, 1, 2, 3}"},
			[]string{"FromHeld == {value", "0..65535 :"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			module, config, failure := protocolNamedTexts(c.source)
			if failure != "" {
				t.Fatalf("no module: %s", failure)
			}
			for _, want := range c.module {
				if !strings.Contains(module, want) {
					t.Errorf("the module lacks %q:\n%s", want, module)
				}
			}
			for _, want := range c.config {
				if !strings.Contains(config, want) {
					t.Errorf("the configuration lacks %q:\n%s", want, config)
				}
			}
			for _, never := range c.never {
				if strings.Contains(module, never) {
					t.Errorf("the module has %q, the set of the refinement declared under the payload's builtin name:\n%s", never, module)
				}
			}
		})
	}
}

// TestAProtocolReadsABuiltinsNameOnceInEveryForm holds the protocol table
// of library request D75 (internal/builtinnamed, ProtocolRows): a type
// declared under the name of a builtin type, beside a protocol that writes
// the name as the type of a step's payload, of a record payload's field
// and of its data.
//
// A protocol is read in several forms: the checker and the lanes read its
// projection into Oak, and `oak protocol --tla` writes a module and a
// configuration for a model checker. Where a type is written the name is
// the builtin type for the checker (docs/spec/20-types.md section 11.0c),
// and the test holds that it is for each form: a row is refused where its
// reading is refused, with the same code at the same line and column; the
// module and the configuration written for it are those written for its
// reading, in which the declaration has a name of its own; and so is the
// C emitted for it. No model checker runs: the texts are compared.
//
// Four spellings run by default. The whole table runs on request:
//
//	OAK_BUILTINNAMED=all go test ./compiler -run TestAProtocolReadsABuiltinsNameOnceInEveryForm -count=1
func TestAProtocolReadsABuiltinsNameOnceInEveryForm(t *testing.T) {
	results := checkProtocolNamed(t)
	counts := map[string]int{}
	var wrong []string
	note := func(kind, line string) {
		counts[kind]++
		if line != "" {
			wrong = append(wrong, line)
		}
	}
	for _, result := range results {
		name := result.row.Name
		code := func(verdict string) string {
			if found := builtinNamedCode.FindString(verdict); found != "" {
				return strings.Replace(found, "]:", " at", 1)
			}
			return verdict
		}
		switch {
		case strings.HasPrefix(result.named, "internal") || strings.HasPrefix(result.reading, "internal"):
			note("the compiler's own failure", name+": the compiler's own failure: "+result.named+" / "+result.reading)
		case result.named != "ok" && result.reading != "ok":
			if code(result.named) != code(result.reading) {
				note("refused otherwise than its reading", name+": refused with "+code(result.named)+", and its reading with "+code(result.reading))
			} else {
				note("refused as its reading", "")
			}
		case result.named != "ok" && protocolNamedCaptured(result):
			// Counted, and no fault of a reader of a written type: see
			// protocolNamedCaptured.
			note("refused for a generated call that the declaration captures", "")
		case result.named != "ok":
			note("refused where its reading is accepted", name+": "+result.named+", and its reading is accepted")
		case result.reading != "ok":
			note("accepted where its reading is refused", name+": accepted, and its reading is "+result.reading)
		case result.emitted != "same":
			note("emitted otherwise than its reading", name+": emitted otherwise than its reading: "+result.emitted)
		default:
			note("emitted as its reading", "")
		}
		switch {
		case result.module == "same" && result.config == "same":
			note("module and configuration as its reading's", "")
		case result.module == "fails alike":
			note("no module for it or for its reading", "")
		case result.module != "same":
			note("module otherwise than its reading's", name+": the module is not its reading's: "+result.module)
		default:
			note("configuration otherwise than its reading's", name+": the configuration is not its reading's: "+result.config)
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
