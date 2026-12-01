package diagnostic

import (
	"fmt"
	"go/ast"
	"go/parser"
	gotoken "go/token"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// The diagnostic code registry (docs/spec/15-diagnostics.md sections 2.1
// and 2.2).
//
// A code is part of the compiler's interface: `admit` in oak.mod names one,
// tests and editors match on one, and the specification documents each.
// Three codes had two meanings (v1 review 2026-11, diagnostics finding 6),
// because the codes were listed nowhere: each package defines its own, and
// two changes that each took "the next free code" merged without a textual
// conflict. The registry is one table in the specification. This test reads
// the table and the Go source of every package of the module, and holds the
// two to each other. It parses the packages (go/parser) and imports none,
// so it sees every package's codes without an import cycle.

// registryChapter is the chapter that holds the family table and the code
// table, relative to the module root.
const registryChapter = "docs/spec/15-diagnostics.md"

var (
	// codeShape is what a code is: `OAK-`, the family letter, two digits
	// for the block and two for the number in the block.
	codeShape = regexp.MustCompile(`^OAK-([A-Z])([0-9]{2})([0-9]{2})$`)
	// codeText finds whatever is written like a code inside a Go string,
	// the letterless `OAK-0000` included, so that one cannot come back.
	codeText = regexp.MustCompile(`OAK-[A-Z]?[0-9]{4}`)
	// codeLike is a whole Go string that can only be meant as a code:
	// `OAK-` and nothing but letters and digits. `OAK-LSP` was one.
	codeLike = regexp.MustCompile(`^OAK-[A-Za-z0-9]*$`)
	// codeInProse finds the codes a document names.
	codeInProse = regexp.MustCompile(`OAK-[A-Z][0-9]{4}`)
	// carrier is the constant column of a row: `package.Constant`.
	carrier = regexp.MustCompile(`^[a-z][a-z0-9]*\.Code[A-Za-z0-9]+$`)
	// chapterFile is a chapter of the specification named in a row.
	chapterFile = regexp.MustCompile("`([0-9]+[a-z0-9-]*\\.md)`")
)

// A row that holds its number without a constant: a code that the
// specification plans or that work in review has taken, and a code the
// compiler no longer prints, whose number is not given out again.
const (
	rowReserved = "reserved"
	rowRetired  = "retired"
)

// fallbackPrinters lists, for the fallback of each family (`0000`), the
// packages whose diagnostics print it, with the reason they have no code of
// their own yet. A diagnostic built without a code takes the fallback of
// its source's family; a package that is not listed here gives every
// diagnostic a code (section 2.2, item 6).
var fallbackPrinters = map[string]map[string]string{
	"OAK-P0000": {
		"parser": "syntax errors from parser sites that have no specific code yet; section 2 names the fallback and its position rule",
	},
	"OAK-T0000": {
		"typechecker": "type errors raised through addError, which have no specific code yet",
	},
	"OAK-B0000": {
		"borrowchecker": "borrow checks that have no specific code yet: the lexical checks reported through addError and the reportBorrow sites that pass the fallback",
	},
	"OAK-C0000": {
		"compiler":   "the reports of the assembler stitcher and of the native backend (the sources asm and native): seam findings, verdicts and remarks that 94-assembler.md does not number",
		"playground": "a refusal of the playground service that carries no diagnostic of the compiler",
		"server":     "the language server's diagnostic for an analysis that failed without a diagnostic of its own, such as a dependency it cannot load",
	},
}

// documents are the files, besides the Go source, that name codes and are
// held to the registry: the specification, the book, the checklists and the
// library's notes. The dated notes under docs/notes record what a code was
// on their day and are not held.
var documents = []string{"docs/spec/*.md", "docs/checklists/*.md", "docs/*.md", "book/*.md", "book/*/*.md", "stdlib/*.md"}

// corpora are the test programs that name the code they are refused with:
// in the file name (the diagnostic corpus) or in the text (the regression
// corpus, `// frontend: reject OAK-T0601`).
var corpora = []string{"compiler/testdata/diagnostics/*.oak", "regressions/cases/*/*.oak"}

// TestCodeRegistry holds the tree to the registry.
func TestCodeRegistry(t *testing.T) {
	problems, err := registryProblems("..", fallbackPrinters)
	if err != nil {
		t.Fatal(err)
	}
	for _, problem := range problems {
		t.Error(problem)
	}
}

// TestCodeRegistryRefuses holds the registry test to what the chapter says
// it refuses (section 2.1). Each case is a small tree with one defect: the
// tree without the defect has no problem, and the tree with it has the one
// named.
func TestCodeRegistryRefuses(t *testing.T) {
	const families = "| Prefix | Category |\n| --- | --- |\n| `P` | parsing |\n| `T` | types |\n| `B` | borrowing |\n| `E` | effects |\n| `R` | representation |\n| `S` | source |\n| `C` | compiler |\n| `I` | internal |\n\n"
	fallbacks := []string{
		"| `OAK-B0000` | `diagnostic.CodeBorrowGeneric` | Fallback. | §2 |",
		"| `OAK-C0000` | `diagnostic.CodeCompilerGeneric` | Fallback. | §2 |",
		"| `OAK-E0000` | `diagnostic.CodeEffectGeneric` | Fallback. | §2 |",
		"| `OAK-I0000` | `diagnostic.CodeInternalGeneric` | Fallback. | §2 |",
		"| `OAK-P0000` | `diagnostic.CodeParserGeneric` | Fallback. | §2 |",
		"| `OAK-R0000` | `diagnostic.CodeReprGeneric` | Fallback. | §2 |",
		"| `OAK-S0000` | `diagnostic.CodeSourceGeneric` | Fallback. | §2 |",
		"| `OAK-T0000` | `diagnostic.CodeTypeGeneric` | Fallback. | §2 |",
	}
	const (
		mismatch = "| `OAK-T1101` | `typechecker.CodeTypeMismatch` | A value's type is not the one its position requires. | `20-types.md` §1 |"
		notBool  = "| `OAK-T1102` | `typechecker.CodeConditionNotBool` | A condition is not Bool. | `20-types.md` §1 |"
	)
	chapter := func(rows ...string) string {
		all := append(append([]string{}, fallbacks...), rows...)
		return "# Diagnostics\n\n" + families + "| Code | Constant | Meaning | Chapter |\n| --- | --- | --- | --- |\n" + strings.Join(all, "\n") + "\n"
	}
	const report = "package typechecker\n\nimport (\n\t\"example.com/tree/diagnostic\"\n\t\"example.com/tree/lsp\"\n)\n\n"
	base := func() map[string]string {
		return map[string]string{
			"go.mod":                      "module example.com/tree\n",
			"docs/spec/15-diagnostics.md": chapter(mismatch, notBool),
			"docs/spec/20-types.md":       "# Types\n\nA mismatch is `OAK-T1101`.\n",
			"diagnostic/codes.go":         "package diagnostic\n\ntype Code string\n\nconst (\n\tCodeParserGeneric Code = \"OAK-P0000\"\n\tCodeTypeGeneric Code = \"OAK-T0000\"\n\tCodeBorrowGeneric Code = \"OAK-B0000\"\n\tCodeEffectGeneric Code = \"OAK-E0000\"\n\tCodeReprGeneric Code = \"OAK-R0000\"\n\tCodeSourceGeneric Code = \"OAK-S0000\"\n\tCodeCompilerGeneric Code = \"OAK-C0000\"\n\tCodeInternalGeneric Code = \"OAK-I0000\"\n)\n",
			"typechecker/codes.go":        "package typechecker\n\nconst (\n\tCodeTypeMismatch = \"OAK-T1101\"\n\tCodeConditionNotBool = \"OAK-T1102\"\n)\n",
			"typechecker/check.go":        report + "func mismatch() *diagnostic.Diagnostic {\n\treturn diagnostic.NewDiagnosticWithCode(lsp.Range{}, \"typechecker\", CodeTypeMismatch, \"expected u8\")\n}\n",
			"compiler/testdata/diagnostics/mismatch.error.typecheck.OAK-T1101.oak": "main: (): i32 = true\n",
			"regressions/cases/types/f01-mismatch.oak":                             "// frontend: reject OAK-T1101\nmain: (): i32 = true\n",
		}
	}
	noPrinters := map[string]map[string]string{}

	cases := []struct {
		name     string
		change   func(files map[string]string)
		printers map[string]map[string]string
		want     string // a part of the one problem; "" for a tree that holds
	}{
		{name: "the tree as it is", change: func(map[string]string) {}},
		{
			name: "a code with two constants",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = "package typechecker\n\nconst CodeAssignment = \"OAK-T1101\"\n"
			},
			want: "OAK-T1101 is defined 2 times: typechecker.CodeTypeMismatch (typechecker/codes.go:4), typechecker.CodeAssignment (typechecker/more.go:3)",
		},
		{
			name: "a code that two packages spell",
			change: func(files map[string]string) {
				files["borrowchecker/codes.go"] = "package borrowchecker\n\nimport \"example.com/tree/diagnostic\"\n\nconst CodeBorrowGeneric diagnostic.Code = \"OAK-B0000\"\n"
			},
			printers: map[string]map[string]string{"OAK-B0000": {"borrowchecker": "borrow checks that have no code yet"}},
			want:     "OAK-B0000 is defined 2 times",
		},
		{
			name: "a code that another package refers to",
			change: func(files map[string]string) {
				files["borrowchecker/codes.go"] = "package borrowchecker\n\nimport \"example.com/tree/typechecker\"\n\nconst CodeTypeMismatch = typechecker.CodeTypeMismatch\n"
			},
		},
		{
			name: "a constant without a row",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = "package typechecker\n\nconst CodeOperandTypes = \"OAK-T1103\"\n"
			},
			want: "typechecker/more.go:3: typechecker.CodeOperandTypes = OAK-T1103 has no row in the registry",
		},
		{
			name: "a row without a constant",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, notBool, "| `OAK-T1103` | `typechecker.CodeOperandTypes` | Operands outside the domain. | §2 |")
			},
			want: "no constant carries OAK-T1103 (the row names typechecker.CodeOperandTypes)",
		},
		{
			name: "a row that names another constant",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, strings.Replace(notBool, "CodeConditionNotBool", "CodeCondition", 1))
			},
			want: "OAK-T1102 is carried by typechecker.CodeConditionNotBool, and the registry row on line 25 names typechecker.CodeCondition",
		},
		{
			name: "a code with two rows",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, notBool, strings.Replace(notBool, "A condition is not Bool.", "Truthiness.", 1))
			},
			want: "OAK-T1102 has two rows",
		},
		{
			name: "rows out of order",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(notBool, mismatch)
			},
			want: "OAK-T1101 follows OAK-T1102",
		},
		{
			name: "a number that is not the next of its block",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, notBool, "| `OAK-T1104` | `typechecker.CodeOperandTypes` | Operands outside the domain. | §2 |")
				files["typechecker/more.go"] = "package typechecker\n\nconst CodeOperandTypes = \"OAK-T1104\"\n"
			},
			want: "block OAK-T11xx has OAK-T1104 and not OAK-T1103",
		},
		{
			name: "the next number after a reserved row",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, notBool,
					"| `OAK-T1103` | `reserved` | Taken by a change in review. | §2 |",
					"| `OAK-T1104` | `typechecker.CodeOperandTypes` | Operands outside the domain. | §2 |")
				files["typechecker/more.go"] = "package typechecker\n\nconst CodeOperandTypes = \"OAK-T1104\"\n"
			},
		},
		{
			name: "a constant for a reserved row",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, notBool, "| `OAK-T1103` | `reserved` | Taken by a change in review. | §2 |")
				files["typechecker/more.go"] = "package typechecker\n\nconst CodeOperandTypes = \"OAK-T1103\"\n"
			},
			want: "typechecker.CodeOperandTypes = OAK-T1103, and the registry row on line 26 says reserved",
		},
		{
			name: "a code of a family that is not declared",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, notBool, "| `OAK-X0101` | `typechecker.CodeExtension` | An extension. | §2 |")
				files["typechecker/more.go"] = "package typechecker\n\nconst CodeExtension = \"OAK-X0101\"\n"
			},
			want: "OAK-X0101 is of family X, which the family table of section 2 does not declare",
		},
		{
			name: "a number that ends in 00 outside the fallback",
			change: func(files map[string]string) {
				files[registryChapter] = chapter("| `OAK-T1100` | `typechecker.CodeValues` | Values against types. | §2 |", mismatch, notBool)
				files["typechecker/more.go"] = "package typechecker\n\nconst CodeValues = \"OAK-T1100\"\n"
			},
			want: "OAK-T1100 ends in 00",
		},
		{
			name: "a constant without a family letter",
			change: func(files map[string]string) {
				files["diagnostic/more.go"] = "package diagnostic\n\nconst CodeUnknown Code = \"OAK-0000\"\n"
			},
			want: "diagnostic/more.go:3: diagnostic.CodeUnknown is \"OAK-0000\", which is not a code",
		},
		{
			name: "a whole string that is written like a code and is not one",
			change: func(files map[string]string) {
				files["server/failure.go"] = "package server\n\nimport \"example.com/tree/diagnostic\"\n\nfunc failure() *diagnostic.Diagnostic {\n\treturn &diagnostic.Diagnostic{Code: \"OAK-LSP\"}\n}\n"
			},
			want: "server/failure.go:6: the string \"OAK-LSP\" is not a code",
		},
		{
			name: "a code that only a message spells",
			change: func(files map[string]string) {
				files["typechecker/scalable.go"] = "package typechecker\n\nfunc report(add func(string)) {\n\tadd(\"OAK-S0401: scalable vectors are block-local\")\n}\n"
			},
			want: "typechecker/scalable.go:4: a string names OAK-S0401, which the registry does not list",
		},
		{
			name: "a code passed as a string that is not one",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = report + "func other() *diagnostic.Diagnostic {\n\treturn diagnostic.NewDiagnosticWithCode(lsp.Range{}, \"typechecker\", \"T1101\", \"expected u8\")\n}\n"
			},
			want: "typechecker/more.go:9: the string \"T1101\" is not a code",
		},
		{
			name: "a document that names a code the registry lacks",
			change: func(files map[string]string) {
				files["docs/spec/20-types.md"] += "\nA condition that is not `Bool` is `OAK-T1120`.\n"
			},
			want: "docs/spec/20-types.md names OAK-T1120, which the registry does not list",
		},
		{
			name: "a document that names a code the specification plans",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, notBool, "| `OAK-T1103` | `reserved` | Planned. | `20-types.md` §2 |")
				files["docs/spec/20-types.md"] += "\nThe rule is planned as `OAK-T1103`.\n"
			},
		},
		{
			name: "a corpus case named for a code the compiler does not print",
			change: func(files map[string]string) {
				files["compiler/testdata/diagnostics/operands.error.typecheck.OAK-T1103.oak"] = "main: (): i32 = 1 + true\n"
			},
			want: "compiler/testdata/diagnostics/operands.error.typecheck.OAK-T1103.oak names OAK-T1103, which is not a code the compiler prints",
		},
		{
			name: "a regression case that expects a code the compiler does not print",
			change: func(files map[string]string) {
				files["regressions/cases/types/f02-operands.oak"] = "// frontend: reject OAK-T1103\nmain: (): i32 = 1 + true\n"
			},
			want: "regressions/cases/types/f02-operands.oak names OAK-T1103, which is not a code the compiler prints",
		},
		{
			name: "a row whose chapter does not exist",
			change: func(files map[string]string) {
				files[registryChapter] = chapter(mismatch, strings.Replace(notBool, "20-types.md", "21-conditions.md", 1))
			},
			want: "OAK-T1102 names the chapter 21-conditions.md, which docs/spec does not have",
		},
		{
			name: "a fallback printed by a package that is not listed for it",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = report + "func other() *diagnostic.Diagnostic {\n\treturn diagnostic.NewDiagnostic(lsp.Range{}, \"typechecker\", \"expected u8\")\n}\n"
			},
			want: "typechecker/more.go:9: diagnostic.NewDiagnostic with the source \"typechecker\" prints the fallback OAK-T0000, and package typechecker is not among its printers",
		},
		{
			name: "a fallback printed by a package that is listed for it",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = report + "func other() *diagnostic.Diagnostic {\n\treturn diagnostic.NewDiagnostic(lsp.Range{}, \"typechecker\", \"expected u8\")\n}\n"
			},
			printers: map[string]map[string]string{"OAK-T0000": {"typechecker": "errors that have no code yet"}},
		},
		{
			name: "a fallback constant used by a package that is not listed for it",
			change: func(files map[string]string) {
				files["server/failure.go"] = "package server\n\nimport \"example.com/tree/diagnostic\"\n\nfunc failure() *diagnostic.Diagnostic {\n\treturn &diagnostic.Diagnostic{Code: string(diagnostic.CodeCompilerGeneric)}\n}\n"
			},
			want: "server/failure.go:6: CodeCompilerGeneric prints the fallback OAK-C0000, and package server is not among its printers",
		},
		{
			name:     "a package listed for a fallback it no longer prints",
			change:   func(map[string]string) {},
			printers: map[string]map[string]string{"OAK-T0000": {"typechecker": "errors that have no code yet"}},
			want:     "fallbackPrinters lists package typechecker for OAK-T0000, and nothing in the package prints it any more",
		},
		{
			name: "a diagnostic without a code from a source of no family",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = report + "func other() *diagnostic.Diagnostic {\n\treturn diagnostic.NewInformation(lsp.Range{}, \"asm unit\", \"trusted\")\n}\n"
			},
			want: "typechecker/more.go:9: diagnostic.NewInformation is called with the source \"asm unit\", which belongs to no family",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			files := base()
			tc.change(files)
			root := t.TempDir()
			for name, text := range files {
				path := filepath.Join(root, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			printers := tc.printers
			if printers == nil {
				printers = noPrinters
			}
			problems, err := registryProblems(root, printers)
			if err != nil {
				t.Fatal(err)
			}
			switch {
			case tc.want == "" && len(problems) != 0:
				t.Errorf("want no problem, got:\n%s", strings.Join(problems, "\n"))
			case tc.want != "" && (len(problems) != 1 || !strings.Contains(problems[0], tc.want)):
				t.Errorf("want the one problem %q, got %d:\n%s", tc.want, len(problems), strings.Join(problems, "\n"))
			}
		})
	}
}

// registryRow is one row of the code table.
type registryRow struct {
	code, constant, meaning, chapter string
	line                             int
}

func (r registryRow) held() bool { return r.constant == rowReserved || r.constant == rowRetired }

// goConstant is a constant, or a variable, whose value is a code written as
// a string literal: the definition of that code.
type goConstant struct{ pkg, name, code, at string }

// goMention is a code in any other string of the source: a map key, a code
// assigned or passed as a literal, a code a message spells.
type goMention struct{ code, at string }

// goFallback is a place where a package prints the fallback of a family: a
// diagnostic constructor called without a code, or a reference to a
// fallback constant.
type goFallback struct{ pkg, code, at, how string }

type goSource struct {
	constants []goConstant
	mentions  []goMention
	fallbacks []goFallback
}

// problems collects what does not hold, one line for each.
type problems []string

func (p *problems) add(format string, args ...interface{}) {
	*p = append(*p, fmt.Sprintf(format, args...))
}

// registryProblems reads the registry of the tree at root and the Go
// source of its packages, and returns what does not hold between them.
// printers are the packages that may print each fallback.
func registryProblems(root string, printers map[string]map[string]string) ([]string, error) {
	var out problems
	families, rows, err := readRegistry(filepath.Join(root, filepath.FromSlash(registryChapter)), &out)
	if err != nil {
		return nil, err
	}
	source, err := readGoSource(root, &out)
	if err != nil {
		return nil, err
	}

	// The table: one row for each code, in order, each of a declared family.
	byCode := map[string]registryRow{}
	for i, row := range rows {
		at := fmt.Sprintf("%s:%d", registryChapter, row.line)
		shape := codeShape.FindStringSubmatch(row.code)
		switch {
		case shape == nil:
			out.add("%s: %q is not a code: a code is OAK-<family letter><four digits>", at, row.code)
			continue
		case families[shape[1]] == "":
			out.add("%s: %s is of family %s, which the family table of section 2 does not declare", at, row.code, shape[1])
		}
		if previous, twice := byCode[row.code]; twice {
			out.add("%s: %s has two rows (the other is on line %d): a code has one meaning", at, row.code, previous.line)
			continue
		}
		byCode[row.code] = row
		if i > 0 && rows[i-1].code > row.code {
			out.add("%s: %s follows %s: the rows are in the order of their codes, so that two changes that take one number meet on one line", at, row.code, rows[i-1].code)
		}
		if !row.held() && !carrier.MatchString(row.constant) {
			out.add("%s: %s names %q as its constant: write package.Constant, or %s for a code that is planned or taken by work in review, or %s for one that is no longer printed", at, row.code, row.constant, rowReserved, rowRetired)
		}
		if row.meaning == "" {
			out.add("%s: %s has no meaning", at, row.code)
		}
		if row.chapter == "" {
			out.add("%s: %s names no chapter", at, row.code)
		}
		for _, chapter := range chapterFile.FindAllStringSubmatch(row.chapter, -1) {
			if _, err := os.Stat(filepath.Join(root, "docs", "spec", chapter[1])); err != nil {
				out.add("%s: %s names the chapter %s, which docs/spec does not have", at, row.code, chapter[1])
			}
		}
	}
	checkNumbering(rows, &out)

	// The constants: one for each code, and the one its row names.
	defined := map[string][]goConstant{}
	for _, constant := range source.constants {
		defined[constant.code] = append(defined[constant.code], constant)
	}
	for _, code := range sortedKeys(defined) {
		constants := defined[code]
		if !codeShape.MatchString(code) {
			for _, constant := range constants {
				out.add("%s: %s.%s is %q, which is not a code: a code is OAK-<family letter><four digits>", constant.at, constant.pkg, constant.name, code)
			}
			continue
		}
		if len(constants) > 1 {
			var places []string
			for _, constant := range constants {
				places = append(places, fmt.Sprintf("%s.%s (%s)", constant.pkg, constant.name, constant.at))
			}
			out.add("%s is defined %d times: %s. A code has one constant and one meaning: a second meaning takes the next free number of its block, and a package that needs the code of another refers to that constant (section 2.2)", code, len(constants), strings.Join(places, ", "))
			continue
		}
		constant := constants[0]
		row, registered := byCode[code]
		switch {
		case !registered:
			out.add("%s: %s.%s = %s has no row in the registry of %s: the row is added in the change that adds the code (section 2.2)", constant.at, constant.pkg, constant.name, code, registryChapter)
		case row.held():
			out.add("%s: %s.%s = %s, and the registry row on line %d says %s: give the row its constant and its meaning", constant.at, constant.pkg, constant.name, code, row.line, row.constant)
		case row.constant != constant.pkg+"."+constant.name:
			out.add("%s: %s is carried by %s.%s, and the registry row on line %d names %s", constant.at, code, constant.pkg, constant.name, row.line, row.constant)
		}
	}
	for _, row := range rows {
		if codeShape.MatchString(row.code) && !row.held() && len(defined[row.code]) == 0 {
			out.add("%s:%d: no constant carries %s (the row names %s): a row is backed by a constant, or is %s or %s", registryChapter, row.line, row.code, row.constant, rowReserved, rowRetired)
		}
	}

	// Every code a string of the source holds is a code the compiler has.
	reported := map[goMention]bool{}
	for _, mention := range source.mentions {
		if reported[mention] {
			continue
		}
		reported[mention] = true
		row, registered := byCode[mention.code]
		switch {
		case !codeShape.MatchString(mention.code):
			out.add("%s: the string %q is not a code: a code is OAK-<family letter><four digits>", mention.at, mention.code)
		case !registered:
			out.add("%s: a string names %s, which the registry does not list", mention.at, mention.code)
		case row.held():
			out.add("%s: a string names %s, which the registry lists as %s", mention.at, mention.code, row.constant)
		}
	}

	// The fallbacks: printed only where the list says, and for a reason.
	printed := map[string]map[string]bool{}
	for _, use := range source.fallbacks {
		if printers[use.code][use.pkg] == "" {
			out.add("%s: %s prints the fallback %s, and package %s is not among its printers: give the diagnostic a code (section 2.2), or list the package in fallbackPrinters with the reason", use.at, use.how, use.code, use.pkg)
		}
		if printed[use.code] == nil {
			printed[use.code] = map[string]bool{}
		}
		printed[use.code][use.pkg] = true
	}
	for _, code := range sortedKeys(printers) {
		for _, pkg := range sortedKeys(printers[code]) {
			if printers[code][pkg] == "" {
				out.add("fallbackPrinters lists package %s for %s without a reason", pkg, code)
			}
			if !printed[code][pkg] {
				out.add("fallbackPrinters lists package %s for %s, and nothing in the package prints it any more: remove the entry", pkg, code)
			}
		}
	}
	for _, category := range []Category{CategoryUnknown, CategoryParser, CategoryType, CategoryBorrow, CategoryEffect, CategoryRepresentation, CategorySource, CategoryCompiler, CategoryInternal} {
		code := string(defaultCode(category))
		if row, registered := byCode[code]; !registered || row.held() || !strings.HasSuffix(code, "0000") {
			out.add("the fallback of category %q is %q, which is not the registered fallback of a family", category, code)
		}
	}

	// What the documents and the corpora name is in the registry too.
	for _, pattern := range documents {
		files, err := glob(root, pattern)
		if err != nil {
			return nil, err
		}
		for _, file := range files {
			codes, err := codesIn(filepath.Join(root, file))
			if err != nil {
				return nil, err
			}
			for _, code := range codes {
				if _, registered := byCode[code]; !registered {
					out.add("%s names %s, which the registry does not list: a code the specification plans has a %s row", file, code, rowReserved)
				}
			}
		}
	}
	for _, pattern := range corpora {
		files, err := glob(root, pattern)
		if err != nil {
			return nil, err
		}
		for _, file := range files {
			named := codeInProse.FindAllString(filepath.Base(file), -1)
			if strings.HasPrefix(file, "regressions/") {
				if named, err = codesIn(filepath.Join(root, file)); err != nil {
					return nil, err
				}
			}
			for _, code := range named {
				if row, registered := byCode[code]; !registered || row.held() {
					out.add("%s names %s, which is not a code the compiler prints", file, code)
				}
			}
		}
	}
	return out, nil
}

// checkNumbering holds the rows to the rule for taking a new code (section
// 2.2, item 1): within a block of a family the numbers run from 01 without
// a gap, so the next free number is the one after the last row of the
// block, and a change cannot pick another. `0000` is the fallback of a
// family and the only code that ends in 00.
func checkNumbering(rows []registryRow, out *problems) {
	blocks := map[string][]int{}
	counted := map[string]bool{}
	for _, row := range rows {
		shape := codeShape.FindStringSubmatch(row.code)
		if shape == nil || counted[row.code] {
			continue
		}
		counted[row.code] = true
		number, _ := strconv.Atoi(shape[3])
		if number == 0 {
			if shape[2] != "00" {
				out.add("%s:%d: %s ends in 00: only 0000, the fallback of a family, does; the numbers of a block start at 01", registryChapter, row.line, row.code)
			}
			continue
		}
		block := "OAK-" + shape[1] + shape[2]
		blocks[block] = append(blocks[block], number)
	}
	for _, block := range sortedKeys(blocks) {
		numbers := blocks[block]
		sort.Ints(numbers)
		for i, number := range numbers {
			if number != i+1 {
				out.add("%s: block %sxx has %s%02d and not %s%02d: the numbers of a block run from 01 without a gap, and a new code takes the next one (a code that goes keeps its row, as %s)", registryChapter, block, block, number, block, i+1, rowRetired)
				break
			}
		}
	}
}

// readRegistry reads the family table (`| Prefix | Category |`) and the
// code table (`| Code | Constant | Meaning | Chapter |`) of the chapter.
func readRegistry(path string, out *problems) (families map[string]string, rows []registryRow, err error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, nil, err
	}
	families = map[string]string{}
	table := ""
	for i, line := range strings.Split(string(data), "\n") {
		cells := tableCells(line)
		switch {
		case cells == nil:
			table = ""
		case len(cells) == 2 && cells[0] == "Prefix" && cells[1] == "Category":
			table = "families"
		case len(cells) == 4 && cells[0] == "Code" && cells[1] == "Constant" && cells[2] == "Meaning" && cells[3] == "Chapter":
			table = "codes"
		case strings.Trim(strings.Join(cells, ""), "-: ") == "":
			// The delimiter row under a header.
		case table == "families":
			letter := strings.Trim(cells[0], "`")
			if len(cells) != 2 || len(letter) != 1 || cells[1] == "" {
				out.add("%s:%d: a row of the family table is a letter and its category", registryChapter, i+1)
				continue
			}
			if families[letter] != "" {
				out.add("%s:%d: family %s is declared twice", registryChapter, i+1, letter)
			}
			families[letter] = cells[1]
		case table == "codes":
			if len(cells) != 4 {
				out.add("%s:%d: a row of the code table has four cells: code, constant, meaning, chapter", registryChapter, i+1)
				continue
			}
			rows = append(rows, registryRow{code: strings.Trim(cells[0], "`"), constant: strings.Trim(cells[1], "`"), meaning: cells[2], chapter: cells[3], line: i + 1})
		}
	}
	if len(families) == 0 {
		return nil, nil, fmt.Errorf("%s has no family table (`| Prefix | Category |`)", registryChapter)
	}
	if len(rows) == 0 {
		return nil, nil, fmt.Errorf("%s has no code table (`| Code | Constant | Meaning | Chapter |`)", registryChapter)
	}
	return families, rows, nil
}

// tableCells splits a Markdown table row at its unescaped pipes, or returns
// nil for a line that is not one.
func tableCells(line string) []string {
	line = strings.TrimSpace(line)
	if !strings.HasPrefix(line, "|") || !strings.HasSuffix(line, "|") || len(line) < 2 {
		return nil
	}
	var cells []string
	var cell strings.Builder
	body := line[1:]
	for i := 0; i < len(body); i++ {
		switch {
		case body[i] == '\\' && i+1 < len(body) && body[i+1] == '|':
			cell.WriteByte('|')
			i++
		case body[i] == '|':
			cells = append(cells, strings.TrimSpace(cell.String()))
			cell.Reset()
		default:
			cell.WriteByte(body[i])
		}
	}
	return cells
}

// readGoSource parses every Go file of the module at root that is not a
// test and collects the codes it defines, the codes its strings name, and
// the places that print a fallback.
func readGoSource(root string, out *problems) (goSource, error) {
	var source goSource
	module, err := modulePath(root)
	if err != nil {
		return source, err
	}
	uncoded, coded, err := constructors()
	if err != nil {
		return source, err
	}
	fset, files, paths, err := parseModule(root)
	if err != nil {
		return source, err
	}

	position := func(i int, node ast.Node) string {
		return fmt.Sprintf("%s:%d", paths[i], fset.Position(node.Pos()).Line)
	}
	// First the definitions, so that a reference to a fallback constant
	// is known by its name in the pass after.
	definitions := map[*ast.BasicLit]bool{}
	fallbackNames := map[string]string{}
	for i, file := range files {
		ast.Inspect(file, func(node ast.Node) bool {
			decl, isDecl := node.(*ast.GenDecl)
			if !isDecl || (decl.Tok != gotoken.CONST && decl.Tok != gotoken.VAR) {
				return true
			}
			for _, spec := range decl.Specs {
				values, isValues := spec.(*ast.ValueSpec)
				if !isValues {
					continue
				}
				for k, name := range values.Names {
					if k >= len(values.Values) {
						continue
					}
					literal, code := codeLiteral(values.Values[k])
					if literal == nil {
						continue
					}
					definitions[literal] = true
					source.constants = append(source.constants, goConstant{pkg: file.Name.Name, name: name.Name, code: code, at: position(i, literal)})
					if strings.HasSuffix(code, "0000") {
						fallbackNames[name.Name] = code
					}
				}
			}
			return true
		})
	}
	for i, file := range files {
		pkg := file.Name.Name
		imported := ""
		for _, spec := range file.Imports {
			if path, _ := strconv.Unquote(spec.Path.Value); path == module+"/diagnostic" {
				imported = "diagnostic"
				if spec.Name != nil {
					imported = spec.Name.Name
				}
			}
		}
		ast.Inspect(file, func(node ast.Node) bool {
			switch n := node.(type) {
			case *ast.BasicLit:
				if n.Kind != gotoken.STRING || definitions[n] {
					return true
				}
				text, err := strconv.Unquote(n.Value)
				if err != nil {
					return true
				}
				if codeLike.MatchString(text) && !codeShape.MatchString(text) {
					source.mentions = append(source.mentions, goMention{code: text, at: position(i, n)})
					return true
				}
				for _, code := range codeText.FindAllString(text, -1) {
					source.mentions = append(source.mentions, goMention{code: code, at: position(i, n)})
				}
			case *ast.Ident:
				// The diagnostic package holds the fallbacks; a use of one
				// anywhere else prints it.
				if code, isFallback := fallbackNames[n.Name]; isFallback && pkg != "diagnostic" {
					source.fallbacks = append(source.fallbacks, goFallback{pkg: pkg, code: code, at: position(i, n), how: n.Name})
				}
			case *ast.CallExpr:
				selector, isSelector := n.Fun.(*ast.SelectorExpr)
				if !isSelector || imported == "" {
					return true
				}
				if qualifier, isName := selector.X.(*ast.Ident); !isName || qualifier.Name != imported {
					return true
				}
				how := "diagnostic." + selector.Sel.Name
				if codeAt, isCoded := coded[selector.Sel.Name]; isCoded && codeAt < len(n.Args) {
					// A code passed as a literal is a code of the registry.
					if literal, isLiteral := n.Args[codeAt].(*ast.BasicLit); isLiteral && literal.Kind == gotoken.STRING {
						if text, err := strconv.Unquote(literal.Value); err == nil && !codeShape.MatchString(text) {
							source.mentions = append(source.mentions, goMention{code: text, at: position(i, literal)})
						}
					}
					return true
				}
				sourceAt, isUncoded := uncoded[selector.Sel.Name]
				if !isUncoded || sourceAt >= len(n.Args) {
					return true
				}
				literal, isLiteral := n.Args[sourceAt].(*ast.BasicLit)
				if !isLiteral || literal.Kind != gotoken.STRING {
					out.add("%s: %s is called with a source that is not a string literal, so the fallback it prints cannot be read here", position(i, n), how)
					return true
				}
				name, _ := strconv.Unquote(literal.Value)
				category := categoryForSource(name)
				if category == CategoryUnknown {
					out.add("%s: %s is called with the source %q, which belongs to no family (categoryForSource): a diagnostic built without a code prints the fallback of its source's family", position(i, n), how, name)
					return true
				}
				source.fallbacks = append(source.fallbacks, goFallback{pkg: pkg, code: string(defaultCode(category)), at: position(i, n), how: fmt.Sprintf("%s with the source %q", how, name)})
			}
			return true
		})
	}
	return source, nil
}

// parseModule parses every Go file of the module at root that is not a
// test. paths are the files' names relative to root, in the order of files.
func parseModule(root string) (*gotoken.FileSet, []*ast.File, []string, error) {
	fset := gotoken.NewFileSet()
	var files []*ast.File
	var paths []string
	err := filepath.WalkDir(root, func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		name := entry.Name()
		if entry.IsDir() {
			if path == root {
				return nil
			}
			// Hidden directories, build output, test data, and the
			// modules nested in this one are not this module's packages.
			if strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") || name == "build" || name == "testdata" || name == "node_modules" {
				return filepath.SkipDir
			}
			if _, err := os.Stat(filepath.Join(path, "go.mod")); err == nil {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			return nil
		}
		file, err := parser.ParseFile(fset, path, nil, parser.SkipObjectResolution)
		if err != nil {
			return err
		}
		files = append(files, file)
		rel, _ := filepath.Rel(root, path)
		paths = append(paths, filepath.ToSlash(rel))
		return nil
	})
	if err != nil {
		return nil, nil, nil, err
	}
	if len(files) == 0 {
		return nil, nil, nil, fmt.Errorf("no Go source found under %s", root)
	}
	return fset, files, paths, nil
}

// codeLiteral returns the string literal that gives a constant its code,
// when the value is one: "OAK-T1101", or a conversion of one. A value that
// is written like a code and is not one ("OAK-0000", "OAK-LSP") is returned
// too, for the test to refuse.
func codeLiteral(value ast.Expr) (*ast.BasicLit, string) {
	if conversion, isCall := value.(*ast.CallExpr); isCall && len(conversion.Args) == 1 {
		value = conversion.Args[0]
	}
	literal, isLiteral := value.(*ast.BasicLit)
	if !isLiteral || literal.Kind != gotoken.STRING {
		return nil, ""
	}
	text, err := strconv.Unquote(literal.Value)
	if err != nil || !codeLike.MatchString(text) {
		return nil, ""
	}
	return literal, text
}

// constructors reads this package's constructors: each exported function
// that takes a source, with the index of the source among its parameters
// when it takes no code (a diagnostic built by one prints the fallback of
// the source's family), and the index of the code when it takes one.
func constructors() (uncoded, coded map[string]int, err error) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		return nil, nil, err
	}
	uncoded, coded = map[string]int{}, map[string]int{}
	fset := gotoken.NewFileSet()
	for _, path := range files {
		if strings.HasSuffix(path, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, path, nil, parser.SkipObjectResolution)
		if err != nil {
			return nil, nil, err
		}
		for _, decl := range file.Decls {
			fn, isFunc := decl.(*ast.FuncDecl)
			if !isFunc || fn.Recv != nil || !fn.Name.IsExported() {
				continue
			}
			source, code, index := -1, -1, 0
			for _, field := range fn.Type.Params.List {
				for _, name := range field.Names {
					switch name.Name {
					case "source":
						source = index
					case "code":
						code = index
					}
					index++
				}
			}
			switch {
			case source >= 0 && code >= 0:
				coded[fn.Name.Name] = code
			case source >= 0:
				uncoded[fn.Name.Name] = source
			}
		}
	}
	if len(uncoded) == 0 || len(coded) == 0 {
		return nil, nil, fmt.Errorf("found no constructor that takes a source, with a code or without one")
	}
	return uncoded, coded, nil
}

func modulePath(root string) (string, error) {
	data, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return "", err
	}
	for _, line := range strings.Split(string(data), "\n") {
		if path, isModule := strings.CutPrefix(strings.TrimSpace(line), "module "); isModule {
			return strings.TrimSpace(path), nil
		}
	}
	return "", fmt.Errorf("%s names no module", filepath.Join(root, "go.mod"))
}

// glob returns the files of the tree that match pattern, relative to root.
func glob(root, pattern string) ([]string, error) {
	matches, err := filepath.Glob(filepath.Join(root, filepath.FromSlash(pattern)))
	if err != nil {
		return nil, err
	}
	for i, match := range matches {
		rel, _ := filepath.Rel(root, match)
		matches[i] = filepath.ToSlash(rel)
	}
	return matches, nil
}

// codesIn returns the distinct codes a document names.
func codesIn(path string) ([]string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	seen := map[string]bool{}
	for _, code := range codeInProse.FindAllString(string(data), -1) {
		seen[code] = true
	}
	return sortedKeys(seen), nil
}

func sortedKeys[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for key := range m {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}
