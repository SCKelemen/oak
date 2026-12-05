package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/ice"
)

const (
	// envAliasVariantOut names a file that takes one line for each row of
	// the table: its name and columns, and what the check says of its
	// module.
	envAliasVariantOut = "OAK_ALIASVARIANT_OUT"
	// envAliasVariantKeep names a directory that takes each row's module,
	// under the row's name.
	envAliasVariantKeep = "OAK_ALIASVARIANT_KEEP"
)

// aliasVariantPath is the module every row of the table is written in.
const aliasVariantPath = "example.com/d88"

// aliasVariantBase is a kind of type that a type can be declared to be.
type aliasVariantBase struct {
	name string
	// declarations the base needs, the base as it is written, a value of
	// it, and a Bool expression that the value read back as `w` is that
	// value.
	declarations, written, value, same string
	// head is the left side of the declaration and use the type as a use
	// writes it, where the type has a parameter: `Ow[T]` and `Ow[u16]`.
	// Each is `Ow` where it is empty.
	head, use string
	// named reports that the value names a declaration of the row. A root
	// that imports the package whole would write that name with the
	// package before it, in a spelling of its own.
	named bool
}

func aliasVariantBases() []aliasVariantBase {
	return []aliasVariantBase{
		{name: "integer", written: "u16", value: "300", same: "w == 300"},
		{name: "float", written: "f32", value: "1.5", same: "w == 1.5"},
		{name: "bool", written: "Bool", value: "true", same: "w"},
		{name: "struct", declarations: "Pt: type = struct { a: u16 }\n", written: "Pt", value: "Pt { a: 300 }", same: "w.a == 300", named: true},
		{name: "sum", declarations: "Sh: type = | Dot | Line: u16\n", written: "Sh", value: ".Line(300)", same: "(w ? .Line(n) => (n == 300) | .Dot => false)"},
		{name: "application", declarations: "Box[T]: type = struct { v: T }\n", written: "Box[u16]", value: "Box { v: 300 }", same: "w.v == 300", named: true},
		{name: "refinement", declarations: "Big: type = u16 where value > 5\n", written: "Big", value: "Big(300)", same: "w == 300", named: true},
		// A type that is another type that is another type.
		{name: "alias", declarations: "A: type = u16\n", written: "A", value: "A.A(300)", same: "(w ? .A(n) => (n == 300))", named: true},
		// A type with a parameter that is its parameter: every use is an
		// instance, a copy of the declaration under a name of its own.
		{name: "parameter", written: "T", value: "300", same: "w == 300", head: "Ow[T]", use: "Ow[u16]"},
	}
}

// aliasVariantForms are the ways the grammar has to make and to read a
// value of a type that is another type by the type's own name.
func aliasVariantForms() []string {
	return []string{"qualified", "expected", "argument", "result", "qualified-pattern"}
}

// aliasVariantBody is a row's text without the declaration of the type:
// what the base needs, `row`, the theorem over it, and `run`, which gives
// 42 when the value read back is the one stored.
func aliasVariantBody(base aliasVariantBase, form string) string {
	var b strings.Builder
	b.WriteString(base.declarations)
	use := base.use
	if use == "" {
		use = "Ow"
	}
	read := "(v ? .Ow(w) => (" + base.same + "))"
	switch form {
	case "qualified":
		// The type-qualified variant (docs/spec/30-adts-patterns.md).
		fmt.Fprintf(&b, "row: (): Bool {\n  v := Ow.Ow(%s)\n  %s\n}\n", base.value, read)
	case "expected":
		// The variant alone, where the position gives its type.
		fmt.Fprintf(&b, "row: (): Bool {\n  v: %s = .Ow(%s)\n  %s\n}\n", use, base.value, read)
	case "argument":
		fmt.Fprintf(&b, "keep: (x: %s): Bool = (x ? .Ow(w) => (%s))\nrow: (): Bool = keep(.Ow(%s))\n", use, base.same, base.value)
	case "result":
		fmt.Fprintf(&b, "make: (): %s = .Ow(%s)\nrow: (): Bool {\n  v := make()\n  %s\n}\n", use, base.value, read)
	case "qualified-pattern":
		fmt.Fprintf(&b, "row: (): Bool {\n  v := Ow.Ow(%s)\n  (v ? Ow.Ow(w) => (%s))\n}\n", base.value, base.same)
	default:
		panic("no form " + form)
	}
	b.WriteString("kept: theorem () { row() }\nrun: (): i32 = row() ? 42 | 7\n")
	return b.String()
}

// aliasVariantPlacements are the places of a row's text in a module: the
// root as one file, which every other is held to; the root beside a
// second package; a package that is not the root; a root that imports the
// type by name; a root that opens the type's package; a module declared
// inside the root's one file; and a root that imports the type's package
// whole and writes the type with the package before it (`m.Ow.Ow(300)`,
// `v: m.Ow = .Ow(300)`).
func aliasVariantPlacements() []string {
	return []string{"single-file", "root-declares", "package", "selective", "open", "nested", "qualified"}
}

// aliasVariantUnqualified finds the type's name where a row writes it as
// a type: not after a dot, where it is the label of the variant.
var aliasVariantUnqualified = regexp.MustCompile(`(^|[^.A-Za-z0-9_])Ow\b`)

// aliasVariantModule places a row's text. It answers nil for a row that
// the placement has no spelling for.
func aliasVariantModule(placement string, base aliasVariantBase, form string) map[string]string {
	files := map[string]string{"oak.mod": "module " + aliasVariantPath + "\noak 0.1.0\n"}
	head := base.head
	if head == "" {
		head = "Ow"
	}
	declaration := head + ": type = " + base.written + "\n"
	body := aliasVariantBody(base, form)
	exported := func(text string) string {
		// Every declaration of the package is exported, so that the root
		// may take the type and the row's functions by name.
		var out []string
		for _, line := range strings.Split(strings.TrimSuffix(text, "\n"), "\n") {
			if line != "" && !strings.HasPrefix(line, " ") && !strings.HasPrefix(line, "}") {
				line = "pub " + line
			}
			out = append(out, line)
		}
		return strings.Join(out, "\n") + "\n"
	}
	switch placement {
	case "single-file":
		files["main.oak"] = "package main\n\n" + declaration + body + "main: (): i32 = run()\n"
	case "root-declares":
		files["other/other.oak"] = "package other\n\npub one: (): i32 = 1\n"
		files["main.oak"] = "package main\n\nimport(\"" + aliasVariantPath + "/other\")\n\n" + declaration + body + "main: (): i32 = other.one() == 1 ? run() | 9\n"
	case "package":
		files["m/m.oak"] = "package m\n\n" + exported(declaration+body)
		files["main.oak"] = "package main\n\nimport(\"" + aliasVariantPath + "/m\")\n\nmain: (): i32 = m.run()\n"
	case "selective", "open":
		// The package declares the type and what the base needs; the root
		// takes them by name and writes the row.
		files["m/m.oak"] = "package m\n\n" + exported(declaration+base.declarations) + "pub one: (): i32 = 1\n"
		names := []string{"Ow", "one"}
		for _, line := range strings.Split(base.declarations, "\n") {
			if name, _, isDeclaration := strings.Cut(line, ":"); isDeclaration {
				// A generic declaration is imported by its name alone.
				name, _, _ = strings.Cut(name, "[")
				names = append(names, name)
			}
		}
		imported := "{ " + strings.Join(names, ", ") + " } := import(\"" + aliasVariantPath + "/m\")"
		if placement == "open" {
			imported = "open import(\"" + aliasVariantPath + "/m\")"
		}
		files["main.oak"] = "package main\n\n" + imported + "\n\n" + strings.TrimPrefix(body, base.declarations) + "main: (): i32 = one() == 1 ? run() | 9\n"
	case "qualified":
		// A pattern is not written with a package before its type
		// (`m.Sh.Line(n)` is OAK-P1001 for any sum type), and a value
		// that names a declaration of the row would be written with the
		// package before that name: the placement holds the rows whose
		// one name of the package is the type's.
		if base.named || form == "qualified-pattern" {
			return nil
		}
		files["m/m.oak"] = "package m\n\n" + exported(declaration+base.declarations) + "pub one: (): i32 = 1\n"
		text := aliasVariantUnqualified.ReplaceAllString(strings.TrimPrefix(body, base.declarations), "${1}m.Ow")
		files["main.oak"] = "package main\n\nimport(\"" + aliasVariantPath + "/m\")\n\n" + text + "main: (): i32 = m.one() == 1 ? run() | 9\n"
	case "nested":
		var inner []string
		for _, line := range strings.Split(strings.TrimSuffix(exported(declaration+body), "\n"), "\n") {
			inner = append(inner, "  "+line)
		}
		files["main.oak"] = "package main\n\nmodule m {\n" + strings.Join(inner, "\n") + "\n}\n\nmain: (): i32 = m.run()\n"
	default:
		panic("no placement " + placement)
	}
	return files
}

// aliasVariantCheck checks the module at dir as `oak vet` does and emits
// its C as a build does: "ok", or the first error.
func aliasVariantCheck(dir string) (verdict string) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			verdict = "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			ice.Resume(outer)
		}
	}()
	clean := func(err error) string {
		return strings.ReplaceAll(firstErrorLine(err), dir+string(filepath.Separator), "")
	}
	if _, err := New().WithPackageDir(dir).WithCodegenChecks().SemanticModel().Get(); err != nil {
		return "refused: " + clean(err)
	}
	if _, err := New().WithPackageDir(dir).WithCodegenChecks().EmitC().Get(); err != nil {
		return "build: " + clean(err)
	}
	return "ok"
}

var aliasVariantCode = regexp.MustCompile(`OAK-[A-Z][0-9]+`)

// TestATypeThatIsAnotherTypeIsMadeByItsNameInEveryPackage holds the table
// of library request D88. A type that is another type (`Ow: type = u16`)
// has one variant, named like the type: a value is made by `Ow.Ow(300)`
// or by `.Ow(300)` where the position gives the type, and read by a match
// on `.Ow(w)` (docs/spec/30-adts-patterns.md). The table declares such a
// type over each kind of base, makes and reads a value in each form, and
// places the text seven ways: in the root as one file, in the root beside
// a second package, in a package that is not the root, in a root that
// imports the type by name, in a root that opens its package, in a module
// declared inside the root's file, and in a root that imports the package
// whole and writes the type with the package before it.
//
// One text means one thing in every package: the test holds each row to
// the row of the same text in the root as one file, accepted where that
// is accepted and refused with its code where that is refused.
func TestATypeThatIsAnotherTypeIsMadeByItsNameInEveryPackage(t *testing.T) {
	type result struct {
		name, placement, base, form, verdict string
	}
	var results []result
	for _, base := range aliasVariantBases() {
		for _, form := range aliasVariantForms() {
			for _, placement := range aliasVariantPlacements() {
				files := aliasVariantModule(placement, base, form)
				if files == nil {
					continue
				}
				dir := t.TempDir()
				if keep := os.Getenv(envAliasVariantKeep); keep != "" {
					dir = filepath.Join(keep, placement+"."+base.name+"."+form)
				}
				for name, text := range files {
					path := filepath.Join(dir, filepath.FromSlash(name))
					if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
						t.Fatal(err)
					}
					if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
						t.Fatal(err)
					}
				}
				results = append(results, result{placement + "." + base.name + "." + form, placement, base.name, form, aliasVariantCheck(dir)})
			}
		}
	}
	code := func(verdict string) string {
		if verdict == "ok" {
			return "accepted"
		}
		if found := aliasVariantCode.FindString(verdict); found != "" {
			return "refused " + found
		}
		return verdict
	}
	oneFile := map[string]string{}
	for _, r := range results {
		if r.placement == "single-file" {
			oneFile[r.base+"."+r.form] = code(r.verdict)
		}
	}
	counts := map[string]int{}
	var wrong []string
	var lines []string
	for _, r := range results {
		want := oneFile[r.base+"."+r.form]
		class := "as the same text in one file"
		if got := code(r.verdict); got != want {
			class = "not as the same text in one file"
			wrong = append(wrong, fmt.Sprintf("%s: %s, and the same text in one file is %s", r.name, r.verdict, want))
		}
		counts[r.placement+": "+class]++
		lines = append(lines, strings.Join([]string{r.name, r.placement, r.base, r.form, r.verdict, class}, "\t"))
	}
	if out := os.Getenv(envAliasVariantOut); out != "" {
		if err := os.WriteFile(out, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	var kinds []string
	for kind, n := range counts {
		kinds = append(kinds, fmt.Sprintf("%s %d", kind, n))
	}
	sort.Strings(kinds)
	t.Logf("%d rows: %s", len(results), strings.Join(kinds, "; "))
	for i, line := range wrong {
		if i == 12 {
			t.Errorf("and %d more", len(wrong)-i)
			break
		}
		t.Error(line)
	}
}
