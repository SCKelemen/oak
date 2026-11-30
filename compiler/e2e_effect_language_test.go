package compiler

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/semir"
)

// The effects the language itself defines are declared in every build
// (docs/spec/60-effects-allocation.md section 2c). Found after the review:
// the classes declared in every build were a list taken from the standard
// library's clauses, so a clause that named an effect of the semantic IR,
// `forbids { Memory.MMIOWrite }`, was refused with OAK-E0106. The list is
// now read from the table the semantic IR builds its effects from
// (semir.EffectClasses).

// The two programs of the report: neither function performs anything, so
// each clause holds, and the names are the language's.
func TestForbidsNamesAnEffectTheLanguageDefines(t *testing.T) {
	const main = "main: (): i32 = i32_bits_u32(quiet(u32(41))) - i32(42)\n"
	for name, clause := range map[string]string{
		"one":   "Memory.MMIOWrite",
		"three": "Memory.MMIORead, Memory.VolatileWrite, Machine.SysRegWrite",
	} {
		t.Run(name, func(t *testing.T) {
			src := "quiet: (n: u32): u32 forbids { " + clause + " } = n + u32(1)\n" + main
			if _, err := New().WithSource("quiet.oak", src).Check().Get(); err != nil {
				t.Fatalf("forbids { %s } names effects the language defines: %v", clause, err)
			}
		})
	}
}

// Every class of the semantic IR can be written in a forbids clause and in
// an effect row. One program has a function per class, so a failure lists
// each name that is refused.
func TestLanguageEffectsAreNamedInClauses(t *testing.T) {
	classes := semir.EffectClasses()
	if len(classes) == 0 {
		t.Fatal("the semantic IR declares no effect classes")
	}
	var forbids, rows, calls strings.Builder
	for i, class := range classes {
		fmt.Fprintf(&forbids, "quiet%d: (n: u32): u32 forbids { %s } = n + u32(1)\n", i, class)
		fmt.Fprintf(&rows, "run%d: (step: (u32) -> u32 effects { %s }, n: u32): u32 = step(n)\n", i, class)
		fmt.Fprintf(&calls, "  total = total + run%d(same, u32(%d))\n", i, i)
	}
	forbids.WriteString("main: (): i32 = 0\n")
	rows.WriteString("same: (n: u32): u32 = n\n")
	rows.WriteString("main: (): i32 {\n  total: u32 = 0\n" + calls.String() + "  total == u32(0) ? 1 | 0\n}\n")
	for name, src := range map[string]string{"forbids": forbids.String(), "row": rows.String()} {
		t.Run(name, func(t *testing.T) {
			if _, err := New().WithSource(name+".oak", src).Check().Get(); err != nil {
				t.Fatalf("every effect of the language is declared: %v\n%s", err, src)
			}
		})
	}
}

// The classes declared in every build are the language's and the
// library's, each once, and the seven that were declared before the table
// was read from the semantic IR are still among them.
func TestWellKnownEffectsAreTheLanguageAndTheLibrary(t *testing.T) {
	declared := map[string]bool{}
	for _, name := range wellKnownEffects {
		if declared[name] {
			t.Errorf("%s is listed twice", name)
		}
		declared[name] = true
	}
	if !sort.StringsAreSorted(wellKnownEffects) {
		t.Errorf("wellKnownEffects is not sorted: %v", wellKnownEffects)
	}
	language := map[string]bool{}
	for _, class := range semir.EffectClasses() {
		language[class.String()] = true
		if !declared[class.String()] {
			t.Errorf("the language defines %s and it is not declared in every build", class)
		}
	}
	if !sort.StringsAreSorted(libraryEffects) {
		t.Errorf("libraryEffects is not sorted: %v", libraryEffects)
	}
	for _, name := range libraryEffects {
		if language[name] {
			t.Errorf("%s is listed as a library class and the language defines it", name)
		}
		if !declared[name] {
			t.Errorf("the library class %s is not declared in every build", name)
		}
	}
	if want := len(language) + len(libraryEffects); len(wellKnownEffects) != want {
		t.Errorf("%d classes are declared in every build, want the language's %d and the library's %d", len(wellKnownEffects), len(language), len(libraryEffects))
	}
	for _, name := range []string{"Host.Entropy", "Host.Read", "Host.Write", "Memory.Allocate", "Memory.Free", "Os.Syscall", "Thread.Block"} {
		if !declared[name] {
			t.Errorf("%s is no longer declared in every build", name)
		}
	}
}

// A misspelling of a class the language defines is still undeclared, and
// the diagnostic names the class that was meant.
func TestMisspelledLanguageEffectIsUndeclared(t *testing.T) {
	for _, tt := range []struct{ written, meant string }{
		{"Memory.MMIOWrit", "Memory.MMIOWrite"},        // one deletion
		{"Memory.MMIOwrite", "Memory.MMIOWrite"},       // letter case alone
		{"Memory.VolatileRaed", "Memory.VolatileRead"}, // one transposition
		{"Machine.SysRegWirte", "Machine.SysRegWrite"}, // one transposition
		{"Machine.Barier", "Machine.Barrier"},          // one deletion
		{"Memory.AtomicLod", "Memory.AtomicLoad"},      // one deletion
		{"Machine.Reset", ""},                          // nothing near
		// A resource-authority fact of the semantic IR is not source
		// syntax (semir/resource_effects.go) and no clause names one.
		{"resource.borrow", ""},
	} {
		t.Run(tt.written, func(t *testing.T) {
			src := "quiet: (n: u32): u32 forbids { " + tt.written + " } = n + u32(1)\n" +
				"main: (): i32 = i32_bits_u32(quiet(u32(41))) - i32(42)\n"
			found := undeclaredEffects(t, New().WithSource("misspelled.oak", src))
			if len(found) != 1 {
				t.Fatalf("want one %s, got %d: %v", CodeEffectUndeclared, len(found), found)
			}
			d := found[0]
			if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != 1 || column != 32 {
				t.Errorf("reported at %d:%d, want 1:32 (the name): %s", line, column, d.PlainText())
			}
			want := "quiet forbids " + tt.written + ", which is not a declared effect"
			if tt.meant != "" {
				want += "; did you mean " + tt.meant + "?"
			}
			if d.Message != want {
				t.Errorf("message = %q, want %q", d.Message, want)
			}
		})
	}
}

// A clause writes a class and never an instance: the notation
// `Memory.MMIOWrite[u32]` of the chapters that define the effects is not
// source syntax, whether or not the class has instances. One diagnostic,
// at the bracket, says what to write.
func TestEffectClauseNamesAClassNotAnInstance(t *testing.T) {
	for _, tt := range []struct {
		name, src string
		column    int
		class     string
	}{
		{
			name:   "forbids",
			src:    "quiet: (n: u32): u32 forbids { Memory.MMIOWrite[u32] } = n + u32(1)\nmain: (): i32 = 0\n",
			column: 48,
			class:  "Memory.MMIOWrite",
		},
		{
			name:   "effects",
			src:    "grab: (n: c.Int): c.Int effects { Memory.Allocate[arena] } = c.extern(\"abs\")\nmain: (): i32 = 0\n",
			column: 50,
			class:  "Memory.Allocate",
		},
		{
			name:   "row",
			src:    "run: (step: (u32) -> u32 effects { Memory.AtomicLoad[relaxed] }, n: u32): u32 = step(n)\nmain: (): i32 = 0\n",
			column: 53,
			class:  "Memory.AtomicLoad",
		},
		{
			name:   "class without instances",
			src:    "quiet: (n: u32): u32 forbids { Thread.Block[x], Os.Syscall } = n + u32(1)\nmain: (): i32 = 0\n",
			column: 44,
			class:  "Thread.Block",
		},
		{
			name:   "two parameters",
			src:    "quiet: (n: u32): u32 forbids { Memory.AtomicCompareExchange[seq_cst, relaxed] } = n + u32(1)\nmain: (): i32 = 0\n",
			column: 60,
			class:  "Memory.AtomicCompareExchange",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			_, err := New().WithSource("instance.oak", tt.src).Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || rejected.Phase != "syntax" {
				t.Fatalf("want a rejection in the syntax phase, got %v", err)
			}
			if len(rejected.Diagnostics) != 1 {
				t.Fatalf("want one diagnostic, got %d: %v", len(rejected.Diagnostics), err)
			}
			d := rejected.Diagnostics[0]
			if d.Code != parser.CodeUnexpectedToken {
				t.Errorf("code = %s, want %s: %s", d.Code, parser.CodeUnexpectedToken, d.PlainText())
			}
			if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != 1 || column != tt.column {
				t.Errorf("reported at %d:%d, want 1:%d (the bracket): %s", line, column, tt.column, d.PlainText())
			}
			want := "an effect clause names a class and never an instance: write " + tt.class + ", which covers every instance of the class"
			if !strings.Contains(d.Message, want) {
				t.Errorf("message lacks %q: %s", want, d.Message)
			}
		})
	}
}

// The two tables of section 2c list exactly the classes declared in every
// build: each class of the language with the parameters of its instances,
// the chapter that defines it and the operations that perform it, as the
// semantic IR records them, and each class of the library.
func TestDeclaredEffectsTableMatchesTheSpecification(t *testing.T) {
	text, err := os.ReadFile(filepath.Join("..", "docs", "spec", "60-effects-allocation.md"))
	if err != nil {
		t.Fatal(err)
	}
	_, section, found := strings.Cut(string(text), "\n### 2c. Declared effects\n")
	if !found {
		t.Fatal("the chapter has no section 2c")
	}
	if end := strings.Index(section, "\n## "); end >= 0 {
		section = section[:end]
	}
	// A row is "| `Namespace.Name` | cell | ... |".
	row := regexp.MustCompile("(?m)^\\| `([A-Z][A-Za-z0-9]*\\.[A-Z][A-Za-z0-9]*)` \\| (.*) \\|$")
	listed := map[string][]string{}
	for _, match := range row.FindAllStringSubmatch(section, -1) {
		if _, twice := listed[match[1]]; twice {
			t.Errorf("section 2c lists %s twice", match[1])
		}
		listed[match[1]] = strings.Split(match[2], " | ")
	}
	// The operations that perform each class, as source spells them.
	performers := map[string][]string{}
	for _, operation := range semir.OperationEffects() {
		class := operation.Effect.Namespace + "." + operation.Effect.Name
		performers[class] = append(performers[class], operation.Spelling())
	}
	spelled := regexp.MustCompile("`([a-z0-9_.<>]+)`")
	for _, class := range semir.EffectClasses() {
		name := class.String()
		cells, ok := listed[name]
		if !ok {
			t.Errorf("section 2c does not list %s, which the language defines", name)
			continue
		}
		if len(cells) != 3 {
			t.Errorf("section 2c: the row of %s has %d cells after the name, want its instances, its chapter and what performs it", name, len(cells))
			continue
		}
		// The last cell spells the operations, with `<part>` for a part
		// that varies: each operation of the class matches a spelling and
		// each spelling matches an operation. A class no operation
		// performs says where it comes from instead.
		var patterns []*regexp.Regexp
		for _, match := range spelled.FindAllStringSubmatch(cells[2], -1) {
			if match[1] == "effects" {
				continue
			}
			pattern := regexp.MustCompile("<[a-z]+>").ReplaceAllString(regexp.QuoteMeta(match[1]), "[a-z0-9_]+")
			patterns = append(patterns, regexp.MustCompile("^"+pattern+"$"))
		}
		used := make([]bool, len(patterns))
		for _, operation := range performers[name] {
			matched := false
			for i, pattern := range patterns {
				if pattern.MatchString(operation) {
					matched, used[i] = true, true
				}
			}
			if !matched {
				t.Errorf("section 2c does not say that %s performs %s: %s", operation, name, cells[2])
			}
		}
		for i, pattern := range patterns {
			if !used[i] {
				t.Errorf("section 2c says %s performs %s, and no operation of the semantic IR is spelled so", pattern, name)
			}
		}
		if len(performers[name]) == 0 && cells[2] != "the `effects` clause of a declaration" && cells[2] != "no operation yet" {
			t.Errorf("section 2c: no operation performs %s; its row says %q", name, cells[2])
		}
		instances := "none"
		if len(class.Parameters) > 0 {
			instances = "`[" + strings.Join(class.Parameters, ", ") + "]`"
		}
		if cells[0] != instances {
			t.Errorf("section 2c gives %s the instances %s; the semantic IR has %s", name, cells[0], instances)
		}
		// A class of this chapter is cited by section, any other by file.
		chapter, _, _ := strings.Cut(class.Defined, " ")
		chapter = strings.TrimSuffix(chapter, ",")
		if chapter != "60-effects-allocation.md" && !strings.Contains(cells[1], "`"+chapter+"`") {
			t.Errorf("section 2c does not cite %s for %s: %s", chapter, name, cells[1])
		}
	}
	for _, name := range libraryEffects {
		if cells, ok := listed[name]; !ok {
			t.Errorf("section 2c does not list the library class %s", name)
		} else if len(cells) != 1 {
			t.Errorf("section 2c: the row of the library class %s has %d cells after the name, want where it enters", name, len(cells))
		}
	}
	declared := map[string]bool{}
	for _, name := range wellKnownEffects {
		declared[name] = true
	}
	for name := range listed {
		if !declared[name] {
			t.Errorf("section 2c lists %s, which is not declared in every build", name)
		}
	}
}
