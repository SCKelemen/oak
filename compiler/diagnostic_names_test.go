package compiler

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// How a diagnostic names an instance of a generic declaration, and where it
// places a cause inside the standard library (compiler/diagnostic_names.go,
// docs/spec/15-diagnostics.md sections 4 and 10).

// checkedDiagnostics checks a program and returns every diagnostic of the
// check, as the commands render it, with the symbols its checkers chose for
// the instances of generic declarations.
func checkedDiagnostics(t *testing.T, comp Compilation) (rendered []string, diagnostics []*diagnostic.Diagnostic, instances map[string]string) {
	t.Helper()
	var checkers []*typechecker.TypeChecker
	comp.checkerObserver = func(tc *typechecker.TypeChecker) { checkers = append(checkers, tc) }
	model, err := comp.WithCodegenChecks().SemanticModel().Get()
	var rejected *DiagnosticError
	switch {
	case errors.As(err, &rejected):
		diagnostics = rejected.Diagnostics
	case err != nil:
		t.Fatalf("the check failed without diagnostics: %v", err)
	default:
		diagnostics = model.Diagnostics
	}
	instances = map[string]string{}
	for _, tc := range checkers {
		for symbol, application := range tc.InstanceSymbols() {
			instances[symbol] = application
		}
	}
	for _, d := range diagnostics {
		rendered = append(rendered, modules.DemangleText(d.PlainText()))
	}
	return rendered, diagnostics, instances
}

// programOf is the compilation of one source file, as the commands compile
// it: a file that imports a library package is a package of one file.
func programOf(t *testing.T, source string) Compilation {
	t.Helper()
	if strings.Contains(source, "import(\"") {
		return New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source})
	}
	return New().WithSource("main.oak", source)
}

// An instance of a generic function or type was printed as the symbol the
// checker chose for it, by every phase that reads the checked program: the
// loop obligation of `spin` at u64 was "loop in spin_u64", a call path
// through `gmid` at u32 "hot -> gmid_u32 -> sys", a mismatch between two
// instances "expected Tagged_A, got Tagged_B". An instance of another
// package's function at an unsigned type was worse: its symbol,
// `sort__sort_uspan_u64`, is also what a member `sort_span_64` of `sort`
// would be called, so the message named a function that does not exist,
// "loop in sort.sort_span_64". Each is the application the source writes.
func TestInstancesAreNamedAsTheSourceAppliesThem(t *testing.T) {
	for _, tt := range []struct {
		name   string
		source string
		want   []string // each is found in one rendered diagnostic
	}{
		{
			name:   "the loop obligation of a function instance",
			source: "spin[T]: (x: T, n: u32): u32 {\n  i: u32 = 0\n  while i != n {\n    i = i + 2\n  }\n  i\n}\n\nmain: (): i32 {\n  spin(u64(1), u32(4)) == u32(4) ? 0 | 1\n}\n",
			want:   []string{"warning[OAK-D0103]: 3:3: loop in spin[u64] has no statically evident bound"},
		},
		{
			name:   "a call path through a function instance",
			source: "sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern(\"putchar\")\n\ngmid[T]: (x: T, ch: c.Int): c.Int = sys(ch)\n\nhot: (): i32 forbids { Os.Syscall } = i32(gmid(u32(1), c.Int(33)))\n\nmain: (): i32 = hot() == i32(33) ? i32(0) | i32(1)\n",
			want:   []string{"error[OAK-E0101]: 5:24: hot forbids Os.Syscall, which sys performs: hot -> gmid[u32] -> sys"},
		},
		{
			name:   "an effect row of a function instance's parameter",
			source: "sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern(\"putchar\")\n\nlaunch[T]: (tag: T, step: (c.Int) -> c.Int effects { }, x: c.Int): c.Int = step(x)\n\nhot: (): i32 forbids { Os.Syscall } = i32(launch(u32(1), sys, c.Int(33)))\n\nmain: (): i32 = hot() == i32(33) ? i32(0) | i32(1)\n",
			want:   []string{"hot: the value for parameter step of launch[u32], whose type allows effects"},
		},
		{
			name:   "two record instances that differ",
			source: "A: type = struct { n: u8 }\nB: type = struct { n: u8 }\nTagged[T]: type = struct { v: u64 }\n\ntake_a: (t: Tagged[A]): u64 = t.v\n\nmain: (): i32 {\n  b: Tagged[B] = Tagged { v: 2 }\n  take_a(b) == u64(2) ? 42 | 1\n}\n",
			want:   []string{"error[OAK-T1101]: 9:10: [type error] argument 1: expected Tagged[A], got Tagged[B]"},
		},
		{
			name:   "a record instance over a refinement",
			source: "Pos: type = u32 where value >= u32(1) && value < u32(5)\nBox[T]: type = struct { item: T, n: u32 }\n\nmain: (): i32 {\n  b: Box[Pos]\n  0\n}\n",
			want:   []string{"error[OAK-T0602]: 5:3: variable b: the zero value of Box[Pos].item is outside the refinement Pos"},
		},
		{
			name:   "another package's function at an unsigned, a signed and a declared type",
			source: "import(\"sort\")\n\nKey: type = struct { k: u32 }\n\noperator(<) key_less: (a: Key, b: Key): Bool = a.k < b.k\n\nmain: (): i32 {\n  us: [2]u64 = [u64(2), u64(1)]\n  is: [2]i64 = [i64(2), i64(1)]\n  ks: [2]Key = [Key { k: 2 }, Key { k: 1 }]\n  sort.sort_insertion[u64](span(&us))\n  sort.sort_insertion[i64](span(&is))\n  sort.sort_insertion(span(&ks))\n  0\n}\n",
			want: []string{
				"loop in sort.sort_insertion[u64] has no statically evident bound",
				"loop in sort.sort_insertion[i64] has no statically evident bound",
				"loop in sort.sort_insertion[Key] has no statically evident bound",
			},
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			rendered, _, instances := checkedDiagnostics(t, programOf(t, tt.source))
			if len(instances) == 0 {
				t.Fatal("the program has no instance of a generic declaration")
			}
			all := strings.Join(rendered, "\n")
			for _, want := range tt.want {
				if !strings.Contains(all, want) {
					t.Errorf("want %q in:\n%s", want, all)
				}
			}
			for _, line := range rendered {
				if marker := internalText(line); marker != "" {
					t.Errorf("internal text (%q): %s", marker, line)
				}
				if symbol := instanceSymbolIn(line, instances); symbol != "" {
					t.Errorf("the symbol %s of %s is printed: %s", symbol, instances[symbol], line)
				}
				// The symbol decoded as the member of a package it is not.
				for symbol, application := range instances {
					if decoded := modules.DemangleText(symbol); decoded != symbol && strings.Contains(line, decoded) {
						t.Errorf("the symbol of %s is printed as %s: %s", application, decoded, line)
					}
				}
			}
		})
	}
}

// A name the program spells is its own, even where the checker chose the
// same spelling for an instance: nothing in a message tells the two uses
// apart, so a message about the program's `Box_u8` is not rewritten into
// one about `Box[u8]`.
func TestANameTheProgramSpellsIsNotAnInstance(t *testing.T) {
	const source = "Box[T]: type = struct { item: T }\n\ntake: (b: Box[u8]): u8 = b.item\n\nmain: (): i32 {\n  Box_u8: u32 = 7\n  Box_u8: u32 = 8\n  0\n}\n"
	rendered, _, instances := checkedDiagnostics(t, New().WithSource("written.oak", source))
	if instances["Box_u8"] != "Box[u8]" {
		t.Fatalf("the checker did not choose Box_u8 for Box[u8]: %v", instances)
	}
	if all := strings.Join(rendered, "\n"); !strings.Contains(all, "variable Box_u8 already declared") || strings.Contains(all, "Box[u8]") {
		t.Errorf("the program's variable Box_u8 is not named as written:\n%s", all)
	}
}

// The rewriting itself: a symbol is replaced where it is a whole name, in
// either of the two forms it arrives in, and nowhere else.
func TestInstanceNamesSpell(t *testing.T) {
	names := instanceNames{
		symbols: map[string]string{
			"spin_u64":             "spin[u64]",
			"Box_u8":               "Box[u8]",
			"Opt_Box_u8":           "Opt[Box[u8]]",
			"sort__sort_uspan_u64": "sort__sort_uspan[u64]",
		},
		// What modules.DemangleText makes of the last symbol.
		decoded: []decodedSymbol{{text: "sort.sort_span_64", application: "sort__sort_uspan[u64]"}},
	}
	if got := modules.DemangleText("sort__sort_uspan_u64"); got != names.decoded[0].text {
		t.Fatalf("the symbol of sort.sort_span at u64 decodes as %q, want %q", got, names.decoded[0].text)
	}
	for text, want := range map[string]string{
		"loop in spin_u64 has no statically evident bound": "loop in spin[u64] has no statically evident bound",
		"expected Box_u8, got Opt_Box_u8":                  "expected Box[u8], got Opt[Box[u8]]",
		"hot -> spin_u64 -> sys":                           "hot -> spin[u64] -> sys",
		"the zero value of Box_u8.item":                    "the zero value of Box[u8].item",
		"loop in sort__sort_uspan_u64":                     "loop in sort__sort_uspan[u64]",
		"loop in sort.sort_span_64":                        "loop in sort__sort_uspan[u64]",
		// Other names that contain a symbol, or continue one.
		"oak_Box_u8 and Box_u8_copy and Box_u8s":    "oak_Box_u8 and Box_u8_copy and Box_u8s",
		"sort.sort_span_640 and xsort.sort_span_64": "sort.sort_span_640 and xsort.sort_span_64",
		// Already the application.
		"loop in spin[u64]": "loop in spin[u64]",
		"":                  "",
	} {
		if got := names.spell(text); got != want {
			t.Errorf("spell(%q) = %q, want %q", text, got, want)
		}
		// A text that has been spelled is left as it is.
		if again := names.spell(want); again != want {
			t.Errorf("spell(%q) = %q: not stable", want, again)
		}
	}
}

// A program that begins `import(std)` has the bootstrap library spliced in
// as one text. A diagnostic inside it had a line of that text: 237 warnings
// under the name `stdlib.oak`, a file nobody has, and 31 reports under no
// name at all ("info[OAK-T0701]: 4449:60: ..."), which the language server
// then published in the user's own file. Each names the library file its
// line came from and the line and column of that file, as a diagnostic in a
// library package does (`<stdlib>/sort.oak:98:3`).
func TestLibraryDiagnosticsNameTheLibraryFile(t *testing.T) {
	const source = "import(std)\n\nf: (): i32 = 1\n\nmain: (): i32 = f()\n"
	_, diagnostics, _ := checkedDiagnostics(t, New().WithSource("main.oak", source))
	files := map[string][]string{}
	fileLine := func(file string, line int) string {
		t.Helper()
		lines, read := files[file]
		if !read {
			text, err := os.ReadFile(filepath.Join("..", "stdlib", strings.TrimPrefix(file, libraryFilePrefix)))
			if err != nil {
				t.Fatalf("the diagnostic names %s, which the library does not have: %v", file, err)
			}
			lines = strings.Split(string(text), "\n")
			files[file] = lines
		}
		if line < 1 || line > len(lines) {
			t.Fatalf("%s has no line %d", file, line)
		}
		return lines[line-1]
	}
	loops, guards := 0, 0
	for _, d := range diagnostics {
		if d.Package != splicedLibraryPackage {
			t.Errorf("a diagnostic of a five-line program that is not in the library: %s", d.PlainText())
			continue
		}
		if !strings.HasPrefix(d.File, libraryFilePrefix) || !d.HasPosition() {
			t.Errorf("a diagnostic in the library names no library file: %s", d.PlainText())
			continue
		}
		line := fileLine(d.File, d.Range.Start.Line+1)
		column := d.Range.Start.Character
		if column >= len(line) {
			t.Errorf("%s has no column %d on line %d: %s", d.File, column+1, d.Range.Start.Line+1, d.PlainText())
			continue
		}
		// The token at the position is the one the diagnostic is about.
		switch d.Code {
		case "OAK-D0103":
			loops++
			if !strings.HasPrefix(line[column:], "while") {
				t.Errorf("no loop at the position: %s\n  %s", d.PlainText(), line)
			}
		case typechecker.CodeGuardWrap:
			guards++
			operator := strings.TrimPrefix(d.Title, "unsigned `")
			if !strings.HasPrefix(line[column:], operator[:1]) {
				t.Errorf("no %s at the position: %s\n  %s", operator[:1], d.PlainText(), line)
			}
		}
		for _, label := range d.Labels {
			if label.Range.Start.Line != d.Range.Start.Line && label.Style == diagnostic.LabelPrimary {
				t.Errorf("the primary label was not moved with the diagnostic: %s", d.PlainText())
			}
		}
	}
	if loops == 0 || guards == 0 {
		t.Fatalf("want loop obligations and wrapping guards of the library, got %d and %d", loops, guards)
	}
}

// The core prelude that a program importing a library package splices in
// is core.oak. It has no loops, so this program's diagnostics are the
// package's; a diagnostic the core ever gains must name core.oak, beside
// the package's file, and never the spliced text's own name.
func TestCorePreludeDiagnosticsNameCoreOak(t *testing.T) {
	const source = "import(\"sort\")\n\nmain: (): i32 {\n  xs: [2]u64 = [u64(2), u64(1)]\n  sort.sort_insertion[u64](span(&xs))\n  0\n}\n"
	rendered, diagnostics, _ := checkedDiagnostics(t, programOf(t, source))
	prelude, pkg := 0, 0
	for i, d := range diagnostics {
		switch {
		case d.Package == splicedLibraryPackage:
			prelude++
			if d.File != libraryFilePrefix+"std.oak" {
				t.Errorf("a diagnostic of the core prelude is not in %sstd.oak: %s", libraryFilePrefix, rendered[i])
			}
		case d.Package == "sort":
			pkg++
			if d.File != libraryFilePrefix+"sort.oak" {
				t.Errorf("a diagnostic of the sort package is not in %ssort.oak: %s", libraryFilePrefix, rendered[i])
			}
		}
		if strings.Contains(rendered[i], splicedLibraryFile) {
			t.Errorf("the spliced text's own name is printed: %s", rendered[i])
		}
	}
	if prelude != 0 || pkg == 0 {
		t.Fatalf("want no diagnostics of the core prelude and some of the package, got %d and %d:\n%s", prelude, pkg, strings.Join(rendered, "\n"))
	}
}
