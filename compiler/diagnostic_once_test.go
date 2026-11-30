package compiler

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

// One text, one diagnostic (compiler/diagnostic_once.go,
// docs/spec/15-diagnostics.md §9). A phase walks the specializations of a
// generic function and finds what is wrong with one line of the template in
// each. Reports that were made once before were once by accident: two
// specializations shared a node of the template, and a list of reported
// sites keyed by its token saw one site (the nested binding pattern of
// compiler/match_lowering.go, the type application of
// typechecker/type_arguments.go). Most reports had no such list and were
// made once for every specialization.

func diagnosticOnLine(code, message string, line int) *diagnostic.Diagnostic {
	at := lsp.Range{Start: lsp.Position{Line: line, Character: 4}, End: lsp.Position{Line: line, Character: 9}}
	return diagnostic.NewDiagnosticWithCode(at, "compiler", code, message)
}

func TestDistinctDiagnostics(t *testing.T) {
	with := func(d *diagnostic.Diagnostic, change func(*diagnostic.Diagnostic)) *diagnostic.Diagnostic {
		change(d)
		return d
	}
	first := func() *diagnostic.Diagnostic {
		return diagnosticOnLine("OAK-C0301", "one line of the template", 5).AddHelp("write it another way")
	}
	for _, tt := range []struct {
		name   string
		second *diagnostic.Diagnostic
		kept   int
	}{
		{"the same line again", first(), 1},
		{"the same line from another specialization of a single source", with(first(), func(d *diagnostic.Diagnostic) { d.Package = "pick_u8" }), 1},
		{"another message", with(first(), func(d *diagnostic.Diagnostic) {
			d.Title, d.Message = "in pick[u8]: "+d.Title, "in pick[u8]: "+d.Message
		}), 2},
		{"another code", with(first(), func(d *diagnostic.Diagnostic) { d.Code = "OAK-C0302" }), 2},
		{"another line", with(first(), func(d *diagnostic.Diagnostic) { d.Range.Start.Line, d.Range.End.Line = 6, 6 }), 2},
		{"another help", with(first(), func(d *diagnostic.Diagnostic) { d.AddHelp("or this way") }), 2},
		{"a longer range", with(first(), func(d *diagnostic.Diagnostic) { d.Range.End.Character = 12 }), 2},
		{"another file", with(first(), func(d *diagnostic.Diagnostic) { d.File = "lib/lib.oak" }), 2},
		{"another severity", with(first(), func(d *diagnostic.Diagnostic) { d.Severity = diagnostic.SeverityWarning }), 2},
		{"another note", with(first(), func(d *diagnostic.Diagnostic) { d.AddNote("only here") }), 2},
		{"other data", with(first(), func(d *diagnostic.Diagnostic) { d.Data = map[string]any{"counterexamples": []string{".None"}} }), 2},
		// The spliced library has a package and no file: its line 6 is
		// not the program's line 6.
		{"the same place in the spliced library", with(first(), func(d *diagnostic.Diagnostic) { d.Package = "std" }), 2},
	} {
		t.Run(tt.name, func(t *testing.T) {
			given := []*diagnostic.Diagnostic{first(), tt.second}
			kept := distinctDiagnostics(given)
			if len(kept) != tt.kept || kept[0] != given[0] {
				t.Fatalf("kept %d, want %d, the first among them", len(kept), tt.kept)
			}
			if len(given) != 2 || given[1] != tt.second {
				t.Fatalf("the list that was given changed")
			}
		})
	}

	// A diagnostic without a position names no text: two of them may be
	// about two places, and both are kept.
	unplaced := func() *diagnostic.Diagnostic {
		return diagnostic.NewDiagnosticWithCode(lsp.Range{}, "compiler", "OAK-C0000", "about the build")
	}
	if kept := distinctDiagnostics([]*diagnostic.Diagnostic{unplaced(), unplaced()}); len(kept) != 2 {
		t.Errorf("kept %d of two diagnostics without a position, want both", len(kept))
	}

	// The order is the order they were found in, and a list with nothing
	// said twice is returned as it is.
	a, b, c := diagnosticOnLine("OAK-C0301", "a", 1), diagnosticOnLine("OAK-C0301", "b", 2), diagnosticOnLine("OAK-C0301", "c", 3)
	if kept := distinctDiagnostics([]*diagnostic.Diagnostic{a, b, diagnosticOnLine("OAK-C0301", "a", 1), c, diagnosticOnLine("OAK-C0301", "b", 2)}); len(kept) != 3 || kept[0] != a || kept[1] != b || kept[2] != c {
		t.Errorf("kept %v, want a, b, c in that order", kept)
	}
	all := []*diagnostic.Diagnostic{a, b, c}
	if kept := distinctDiagnostics(all); len(kept) != 3 || &kept[0] != &all[0] {
		t.Errorf("a list with no repetition was copied")
	}
}

// The gate says a line once, to the sink and in the rejection, and judges
// every report of it: an assumption the manifest admits is noted on each
// report, so the list a phase keeps for the semantic model holds two equal
// reports and the model lists one.
func TestGateSaysOneLineOnceAndJudgesEveryReport(t *testing.T) {
	const module = "example.com/app"
	loop := func() *diagnostic.Diagnostic {
		d := diagnosticOnLine("OAK-D0103", "loop has no statically evident bound", 3)
		d.Severity, d.Package, d.File = diagnostic.SeverityWarning, module, "main.oak"
		return d
	}
	strict := func(admits ...string) *ModuleInfo {
		admitted := map[string]bool{}
		for _, code := range admits {
			admitted[code] = true
		}
		return &ModuleInfo{
			RootModule: module, RootPackage: module,
			ModuleProfiles: map[string]string{module: "strict"},
			ModuleAdmits:   map[string]map[string]bool{module: admitted},
		}
	}
	gate := func(found []*diagnostic.Diagnostic, info *ModuleInfo) (said []*diagnostic.Diagnostic, rejection *DiagnosticError) {
		comp := New().WithDiagnosticSink(func(d *diagnostic.Diagnostic) { said = append(said, d) })
		if err := comp.gate("discipline", found, info); err != nil && !errors.As(err, &rejection) {
			t.Fatalf("the gate returned %v", err)
		}
		return said, rejection
	}

	// Not admitted: the strict profile rejects for the line, once.
	found := []*diagnostic.Diagnostic{loop(), loop()}
	said, rejection := gate(found, strict())
	if len(said) != 1 || said[0] != found[0] {
		t.Errorf("the sink was told %d times, want the first report once", len(said))
	}
	if rejection == nil || len(rejection.Diagnostics) != 1 || rejection.Diagnostics[0] != found[0] {
		t.Errorf("want a rejection for the first report alone, got %v", rejection)
	}

	// Admitted: nothing rejects, each report says who admitted it, and
	// the two are still one line.
	found = []*diagnostic.Diagnostic{loop(), loop()}
	said, rejection = gate(found, strict("OAK-D0103"))
	if rejection != nil || len(said) != 1 {
		t.Errorf("an admitted assumption: told %d times, rejection %v; want once and none", len(said), rejection)
	}
	for i, d := range found {
		if !strings.Contains(d.PlainText(), "admitted by oak.mod (`admit OAK-D0103`)") {
			t.Errorf("report %d of the admitted assumption does not say so:\n%s", i, d.PlainText())
		}
	}
	if listed := distinctDiagnostics(found); len(listed) != 1 {
		t.Errorf("the model would list the admitted assumption %d times, want once", len(listed))
	}

	// An error and a warning of one line are two, in the order found;
	// the default profile rejects for the error alone.
	failed := func() *diagnostic.Diagnostic {
		d := loop()
		d.Severity = diagnostic.SeverityError
		return d
	}
	found = []*diagnostic.Diagnostic{loop(), failed(), loop(), failed()}
	said, rejection = gate(found, strict())
	if len(said) != 2 || said[0] != found[0] || said[1] != found[1] {
		t.Errorf("the sink was told %d times, want the warning and the error once each", len(said))
	}
	if rejection == nil || len(rejection.Diagnostics) != 2 || rejection.Diagnostics[0] != found[1] || rejection.Diagnostics[1] != found[0] {
		t.Errorf("want a rejection for the error and then the warning, got %v", rejection)
	}
	if _, rejection = gate([]*diagnostic.Diagnostic{loop(), failed(), loop(), failed()}, nil); rejection == nil || len(rejection.Diagnostics) != 1 {
		t.Errorf("the default profile: want a rejection for the error alone, got %v", rejection)
	}
}

// Each program is a generic function with one defect, instantiated at two
// types. A defect of the template's text is one diagnostic. A defect whose
// message names the specialization is one for each, and the two say which.
//
// `tip` is how many a compiler built from specification @ fe48464d
// reported. The nested binding was one because the two specializations
// shared the pattern, the anonymous record because the checker reports a
// written type once by its range (typechecker/value_types.go), and every
// other line was reported twice.
func TestOneDiagnosticForOneLineOfAGenericFunction(t *testing.T) {
	const shapes = "u8_ab: type = { a, b: u8 }\nAB: type = struct { a: u8, b: u8 }\n"
	for _, tt := range []struct {
		name, phase, code string
		source            string
		want, tip         int
		// strict is set for a warning: it is listed for a program the
		// default profile accepts, and rejects under the strict profile.
		strict bool
		// named is set where the message says which specialization it is
		// about: the type argument of each, however the name is spelled,
		// or the name where the message holds the argument elsewhere too.
		named []string
	}{
		{name: "nested binding pattern", phase: "patterns", code: "OAK-C0301", want: 1, tip: 1,
			source: "Opt[T]: type =\n  | Some: T\n  | None\npick[T]: (w: Opt[Opt[T]], d: T): T = w ? .Some(.Some(v)) => v | _ => d\nmain: (): i32 = pick[i32](.Some(.Some(1)), 2) + i32(pick[u8](.Some(.Some(u8(1))), u8(2)))\n"},
		{name: "anonymous record value", phase: "values", code: "OAK-T0901", want: 1, tip: 1,
			source: "hold[T]: (x: T): i32 {\n  r := { code: i32(200) }\n  r.code\n}\nmain: (): i32 = hold[u8](u8(1)) + hold[u16](u16(1))\n"},
		{name: "struct at a declared shape", phase: "values", code: "OAK-T1101", want: 1, tip: 2,
			source: shapes + "sum: (v: u8_ab): u8 = v.a + v.b\ntotal[T]: (x: T): u8 = sum(AB { a: 40, b: 2 })\nmain: (): i32 = i32(total[u8](u8(1))) + i32(total[u16](u16(1)))\n"},
		{name: "declared records compared", phase: "values", code: "OAK-T1103", want: 1, tip: 2,
			source: shapes + "same[T]: (x: T): Bool {\n  s: AB = AB { a: 1, b: 2 }\n  v: u8_ab = u8_ab { a: 1, b: 2 }\n  s == v\n}\nmain: (): i32 = (same[u8](u8(1)) && same[u16](u16(1))) ? 0 | 1\n"},
		{name: "view of a packed record's array", phase: "layout", code: "OAK-R0304", want: 1, tip: 2,
			source: "Wire: type = struct(packed) { tag: u8, words: [2]u32 }\ntotal: (v: []u32): u32 = v[0] + v[1]\nread[T]: (x: T): u32 {\n  w: Wire\n  w.tag = u8(1)\n  w.words = [u32(1), u32(2)]\n  total(view(&w.words))\n}\nmain: (): i32 = i32_bits_u32(read[u8](u8(1)) + read[u16](u16(1)))\n"},
		{name: "record template without a layout", phase: "layout", code: "OAK-R0305", want: 2, tip: 2, named: []string{"u8", "u16"},
			source: "Ring[T, N: u32]: type = struct { head: u32, buffer: [N]T }\nhold[T]: (x: T): u32 {\n  r: Ring[T, 0]\n  r.head = u32(1)\n  r.head\n}\nmain: (): i32 = i32_bits_u32(hold[u8](u8(1)) + hold[u16](u16(1)))\n"},
		{name: "local over the size limit", phase: "layout", code: "OAK-R0306", want: 2, tip: 2, named: []string{"big[u8]", "big[u16]"},
			source: "big[T]: (x: T): u32 {\n  a: [65536][65536][65536][65536]u8\n  u32(1)\n}\nmain: (): i32 = i32_bits_u32(big[u8](u8(1)) + big[u16](u16(1)))\n"},
		{name: "false static_assert", phase: "static_assert", code: "OAK-R0302", want: 2, tip: 2, named: []string{"u8", "u16"},
			source: "claim[T]: (x: T): u32 {\n  static_assert(size_of[u32]() == u32(5))\n  1\n}\nmain: (): i32 = i32_bits_u32(claim[u8](u8(1)) + claim[u16](u16(1)))\n"},
		{name: "layout query without a layout", phase: "static_assert", code: "OAK-R0303", want: 2, tip: 2, named: []string{"u8", "u16"},
			source: "Marker: type = struct { }\nsize[T]: (x: T): u32 = size_of[Marker]()\nmain: (): i32 = i32_bits_u32(size[u8](u8(1)) + size[u16](u16(1)))\n"},
		{name: "owner used during a span", phase: "borrowcheck", code: "OAK-B0102", want: 1, tip: 2,
			source: "clash[T]: (x: T): u8 {\n  buf: [16]u8\n  writer: [*]u8 = span(&buf)\n  value: u8 = buf[0]\n  writer[0] = value\n  value\n}\nmain: (): i32 = i32(clash[u8](u8(1))) + i32(clash[u16](u16(1)))\n"},
		{name: "stack recursion", phase: "discipline", code: "OAK-D0101", want: 2, tip: 2, named: []string{"u8", "u16"},
			source: "f[T]: (x: T, n: i32): i32 { 1 + f[T](x, n) }\nmain: (): i32 = f[u8](u8(1), 0) + f[u16](u16(1), 0)\n"},
		{name: "tail recursion obligation", phase: "discipline", code: "OAK-D0102", want: 2, tip: 2, strict: true, named: []string{"u8", "u16"},
			source: "f[T]: (x: T, n: i32): i32 { g[T](x, n, n) }\ng[T]: (x: T, m: i32, k: i32): i32 { f[T](x, m) }\nmain: (): i32 = f[u8](u8(1), 0) + f[u16](u16(1), 0)\n"},
		{name: "unbounded loop", phase: "discipline", code: "OAK-D0103", want: 2, tip: 2, strict: true, named: []string{"u8", "u16"},
			source: "spin[T]: (x: T): i32 {\n  i: i32 = 0\n  while true {\n    i = i + 1\n  }\n  i\n}\nmain: (): i32 = spin[u8](u8(1)) + spin[u16](u16(1))\n"},
		{name: "forbidden effect", phase: "effects", code: "OAK-E0101", want: 2, tip: 2, named: []string{"u32", "u8"},
			source: "sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern(\"putchar\")\nghot[T]: (x: T): i32 forbids { Os.Syscall } = i32(sys(c.Int(33)))\nmain: (): i32 = ghot(u32(1)) + ghot(u8(1))\n"},
		{name: "undefined name", phase: "typecheck", code: "OAK-T1001", want: 1, tip: 2,
			source: "lost[T]: (x: T): u32 = missing + 1\nmain: (): i32 = i32_bits_u32(lost[u8](u8(1)) + lost[u16](u16(1)))\n"},
		{name: "mismatched initializer", phase: "typecheck", code: "OAK-T1101", want: 1, tip: 2,
			source: "bad[T]: (x: T): u32 {\n  y: u32 = true\n  1\n}\nmain: (): i32 = i32_bits_u32(bad[u8](u8(1)) + bad[u16](u16(1)))\n"},
		{name: "return type of the specialization", phase: "typecheck", code: "OAK-T1101", want: 2, tip: 2, named: []string{"u8", "u16"},
			source: "keep: (n: u32): u32 = n\ndrop[T]: (x: T, n: u32): () { keep(n) }\nmain: (): i32 {\n  drop[u8](u8(1), u32(2))\n  drop[u16](u16(1), u32(2))\n  0\n}\n"},
		{name: "redundant arm", phase: "typecheck", code: "OAK-T0202", want: 1, tip: 2, strict: true,
			source: "choose[T]: (y: T, x: Bool): i32 = x ?\n  | _ => 1\n  | true => 2\nmain: (): i32 = choose[u8](u8(1), true) + choose[u16](u16(1), false)\n"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			held := New().WithSource("once.oak", tt.source).WithCodegenChecks()
			count := func(where string, diagnostics []*diagnostic.Diagnostic) {
				t.Helper()
				var lines []string
				for _, d := range diagnostics {
					if d != nil && d.Code == tt.code {
						lines = append(lines, d.PlainText())
					}
				}
				if len(lines) != tt.want {
					t.Fatalf("%s: %d %s, want %d (the tip: %d):\n%s", where, len(lines), tt.code, tt.want, tt.tip, strings.Join(lines, "\n"))
				}
				// Two reports of one line are two only if they differ,
				// and they differ in the specialization they name.
				seen := map[string]bool{}
				for _, line := range lines {
					if seen[line] {
						t.Fatalf("%s: the same lines twice:\n%s", where, line)
					}
					seen[line] = true
				}
				for _, argument := range tt.named {
					naming := 0
					for _, line := range lines {
						if strings.Contains(line, argument) {
							naming++
						}
					}
					if naming != 1 {
						t.Fatalf("%s: %d of the lines name the specialization at %s, want one:\n%s", where, naming, argument, strings.Join(lines, "\n"))
					}
				}
			}
			rejected := func(where string, err error) {
				t.Helper()
				var refused *DiagnosticError
				if !errors.As(err, &refused) || refused.Phase != tt.phase {
					t.Fatalf("%s: want a rejection by the %s phase, got %v", where, tt.phase, err)
				}
				count(where, refused.Diagnostics)
			}
			if tt.strict {
				// A warning: listed for the program the default profile
				// accepts, and what the strict profile rejects it for.
				model, err := held.SemanticModel().Get()
				if err != nil {
					t.Fatalf("the default profile refuses the program: %v", err)
				}
				count("the model's list", model.Diagnostics)
				_, err = held.WithProfile("strict").Check().Get()
				rejected("strict", err)
				return
			}
			_, err := held.Check().Get()
			rejected("the check `oak vet` runs", err)
			_, err = New().WithSource("once.oak", tt.source).EmitC().Get()
			rejected("EmitC", err)
		})
	}
}

// The rule holds for any number of specializations, and in a package as in
// a single source: there the tokens of every specialization name the
// template's file, so the lines were equal before as well.
func TestOneDiagnosticForManySpecializations(t *testing.T) {
	var calls []string
	for _, typ := range []string{"u8", "u16", "u32", "u64", "i8"} {
		calls = append(calls, fmt.Sprintf("lib.bad(%s(1))", typ))
	}
	root := writeModule(t, map[string]string{
		"oak.mod":     helloManifest,
		"lib/lib.oak": "package lib\n\npub bad[T]: (x: T): u32 {\n  y: u32 = true\n  1\n}\n",
		"main.oak":    "package main\n\nlib := import(\"example.com/hello/lib\")\n\nmain: (): i32 = i32_bits_u32(" + strings.Join(calls, " + ") + ")\n",
	})
	_, err := New().WithPackageDir(root).Check().Get()
	var refused *DiagnosticError
	if !errors.As(err, &refused) || refused.Phase != "typecheck" {
		t.Fatalf("want a rejection by the typecheck phase, got %v", err)
	}
	if len(refused.Diagnostics) != 1 || !strings.HasSuffix(refused.Diagnostics[0].File, "lib/lib.oak") || !strings.Contains(refused.Diagnostics[0].Title, "variable y: expected type u32, got Bool") {
		t.Fatalf("want the one line of lib/lib.oak once for five specializations, got:\n%v", err)
	}
}
