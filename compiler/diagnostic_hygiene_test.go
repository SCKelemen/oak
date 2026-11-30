package compiler

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
)

// Two properties every diagnostic has, whatever it reports, checked over
// the diagnostic corpus (testdata/diagnostics): an error names a place in
// the source (docs/spec/15-diagnostics.md section 10), and no diagnostic
// prints text of the compiler's own in place of what the source says
// (section 4).

// corpusRejections compiles every case of the diagnostic corpus, as
// TestDiagnosticCorpus does, and returns the diagnostics each was rejected
// with, by file name.
func corpusRejections(t *testing.T) map[string][]*diagnostic.Diagnostic {
	t.Helper()
	root := filepath.Join("testdata", "diagnostics")
	entries, err := os.ReadDir(root)
	if err != nil {
		t.Fatal(err)
	}
	rejections := map[string][]*diagnostic.Diagnostic{}
	for _, entry := range entries {
		name := entry.Name()
		match := diagnosticCorpusName.FindStringSubmatch(name)
		if entry.IsDir() || match == nil {
			continue
		}
		source, err := os.ReadFile(filepath.Join(root, name))
		if err != nil {
			t.Fatal(err)
		}
		comp := New().WithSource(filepath.ToSlash(filepath.Join("testdata", "diagnostics", name)), string(source)).WithPackageName("diagnostic")
		if match[diagnosticCorpusName.SubexpIndex("strict")] != "" {
			comp = comp.WithProfile("strict")
		}
		_, err = comp.EmitC().Get()
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			// TestDiagnosticCorpus reports a case that is not rejected
			// with diagnostics.
			continue
		}
		rejections[name] = rejected.Diagnostics
	}
	if len(rejections) == 0 {
		t.Fatal("no case of the diagnostic corpus was rejected with diagnostics")
	}
	return rejections
}

// positionlessErrors are the errors that name no line and column, each with
// the reason. Every other error is about something the source says, and
// says where.
var positionlessErrors = map[string]string{
	CodeEntryPointMissing: "the root package declares no main: there is no declaration to point at, and the diagnostic names the file",
}

// TestDiagnosticCorpusErrorsNameAPlace fails on an error without a
// position. The re-run of the review found two: OAK-E0105 for a field
// assignment, whose statement the position projection had no case for, and
// any error at the first token of a file, because line 1, column 1 was
// read as "no position".
func TestDiagnosticCorpusErrorsNameAPlace(t *testing.T) {
	for code, reason := range positionlessErrors {
		if reason == "" {
			t.Errorf("%s is listed as an error without a position, with no reason", code)
		}
	}
	checked := 0
	for name, diagnostics := range corpusRejections(t) {
		for _, d := range diagnostics {
			if d == nil || d.Severity != diagnostic.SeverityError {
				continue
			}
			checked++
			if !d.HasPosition() {
				if positionlessErrors[d.Code] == "" {
					t.Errorf("%s: %s names no place in the source: %s", name, d.Code, d.PlainText())
				}
				continue
			}
			line, column := d.Range.Start.Line+1, d.Range.Start.Character+1
			if line < 1 || column < 1 {
				t.Errorf("%s: %s is at line %d, column %d, which no source has: %s", name, d.Code, line, column, d.PlainText())
			}
			// The position is printed: at line 1, column 1 it was not.
			if at := fmt.Sprintf("]: %d:%d: ", line, column); d.File == "" && !strings.Contains(d.PlainText(), at) {
				t.Errorf("%s: %s is at %d:%d and is printed without it: %s", name, d.Code, line, column, d.PlainText())
			}
		}
	}
	if checked == 0 {
		t.Fatal("the diagnostic corpus produced no error")
	}
}

// internalText finds what a diagnostic must not print: a name with two
// adjacent underscores, which only the compiler can spell (modules.Reserved:
// package-qualified names, specialization symbols, generated locals), and a
// formatting verb that had no value ("%!s(<nil>)").
func internalText(rendered string) string {
	for _, marker := range []string{modules.Separator, "%!"} {
		if strings.Contains(rendered, marker) {
			return marker
		}
	}
	return ""
}

// TestDiagnosticCorpusPrintsNoInternalText renders every diagnostic of the
// corpus as the commands print it and fails on internal text. The re-run of
// the review found "expected __oak_spec__Idx__Thread__, got Idx_Thread" for
// an instance whose customary symbol a user type holds, and "expected Fail,
// got %!s(<nil>)" for a payload that did not check.
func TestDiagnosticCorpusPrintsNoInternalText(t *testing.T) {
	checked := 0
	for name, diagnostics := range corpusRejections(t) {
		for _, d := range diagnostics {
			if d == nil {
				continue
			}
			checked++
			rendered := modules.DemangleText(d.PlainText())
			if marker := internalText(rendered); marker != "" {
				t.Errorf("%s: %s prints internal text (%q): %s", name, d.Code, marker, rendered)
			}
		}
	}
	if checked == 0 {
		t.Fatal("the diagnostic corpus produced no diagnostic")
	}
}

// An instance of a generic declaration whose customary symbol is taken has
// a symbol no program can write, `__oak_spec__Idx__Thread__`
// (docs/spec/20-types.md section 11.2). A message that names the instance
// spells it as the source does, `Idx[Thread]`
// (docs/spec/15-diagnostics.md section 4).
func TestInstanceWithATakenSymbolIsSpelledAsTheSourceWritesIt(t *testing.T) {
	for _, tt := range []struct{ name, src, want string }{
		{
			name: "record instance",
			src: `Thread: type = struct { id: u8 }
Idx[P]: type = struct { raw: u32 }
Idx_Thread: type = struct { a: u8, b: u8 }
take: (i: Idx[Thread]): u32 = i.raw

main: (): i32 {
  fake: Idx_Thread = Idx_Thread { a: 1, b: 2 }
  _ = take(fake)
  0
}
`,
			want: "error[OAK-T1101]: 8:12: [type error] argument 1: expected Idx[Thread], got Idx_Thread",
		},
		{
			name: "refinement instance",
			src: `IrqId[N: u32]: type = u16 where value < N
IrqId_4: type = u16 where value < u16(1000)
Table: type = struct { slots: [4]u8, spare: [4]u8 }
at: (t: Table, i: IrqId[4]): u8 = t.slots[i]

main: (): i32 {
  t: Table = Table { slots: [0, 0, 0, 0], spare: [61, 62, 63, 64] }
  i32(at(t, IrqId_4(u16(7))))
}
`,
			want: "error[OAK-T1101]: 8:20: [type error] argument 2: expected IrqId[4], got IrqId_4",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			_, err := New().WithSource("instance.oak", tt.src).Check().Get()
			if err == nil {
				t.Fatal("the program checked; want the mismatch")
			}
			if rendered := err.Error(); !strings.Contains(rendered, tt.want) || internalText(rendered) != "" {
				t.Fatalf("want %q and no internal text:\n%s", tt.want, rendered)
			}
		})
	}
}

// A payload that does not check has said why. The mismatch of the payload
// against the variant's type was reported after it all the same, with the
// type the payload does not have printed as a formatting verb without its
// value: "variant Err payload: expected Fail, got %!s(<nil>)". One cause is
// one diagnostic (docs/spec/15-diagnostics.md section 9), and a payload of
// another type is still a mismatch.
func TestFailedPayloadIsReportedOnce(t *testing.T) {
	const types = "Result[T, E]: type = | Ok: T | Err: E\nFail: type = | Bad | Worse\n"
	for _, tt := range []struct {
		name, payload string
		want          []string // code and title of each diagnostic
	}{
		{"payload that names no variant", ".Missing", []string{"OAK-T1401 [type error] variant Missing not found in ADT Fail"}},
		{"payload that names nothing", "missing", []string{"OAK-T1001 [type error] undefined variable: missing"}},
		{"payload of another type", "u32(7)", []string{"OAK-T1101 [type error] variant Err payload: expected Fail, got u32"}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			src := types + "half: (x: u32): Result[u32, Fail] = x % 2 == 0 ? .Ok(x / 2) | .Err(" + tt.payload + ")\n\nmain: (): i32 = 0\n"
			_, err := New().WithSource("payload.oak", src).Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || rejected.Phase != "typecheck" {
				t.Fatalf("Check = %v, want a rejection by the type checker", err)
			}
			var got []string
			for _, d := range rejected.Diagnostics {
				got = append(got, d.Code+" "+d.Title)
				if !d.HasPosition() || d.Range.Start.Line != 2 {
					t.Errorf("%s is not on line 3: %s", d.Code, d.PlainText())
				}
			}
			if strings.Join(got, "\n") != strings.Join(tt.want, "\n") || internalText(rejected.Error()) != "" {
				t.Fatalf("diagnostics:\n%s\nwant:\n%s", strings.Join(got, "\n"), strings.Join(tt.want, "\n"))
			}
		})
	}
}

// A constructor or a conversion called with no argument has no argument to
// be reported at. It was reported with no node, and so with no position:
// "error[OAK-T1201]: [type error] primitive constructor u32 expects 1
// argument, got 0". It is reported at the call.
func TestCallWithoutArgumentsIsReportedAtTheCall(t *testing.T) {
	for _, tt := range []struct{ name, src, want string }{
		{"primitive constructor", "main: (): i32 = i32(u32())\n", "error[OAK-T1201]: 1:24: [type error] primitive constructor u32 expects 1 argument, got 0"},
		{"narrowing function", "main: (): i32 = i32(u8_trunc_u32())\n", "error[OAK-T1201]: 1:33: [type error] narrowing function u8_trunc_u32 expects 1 argument, got 0"},
		{"castable constructor", "main: (): i32 {\n  s: string = string()\n  0\n}\n", "error[OAK-T1201]: 2:21: [type error] Castable constructor string expects 1 argument, got 0"},
		// With arguments it is reported at the first, as it was.
		{"two arguments", "main: (): i32 = i32(u32(1, 2))\n", "error[OAK-T1201]: 1:25: [type error] primitive constructor u32 expects 1 argument, got 2"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			_, err := New().WithSource("call.oak", tt.src).Check().Get()
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("Check = %v, want %q", err, tt.want)
			}
		})
	}
}
