package compiler

import (
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// Every diagnostic of the build pipeline has a code of a family
// (docs/spec/15-diagnostics.md section 2.1). The assembler stitcher, the
// native backend and the derived codecs report under the sources "asm",
// "native" and "codec", which belonged to no family: what they reported
// without a code printed `OAK-0000`.

// aCode is the shape of a code: `OAK-`, the family letter, four digits.
var aCode = regexp.MustCompile(`^OAK-[A-Z][0-9]{4}$`)

// A function declared without a definition, which no asm unit provides, was
// refused with `OAK-0000`: its source, "asm", belonged to no family, so the
// fallback had no family letter. It has a code of its own
// (docs/spec/94-assembler.md section 2).
func TestMissingDefinitionHasACode(t *testing.T) {
	found := false
	for _, d := range refusal(t, "missing definition", New().WithSource("missing.oak", "add: (a: u32, b: u32): u32\nmain: (): i32 = 0\n")) {
		if !aCode.MatchString(d.Code) {
			t.Errorf("%q is not a code: %s", d.Code, d.PlainText())
		}
		if !strings.Contains(d.Message, "declared without a definition") {
			continue
		}
		found = true
		if d.Code != CodeMissingDefinition || d.Category != diagnostic.CategoryCompiler || d.Severity != diagnostic.SeverityError {
			t.Errorf("want error %s of the compiler category, got %s %s [%s]", CodeMissingDefinition, d.Severity, d.Code, d.Category)
		}
		if !d.HasPosition() || d.Range.Start.Line != 0 || d.Range.Start.Character != 0 {
			t.Errorf("want the diagnostic at the declaration, 1:1, got %s", d.PlainText())
		}
		if want := "error[" + CodeMissingDefinition + "]: "; !strings.HasPrefix(d.PlainText(), want) {
			t.Errorf("want %q first, got %s", want, d.PlainText())
		}
	}
	if !found {
		t.Errorf("the missing definition was not reported")
	}
}

// What the assembler stitcher reports without a code of its own carries
// the fallback of the compiler family, not `OAK-0000`, and whatever it
// reports is a code (docs/spec/15-diagnostics.md section 2.1). The unit is
// arm64, so the target is pinned for the stitcher to reach it on any host.
func TestStitcherReportsCarryACode(t *testing.T) {
	diagnostics := refusal(t, "orphan unit", New().WithSource("nodecl.oak", "main: (): i32 = 0\n").
		WithAsmUnit("orphan.arm64.oakasm", "orphan: (x: u32) -> u32 = {\n  bind w0 = x\n  ret\n}\n").
		WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}))
	found := false
	for _, d := range diagnostics {
		if !aCode.MatchString(d.Code) {
			t.Errorf("%q is not a code: %s", d.Code, d.PlainText())
		}
		if strings.Contains(d.Message, "has no Oak declaration") {
			found = true
			if d.Code != string(diagnostic.CodeCompilerGeneric) || d.Category != diagnostic.CategoryCompiler {
				t.Errorf("want the compiler fallback %s, got %s [%s]", diagnostic.CodeCompilerGeneric, d.Code, d.Category)
			}
		}
	}
	if !found {
		t.Errorf("the orphan unit was not reported: %v", diagnostics)
	}
}

// The layout report of a derived Binary codec carries its code through a
// constant, like every other code, and is of the compiler category: its
// source, "codec", belonged to no family (docs/spec/71-codecs.md section
// 22).
func TestCodecLayoutReportIsOfTheCompilerFamily(t *testing.T) {
	model, err := New().WithSource("layout.oak", binaryCodecProgram).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	found := false
	for _, d := range model.Diagnostics {
		if d == nil || d.Code != CodeCodecLayout {
			continue
		}
		found = true
		if d.Category != diagnostic.CategoryCompiler || d.Severity != diagnostic.SeverityInformation {
			t.Errorf("want information of the compiler category, got %s [%s]: %s", d.Severity, d.Category, d.PlainText())
		}
	}
	if !found {
		t.Errorf("no layout report with the code %s", CodeCodecLayout)
	}
}
