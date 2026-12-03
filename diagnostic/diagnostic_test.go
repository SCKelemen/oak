package diagnostic

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lsp"
)

func testRange(line, start, end int) lsp.Range {
	return lsp.Range{
		Start: lsp.Position{Line: line, Character: start},
		End:   lsp.Position{Line: line, Character: end},
	}
}

func TestDiagnosticConstructorProvidesStableCodeAndPrimaryLabel(t *testing.T) {
	rng := testRange(2, 4, 7)
	d := NewDiagnostic(rng, "typechecker", "undefined variable `foo`")

	if d.Code != string(CodeTypeGeneric) {
		t.Fatalf("expected %s, got %s", CodeTypeGeneric, d.Code)
	}
	if d.Category != CategoryType {
		t.Fatalf("expected type category, got %q", d.Category)
	}
	if d.Title != "undefined variable `foo`" || d.Message != d.Title {
		t.Fatalf("title/message compatibility not preserved: %#v", d)
	}
	if len(d.Labels) != 1 || d.Labels[0].Style != LabelPrimary || d.Labels[0].Range != rng {
		t.Fatalf("expected one primary label at diagnostic range, got %#v", d.Labels)
	}
	if err := d.Validate(); err != nil {
		t.Fatalf("new diagnostic should be well formed: %v", err)
	}
}

func TestDiagnosticSupportsSecondaryContextNotesAndHelp(t *testing.T) {
	primary := testRange(1, 3, 8)
	secondary := testRange(0, 0, 5)
	d := NewDiagnosticWithCode(primary, "borrow", "OAK-B0001", "view escapes its backing storage")
	d.SetPrimary(primary, "returned view escapes here")
	d.AddSecondary(secondary, "backing storage ends here")
	d.AddNote("the view does not own the referenced bytes")
	d.AddHelp("return an owned value or keep the backing storage alive")

	if err := d.Validate(); err != nil {
		t.Fatalf("structured diagnostic should be well formed: %v", err)
	}

	text := d.PlainText()
	for _, want := range []string{
		"error[OAK-B0001]: 2:4: view escapes its backing storage",
		"primary: returned view escapes here",
		"secondary: backing storage ends here",
		"note: the view does not own the referenced bytes",
		"help: return an owned value or keep the backing storage alive",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("PlainText() missing %q:\n%s", want, text)
		}
	}
}

func TestSetPrimaryKeepsExactlyOnePrimary(t *testing.T) {
	d := NewDiagnostic(testRange(0, 0, 1), "parser", "unexpected token")
	d.AddSecondary(testRange(0, 2, 3), "expression started here")
	d.SetPrimary(testRange(1, 4, 5), "parser stopped here")

	primary := 0
	secondary := 0
	for _, label := range d.Labels {
		switch label.Style {
		case LabelPrimary:
			primary++
		case LabelSecondary:
			secondary++
		}
	}
	if primary != 1 || secondary != 1 {
		t.Fatalf("expected one primary and one secondary label, got primary=%d secondary=%d", primary, secondary)
	}
	if err := d.Validate(); err != nil {
		t.Fatalf("diagnostic should remain well formed: %v", err)
	}
}

func TestValidateRejectsMissingStableIdentityOrPrimaryCause(t *testing.T) {
	d := &Diagnostic{Title: "broken", Severity: SeverityError}
	if err := d.Validate(); err == nil {
		t.Fatal("expected missing code to be rejected")
	}

	d.Code = "OAK-I9999"
	if err := d.Validate(); err == nil {
		t.Fatal("expected missing primary label to be rejected")
	}
}

// A renderer spells the names the compiler made as the source spells them,
// and it is handed a decoder for that. What it prints of a diagnostic is
// the place and the texts. The place is a file's name, and a file may be
// called `a__b.oak`, which reads as an internal name and is none: the
// decoder was run over the whole line, so `oak vet` named a file that does
// not exist. Only the texts are spelled (docs/spec/15-diagnostics.md
// sections 4 and 10).
func TestRenderedSpellsTheTextsAndNeverThePlace(t *testing.T) {
	spell := func(text string) string { return strings.ReplaceAll(text, "a__b", "a.b") }
	d := NewDiagnosticWithCode(testRange(0, 13, 14), "typechecker", "OAK-T1001", "undefined variable: a__b")
	d.File = "src/a__b.oak"
	d.SetPrimary(d.Range, "a__b is read here")
	d.AddNote("a__b is no member")
	d.AddHelp("declare a__b")
	want := "error[OAK-T1001]: src/a__b.oak:1:14: undefined variable: a.b\n" +
		"  = primary: a.b is read here\n" +
		"  = note: a.b is no member\n" +
		"  = help: declare a.b"
	if got := d.Rendered(spell); got != want {
		t.Errorf("Rendered:\n%s\nwant:\n%s", got, want)
	}
	if got, plain := d.Rendered(nil), d.PlainText(); got != plain || !strings.Contains(plain, "undefined variable: a__b") {
		t.Errorf("Rendered(nil) = %q, PlainText() = %q: want the texts as they are", got, plain)
	}
}

// A diagnostic that quotes a name as the program wrote it says so, and no
// renderer spells its texts: the identifier a program may not write
// (`utf8__valid`, OAK-M0108) is spelled like the internal name of a member
// of another package, and was printed as `utf8.valid`, which the program
// does not hold.
func TestADiagnosticAsWrittenIsNotSpelled(t *testing.T) {
	spell := func(text string) string { return strings.ReplaceAll(text, "utf8__valid", "utf8.valid") }
	d := NewDiagnosticWithCode(testRange(0, 0, 11), "compiler", "OAK-M0108", `identifier "utf8__valid" contains the reserved sequence __`)
	d.File = "utf8__valid.oak"
	d.AddNote("utf8__valid is what the file wrote")
	if got := d.Spelled("utf8__valid", spell); got != "utf8.valid" {
		t.Errorf("Spelled = %q: a diagnostic that does not say AsWritten is spelled", got)
	}
	d.AsWritten = true
	want := "error[OAK-M0108]: utf8__valid.oak:1:1: identifier \"utf8__valid\" contains the reserved sequence __\n" +
		"  = note: utf8__valid is what the file wrote"
	if got := d.Rendered(spell); got != want {
		t.Errorf("Rendered:\n%s\nwant:\n%s", got, want)
	}
	if got := d.Spelled("utf8__valid", spell); got != "utf8__valid" {
		t.Errorf("Spelled = %q, want the text as the program wrote it", got)
	}
}
