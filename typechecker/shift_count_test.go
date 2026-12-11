package typechecker

import (
	"strings"
	"testing"
)

// A constant shift count is checked against the operand width whatever
// its spelling: a bare literal, arithmetic over literals, or a builtin
// fixed-width conversion of either (docs/spec/10-syntax.md §3b). A count
// that reads a name stays a run-time check.
func TestConstantShiftCountSpellings(t *testing.T) {
	for _, test := range []struct {
		name, source string
	}{
		{"a bare literal", `f: (): u8 = u8(1) << 8`},
		{"a conversion", `f: (): u8 = u8(1) << u8(8)`},
		{"arithmetic", `f: (): u8 = u8(1) << (4 + 4)`},
		{"a conversion of arithmetic", `f: (): u8 = u8(1) << u8(4 + 4)`},
	} {
		t.Run(test.name, func(t *testing.T) {
			checker := setupTypeChecker(test.source)
			checker.CheckProgram(parseProgram(test.source))
			if findDiagnosticByCode(checker, CodeShiftCountRange) == nil {
				t.Fatalf("want %s, got %v", CodeShiftCountRange, checker.Errors())
			}
		})
	}
}

func TestConstantShiftCountsBelowTheWidthAreAccepted(t *testing.T) {
	for _, test := range []struct {
		name, source string
	}{
		{"a variable", `f: (n: u8): u8 = u8(1) << n`},
		{"a conversion", `f: (): u8 = u8(1) << u8(7)`},
		{"arithmetic", `f: (): u8 = u8(1) << (3 + 4)`},
	} {
		t.Run(test.name, func(t *testing.T) {
			checker := setupTypeChecker(test.source)
			checker.CheckProgram(parseProgram(test.source))
			if errs := checker.Errors(); len(errs) != 0 {
				t.Fatalf("a count below the width is refused: %v", errs)
			}
		})
	}
}

func TestConstantShiftCountErrorNamesTheCountAndWidth(t *testing.T) {
	checker := setupTypeChecker(`f: (): u8 = u8(1) << (4 + 4)`)
	checker.CheckProgram(parseProgram(`f: (): u8 = u8(1) << (4 + 4)`))
	if got := strings.Join(checker.Errors(), "\n"); !strings.Contains(got, "shift count 8 out of range for u8 (width 8)") {
		t.Fatalf("errors %q do not name the folded count and width", got)
	}
}
