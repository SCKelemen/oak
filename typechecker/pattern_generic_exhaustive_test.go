package typechecker

import (
	"strings"
	"testing"
)

// TestNestedPatternOverGenericPayloadIsCheckedForExhaustiveness checks
// OAK-T0201 under a generic instance's payload spelled as a type
// application (`Wrap: Box[Bool]`). The coverage analysis re-parsed the
// stored spelling `Box[Bool]` as one name with no variants, judged the
// nested pattern invalid, gave up as unreliable, and accepted a match that
// covers one value of the type (review: adt-patterns-records F3).
func TestNestedPatternOverGenericPayloadIsCheckedForExhaustiveness(t *testing.T) {
	input := "Box[T]: type =\n  | Put: T\n  | Nil\n\nEnvelope[T]: type =\n  | Wrap: Box[Bool]\n  | Other: T\n\n" +
		"f: (e: Envelope[i32]): i32 {\n  r: i32 = 0\n  e ?\n    | .Wrap(.Put(true)) -> { r = 1 }\n  r\n}\n\n" +
		"main: (): i32 {\n  a: Envelope[i32] = .Wrap(.Nil)\n  f(a) + 40\n}\n"
	tc := setupTypeChecker(input)
	tc.CheckProgram(parseProgram(input))
	found := false
	for _, d := range tc.Diagnostics() {
		if d.Code == CodeMatchNonExhaustive && strings.Contains(d.Message, "not exhaustive") {
			found = true
		}
	}
	if !found {
		t.Fatalf("want %s for the one-arm match, got %v", CodeMatchNonExhaustive, tc.Errors())
	}
}
