package asm

import (
	"strings"
	"testing"
)

// A theorem's parameters and a large local array read whole are built
// leaf by leaf too, and are held to the bound a zero value is
// (zeroValueLeaves, docs/spec/125-verification.md section 4.3): the
// decider declines such a theorem with the type and the bound before it
// allocates, and decides the same theorem over a small type.
func TestParametersAndWholeReadsAreHeldToTheZeroValueBound(t *testing.T) {
	const huge = "[65536][65536][65536][65536]u8"
	for name, tt := range map[string]struct {
		source, size, small, reason string
	}{
		// bindAggregateParams built every leaf of the parameter and noted
		// the tag domain of every union inside it, element by element.
		"an array parameter": {
			source: `claim: theorem (a: SIZE) { a[0][0][0][0] == a[0][0][0][0] }`,
			size:   huge, small: "[2][2][2][2]u8",
			reason: "parameter a: a value of " + huge + " with more than 16777216 leaves",
		},
		"a sum parameter with a huge payload": {
			source: `
Big: type =
  | Has: SIZE
  | Not

claim: theorem (b: Big) { (b ? | .Has(cells) => u8(0) | .Not => u8(0)) == u8(0) }
`,
			size: huge, small: "[2][2][2][2]u8",
			reason: "parameter b: a value of Big with more than 16777216 leaves",
		},
		// A large owned array is span memory, not leaves (2^25 bytes are
		// declared at no cost); copying it read every element whole
		// (localSpanValue).
		"a large local read whole": {
			source: `
probe: (): u8 {
  a: SIZE
  b: SIZE = a
  b[0]
}

claim: theorem (x: u8) { probe() + x == x }
`,
			size: "[33554432]u8", small: "[128]u8",
			reason: "reading a whole: a value of [33554432]u8 with more than 16777216 leaves",
		},
	} {
		t.Run(name, func(t *testing.T) {
			functions, decls := zeroBoundFixture(t, strings.ReplaceAll(tt.source, "SIZE", tt.size))
			declined := DecideTheoremWith(functions["claim"], functions, nil, decls)
			if declined.Kind != DecisionUndecided || !strings.Contains(declined.Message, tt.reason) {
				t.Fatalf("over the bound: %v (%s), want undecided with %q", declined.Kind, declined.Message, tt.reason)
			}
			functions, decls = zeroBoundFixture(t, strings.ReplaceAll(tt.source, "SIZE", tt.small))
			if small := DecideTheoremWith(functions["claim"], functions, nil, decls); small.Kind != DecisionProven {
				t.Fatalf("with a small type: %v (%s), want proven", small.Kind, small.Message)
			}
		})
	}
}

// spanReadLeaves counts what materialized builds: the elements of every
// span-backed array inside a value, saturating one past the bound.
func TestSpanReadLeavesCountsWhatMaterializedBuilds(t *testing.T) {
	u8 := &oakType{kind: oakScalar, width: 8}
	span := func(name string, length int64) *oakValue {
		return &oakValue{typ: &oakType{kind: oakArray, elem: u8, length: length}, span: name}
	}
	record := &oakType{kind: oakRecord, name: "R"}
	for name, tt := range map[string]struct {
		value *oakValue
		want  uint64
	}{
		"no span":      {&oakValue{typ: u8, scalar: constTerm(0, 8)}, 0},
		"a span":       {span("s", 4096), 4096},
		"two in a row": {&oakValue{typ: record, fields: map[string]*oakValue{"a": span("r.a", 100), "b": span("r.b", 28), "n": {typ: u8, scalar: constTerm(1, 8)}}}, 128},
		"a huge span":  {span("s", 1<<40), zeroValueLeaves + 1},
		"two at bound": {&oakValue{typ: record, fields: map[string]*oakValue{"a": span("r.a", zeroValueLeaves), "b": span("r.b", zeroValueLeaves)}}, zeroValueLeaves + 1},
		"a nil value":  {nil, 0},
	} {
		if got := spanReadLeaves(tt.value); got != tt.want {
			t.Errorf("%s: spanReadLeaves = %d, want %d", name, got, tt.want)
		}
	}
}
