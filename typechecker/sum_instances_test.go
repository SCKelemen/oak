package typechecker

import (
	"slices"
	"strings"
	"testing"
)

// A generic sum is a template: the payloads of an instance are the
// declaration's payload expressions under the instance's arguments, at any
// depth (docs/spec/20-types.md §11.2). The review found the declaration's
// own payload recorded as an instance, Box[T], and emitted as `oak_T Put;`
// (adt-patterns-records F5).

const nestedPayloadDeclarations = `
Pair[A, B]: type = struct { a: A, b: B }
Ring[T, N: u32]: type = struct { buffer: [N]T, count: u32 }
Under[L: u8]: type = u8 where value < L
Box[T]: type = Put: T | Nil
Envelope[T]: type = Wrap: Box[T] | Empty
Holder[T]: type = Has: Pair[T, u8] | None
Deep[T]: type = D: Envelope[Box[Pair[T, u8]]] | E
Flip[A, B]: type = F: Pair[B, A] | N
Arr[T]: type = Many: [4]T | Few
Seq[T]: type = Items: []Box[T] | Bare
Fn[T]: type = Apply: (T) -> Box[T] | Skip
Tree[T]: type = Leaf: T | Node: []Tree[T]
Slot[T]: type = S: Ring[T, 4] | Free
Capped[T]: type = Val: Under[50] | Raw: T
`

// payloadSpellings lists "Variant: payload" for each variant of typ that
// has a payload.
func payloadSpellings(t *testing.T, tc *TypeChecker, typ Type) []string {
	t.Helper()
	_, variants, _, ok := tc.ADTVariantsOf(typ)
	if !ok {
		t.Fatalf("%s has no variants", typ)
	}
	var out []string
	for _, variant := range variants {
		if variant.Payload != nil {
			out = append(out, variant.Name+": "+variant.Payload.String())
		}
	}
	return out
}

func TestInstancePayloadIsSubstitutedAtAnyDepth(t *testing.T) {
	uses := map[string][]string{
		"Envelope[u8]":  {"Wrap: Box[u8]"},
		"Holder[u16]":   {"Has: Pair_u16_u8"},
		"Deep[u16]":     {"D: Envelope[Box[Pair_u16_u8]]"},
		"Flip[u8, u16]": {"F: Pair_u16_u8"},
		"Arr[u8]":       {"Many: [4]u8"},
		"Seq[u8]":       {"Items: []Box[u8]"},
		"Fn[u8]":        {"Apply: fn(u8) -> Box[u8]"},
		"Tree[u8]":      {"Leaf: u8", "Node: []Tree[u8]"},
		"Slot[u8]":      {"S: Ring_u8_4"},
		"Capped[u16]":   {"Val: Under_50", "Raw: u16"},
		// An instance at an instance: the argument keeps its application.
		"Envelope[Box[u8]]":           {"Wrap: Box[Box[u8]]"},
		"Holder[Pair[u8, u8]]":        {"Has: Pair_Pair_u8_u8_u8"},
		"Flip[Box[u8], Pair[u8, u8]]": {"F: Pair_Pair_u8_u8_Box_u8"},
	}
	source := nestedPayloadDeclarations
	names := make([]string, 0, len(uses))
	for use := range uses {
		names = append(names, use)
	}
	slices.Sort(names)
	for i, use := range names {
		source += "use" + string(rune('a'+i)) + ": (x: " + use + "): u8 = u8(0)\n"
	}
	tc := checkedSource(t, source)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	for i, use := range names {
		scheme, ok := tc.env.Get("use" + string(rune('a'+i)))
		if !ok {
			t.Fatalf("no function for %s", use)
		}
		parameter := scheme.Type.(*FunctionType).Parameters[0]
		if got := payloadSpellings(t, tc, parameter); !slices.Equal(got, uses[use]) {
			t.Errorf("%s: payloads %q, want %q", use, got, uses[use])
		}
	}

	// A payload that applies a generic record is the record's instance,
	// the one type an annotation of the same application names.
	holder, _ := tc.env.Get("use" + string(rune('a'+slices.Index(names, "Holder[u16]"))))
	_, variants, _, _ := tc.ADTVariantsOf(holder.Type.(*FunctionType).Parameters[0])
	if pair := tc.recordInstantiationCache["Pair_u16_u8"]; pair == nil || variants[0].Payload != Type(pair) {
		t.Errorf("the payload of Holder[u16].Has is %v, not the instance Pair[u16, u8]", variants[0].Payload)
	}

	// Every instance a payload names is recorded, so a backend lays it
	// out; no recorded instance has a parameter for an argument.
	recorded := map[string]bool{}
	for _, inst := range tc.ADTInstantiations() {
		recorded[inst.MangledName()] = true
		for _, atom := range inst.Args {
			if slices.Contains([]string{"T", "A", "B", "N", "L"}, atom) || strings.Contains(atom, "_T") {
				t.Errorf("the recorded instance %s has the parameter %s for an argument", inst.MangledName(), atom)
			}
		}
	}
	for _, want := range []string{
		"Box_u8", "Envelope_u8", "Pair_u16_u8", "Holder_u16", "Box_Pair_u16_u8",
		"Envelope_Box_Pair_u16_u8", "Deep_u16", "Flip_u8_u16", "Arr_u8", "Seq_u8",
		"Fn_u8", "Tree_u8", "Ring_u8_4", "Slot_u8", "Capped_u16", "Box_Box_u8",
		"Envelope_Box_u8", "Pair_u8_u8", "Holder_Pair_u8_u8", "Pair_Pair_u8_u8_u8",
		"Pair_Pair_u8_u8_Box_u8", "Flip_Box_u8_Pair_u8_u8",
	} {
		if !recorded[want] {
			t.Errorf("the instance %s is not recorded", want)
		}
	}
}

// A declaration is not an instance: generic types that nothing
// instantiates record nothing to lay out.
func TestGenericDeclarationsRecordNoInstance(t *testing.T) {
	tc := checkedSource(t, nestedPayloadDeclarations)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	for _, inst := range tc.ADTInstantiations() {
		t.Errorf("the declarations alone recorded the instance %s", inst.MangledName())
	}
}

// A constructor and a pattern of a nested instance check against the
// instance's payloads, and a mismatch names the instance's payload.
func TestNestedInstancePayloadsCheck(t *testing.T) {
	accepted := nestedPayloadDeclarations + `
sum: (h: Holder[u16]): u16 = h ? | .Has(p) => p.a + u16(p.b) | .None => u16(0)
unbox: (b: Box[u8]): u8 = b ? | .Put(n) => n | .Nil => u8(0)
open: (e: Envelope[u8]): u8 = e ? | .Wrap(b) => unbox(b) | .Empty => u8(0)
flip: (f: Flip[u8, u16]): u16 = f ? | .F(p) => p.a | .N => u16(0)
last: (s: Slot[u8]): u8 = s ? | .S(r) => r.buffer[3] | .Free => u8(0)
main: (): i32 { p: Pair[u16, u8]; h: Holder[u16] = .Has(p); e: Envelope[u8] = .Wrap(.Put(u8(1))); i32(sum(h)) + i32(open(e)) }
// An argument whose spelling is not the type (Str[Utf16] is spelled
// string) is substituted as the type it is, not by its spelling.
wide: (s: Str[Utf16]): Envelope[Str[Utf16]] = .Wrap(.Put(s))
`
	if errors := checkedSource(t, accepted).Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	rejected := nestedPayloadDeclarations + `
main: (): i32 { p: Pair[u8, u8]; h: Holder[u16] = .Has(p); 0 }
`
	want := "variant Has payload: expected Pair_u16_u8, got Pair_u8_u8"
	errors := checkedSource(t, rejected).Errors()
	if !slices.ContainsFunc(errors, func(message string) bool { return strings.Contains(message, want) }) {
		t.Fatalf("want %q among:\n%s", want, strings.Join(errors, "\n"))
	}
}

// Declarations in a cycle are checked in source order, so a payload can
// name an instance of a sum that is declared later. The instance is
// completed once every declaration is checked.
func TestInstanceNamedBeforeItsDeclarationIsCompleted(t *testing.T) {
	tc := checkedSource(t, `
First[T]: type = Link: []Second[T] | End
Second[T]: type = Back: []First[u8] | Item: Box[T]
Box[T]: type = Put: T | Nil
`)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	var recorded []string
	for _, inst := range tc.ADTInstantiations() {
		recorded = append(recorded, inst.MangledName())
	}
	if want := []string{"Box_u8", "First_u8", "Second_u8"}; !slices.Equal(recorded, want) {
		t.Fatalf("recorded %q, want %q", recorded, want)
	}
}

// A sum whose payload names a larger instance of itself behind a view has
// no last instance. The checker says so instead of instantiating forever.
func TestSumWithNoLastInstanceIsReported(t *testing.T) {
	tc := checkedSource(t, `
Box[T]: type = Put: T | Nil
Grow[T]: type = More: []Grow[Box[T]] | Done
start: (g: Grow[u8]): u8 = u8(0)
`)
	errors := tc.Errors()
	if want := "cannot instantiate Grow: an instance's payloads name a larger instance of it"; len(errors) != 1 || !strings.Contains(errors[0], want) {
		t.Fatalf("want the one error %q, got:\n%s", want, strings.Join(errors, "\n"))
	}
	// The recursion that names the same instance again ends there.
	regular := checkedSource(t, `
Tree[T]: type = Leaf: T | Node: []Tree[T]
start: (t: Tree[u8]): u8 = u8(0)
`)
	if errors := regular.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
}
