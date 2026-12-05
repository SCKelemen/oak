package typechecker

import (
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// TestResultArgumentPlaces holds the rule to its statement: a parameter
// takes the argument at the first place where the result names it, and at
// its own place where the result does not name it.
func TestResultArgumentPlaces(t *testing.T) {
	for _, c := range []struct {
		name            string
		params, indices []string
		want            []int
	}{
		{"no result", []string{"A", "B"}, nil, nil},
		{"each at its own place", []string{"A", "B"}, []string{"A", "B"}, nil},
		{"exchanged", []string{"A", "B"}, []string{"B", "A"}, []int{1, 0}},
		{"one parameter twice", []string{"A", "B"}, []string{"A", "A"}, nil},
		{"the second parameter twice", []string{"A", "B"}, []string{"B", "B"}, []int{0, 0}},
		{"a type at the first place", []string{"A", "B"}, []string{"i64", "B"}, nil},
		{"a type at the first place, the first parameter second", []string{"A", "B"}, []string{"i64", "A"}, []int{1, 1}},
		{"a type at the second place, the second parameter first", []string{"A", "B"}, []string{"B", "i64"}, []int{0, 0}},
		{"both are types", []string{"A", "B"}, []string{"i64", "Bool"}, nil},
		{"rotated left", []string{"A", "B", "C"}, []string{"B", "C", "A"}, []int{2, 0, 1}},
		{"rotated right", []string{"A", "B", "C"}, []string{"C", "A", "B"}, []int{1, 2, 0}},
		{"the last two exchanged", []string{"A", "B", "C"}, []string{"A", "C", "B"}, []int{0, 2, 1}},
		{"a result of another length", []string{"A", "B"}, []string{"A"}, nil},
		{"one parameter", []string{"T"}, []string{"T"}, nil},
		{"one parameter, a type", []string{"T"}, []string{"i64"}, nil},
	} {
		if got := ResultArgumentPlaces(c.params, c.indices); !reflect.DeepEqual(got, c.want) {
			t.Errorf("%s: ResultArgumentPlaces(%v, %v) = %v, want %v", c.name, c.params, c.indices, got, c.want)
		}
	}
}

const movedDeclarations = `
Two[X, Y]: type = struct { x: X, y: Y }

Pt: type = struct { x: u8, y: u8 }

Opt[U]: type =
  | Some: U
  | None

Rel[A, B]: type =
  | Both: B          => Rel[A, B]
  | Swap: A          => Rel[B, A]
  | Twice: A         => Rel[A, A]
  | Left: A          => Rel[A, Bool]
  | Fixed: i64       => Rel[i64, i64]
  | Pair: Two[A, B]  => Rel[B, A]
  | Maybe: Opt[A]    => Rel[B, A]
  | Row: [2]A        => Rel[B, A]
  | Plain: A

Tri[A, B, C]: type =
  | Keep: A   => Tri[A, B, C]
  | Left: A   => Tri[B, C, A]
  | Right: A  => Tri[C, A, B]
  | Last: C   => Tri[A, C, B]
  | Mixed: B  => Tri[i64, A, B]
`

// TestPayloadArgumentsAreTheEquations holds the order the layout takes an
// instance's arguments in to the checker's own judgment, for every
// variant of every instance the program names: where the instance has the
// variant, the declared payload under those arguments is the type a
// construction and an arm are checked against (variantIndexBindings), and
// where it excludes the variant the arguments stand in the declaration's
// order.
func TestPayloadArgumentsAreTheEquations(t *testing.T) {
	tc, _ := checkIndexedSourceOf(t, movedDeclarations, `
use: (a: Rel[u8, i64], b: Rel[i64, u8], c: Rel[i64, i64], d: Rel[Bool, i64], e: Rel[u8, Bool], f: Rel[[4]u8, u32], g: Rel[Pt, u32], h: Rel[Opt[i64], u8],
      i: Tri[u8, u16, u32], j: Tri[i64, u8, u8], k: Tri[u8, u8, u8], l: Tri[i64, Bool, [2]u8]): i32 = 0
main: (): i32 = 0
`, false)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the program was rejected: %v", errors)
	}
	checked, moved, excluded := 0, 0, 0
	symbols := make([]string, 0, len(tc.indexed.arguments))
	for symbol := range tc.indexed.arguments {
		symbols = append(symbols, symbol)
	}
	sort.Strings(symbols)
	for _, symbol := range symbols {
		name := tc.specializationNames[symbol].ADT
		declaration := tc.adtTypes[name]
		for _, args := range tc.indexed.arguments[symbol] {
			tc.inPackageScope(func() {
				for _, variant := range declaration.Variants {
					if variant.Payload == "" {
						continue
					}
					bindings, _, reachable := tc.variantIndexBindings(declaration, variant, args)
					taken, isMoved := tc.payloadArguments(declaration, variant, args)
					if !reachable {
						excluded++
						if isMoved {
							t.Errorf("%s.%s: the instance excludes the variant and its payload takes the arguments in another order", symbol, variant.Name)
						}
						continue
					}
					if isMoved {
						moved++
					}
					laidOut := make(map[string]Type, len(taken))
					for i, parameter := range declaration.TypeParams {
						laidOut[parameter] = taken[i]
						// A parameter the result binds is bound to the
						// argument the layout takes for it.
						if bound, isBound := bindings[parameter]; isBound && !latticeAtomIdentical(bound, taken[i]) {
							t.Errorf("%s.%s: %s is %s by the equations and %s in the layout", symbol, variant.Name, parameter, bound, taken[i])
						}
					}
					byResult := tc.instantiatedVariantPayload(name, variant, bindings)
					byLayout := tc.instantiatedVariantPayload(name, variant, laidOut)
					if byResult == nil || byLayout == nil || !latticeAtomIdentical(byResult, byLayout) {
						t.Errorf("%s.%s: the payload is %v by the equations and %v in the layout", symbol, variant.Name, byResult, byLayout)
					}
					checked++
				}
			})
		}
	}
	// The test is about something only while the program has variants of
	// each kind.
	if checked < 40 || moved < 20 || excluded < 10 {
		t.Errorf("%d payloads held to the equations, %d of them in another order, %d of excluded variants: the program no longer has enough of each", checked, moved, excluded)
	}
}

// TestMovedPayloadArgumentsOfAnInstance: what a stage that builds the
// declaration of an instance is told (MovedPayloadArguments).
func TestMovedPayloadArgumentsOfAnInstance(t *testing.T) {
	tc, _ := checkIndexedSourceOf(t, movedDeclarations, `
use: (a: Rel[u8, i64], c: Rel[i64, i64], e: Rel[u8, Bool], i: Tri[u8, u16, u32], o: Opt[u8]): i32 = 0
main: (): i32 = 0
`, false)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the program was rejected: %v", errors)
	}
	instances := map[string]Instantiation{}
	for _, inst := range tc.ADTInstantiations() {
		instances[inst.MangledName()] = inst
	}
	for _, c := range []struct {
		symbol, variant string
		want            string // "" for the declaration's order
	}{
		{"Rel_u8_i64", "Both", ""},
		{"Rel_u8_i64", "Swap", "i64 u8"},
		{"Rel_u8_i64", "Pair", "i64 u8"},
		{"Rel_u8_i64", "Maybe", "i64 u8"},
		{"Rel_u8_i64", "Row", "i64 u8"},
		{"Rel_u8_i64", "Plain", ""},
		// Excluded: the declaration's order.
		{"Rel_u8_i64", "Twice", ""},
		{"Rel_u8_i64", "Left", ""},
		{"Rel_u8_i64", "Fixed", ""},
		// The order is the result's, whatever the arguments are.
		{"Rel_i64_i64", "Swap", "i64 i64"},
		{"Rel_u8_Bool", "Swap", "Bool u8"},
		{"Rel_u8_Bool", "Left", ""},
		{"Tri_u8_u16_u32", "Keep", ""},
		{"Tri_u8_u16_u32", "Left", "u32 u8 u16"},
		{"Tri_u8_u16_u32", "Right", "u16 u32 u8"},
		{"Tri_u8_u16_u32", "Last", "u8 u32 u16"},
		{"Tri_u8_u16_u32", "Mixed", ""},
		// Not an indexed sum type, no such variant, no such instance.
		{"Opt_u8", "Some", ""},
		{"Rel_u8_i64", "Nothing", ""},
		{"Rel_u8_u8", "Swap", ""},
	} {
		inst, recorded := instances[c.symbol]
		if !recorded && c.symbol != "Rel_u8_u8" {
			t.Errorf("%s is not a recorded instance", c.symbol)
			continue
		}
		moved, isMoved := tc.MovedPayloadArguments(inst, c.variant)
		got := strings.Join(moved, " ")
		if got != c.want || isMoved != (c.want != "") {
			t.Errorf("MovedPayloadArguments(%s, %s) = %q, %v; want %q", c.symbol, c.variant, got, isMoved, c.want)
		}
	}
	var none *TypeChecker
	if moved, isMoved := none.MovedPayloadArguments(instances["Rel_u8_i64"], "Swap"); isMoved || moved != nil {
		t.Errorf("no checker: MovedPayloadArguments = %v, %v", moved, isMoved)
	}
}

// TestInstancesOfAMovedPayloadAreRecorded: an instance a payload names is
// recorded with the instance that holds it, so that a backend lays it out
// (docs/spec/30-adts-patterns.md section 1a). It is the instance the
// payload names under the arguments in the variant's order, and the one
// the declaration's order would name is recorded only where the program
// names it.
func TestInstancesOfAMovedPayloadAreRecorded(t *testing.T) {
	recorded := func(source string) map[string]bool {
		tc, _ := checkIndexedSourceOf(t, movedDeclarations, source, true)
		if errors := tc.Errors(); len(errors) != 0 {
			t.Fatalf("the program was rejected: %v", errors)
		}
		names := map[string]bool{}
		for _, inst := range tc.ADTInstantiations() {
			names[inst.MangledName()] = true
		}
		return names
	}
	names := recorded("use: (a: Rel[u8, i64]): i32 = 0\nmain: (): i32 = 0\n")
	for _, want := range []string{"Rel_u8_i64", "Two_i64_u8", "Opt_i64"} {
		if !names[want] {
			t.Errorf("%s is not recorded with Rel[u8, i64]; recorded: %v", want, sortedNames(names))
		}
	}
	for _, unwanted := range []string{"Two_u8_i64", "Opt_u8", "Rel_i64_u8"} {
		if names[unwanted] {
			t.Errorf("%s is recorded with Rel[u8, i64], and no payload of it names that instance", unwanted)
		}
	}
	// An instance named ahead of the declaration, in a record declared
	// first, is completed when the declarations are.
	ahead, _ := checkIndexedSourceOf(t, "Holder: type = struct { r: Rel[u8, i64], k: u32 }\n"+movedDeclarations, "main: (): i32 = 0\n", true)
	if errors := ahead.Errors(); len(errors) != 0 {
		t.Fatalf("the program that names the instance first was rejected: %v", errors)
	}
	aheadNames := map[string]bool{}
	for _, inst := range ahead.ADTInstantiations() {
		aheadNames[inst.MangledName()] = true
	}
	if !aheadNames["Two_i64_u8"] || !aheadNames["Opt_i64"] || aheadNames["Two_u8_i64"] || aheadNames["Opt_u8"] {
		t.Errorf("an instance named ahead of its declaration records %v", sortedNames(aheadNames))
	}
}

func sortedNames(names map[string]bool) []string {
	sorted := make([]string, 0, len(names))
	for name := range names {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)
	return sorted
}

// TestZeroValueOfAMovedPayloadIsWalkedInItsOrder: storage declared
// without a value holds the first variant with a zero payload, and the
// payload is the one the first variant's result gives. A refinement that
// zero does not satisfy and a function type are looked for in that
// payload (OAK-T0602, OAK-T0801), and not in the argument the
// declaration's order would put there: First[u32, Pos] held a Pos that is
// 0 and was accepted, and First[Pos, u32], whose zero payload is a u32,
// was refused.
func TestZeroValueOfAMovedPayloadIsWalkedInItsOrder(t *testing.T) {
	const declarations = `
Pos: type = u8 where value >= u8(1)

First[A, B]: type =
  | Swap: A => First[B, A]
  | Both: B => First[A, B]

One[A, B]: type =
  | Swap: A => One[B, A]
  | Nothing

Plain[A, B]: type =
  | Left: A
  | Right: B
`
	for _, c := range []struct {
		name, declaration, code string // code "" for a declaration that is accepted
	}{
		{"a refinement in the payload the result gives", "r: First[u32, Pos]", CodeRefinementShape},
		{"a refinement in the argument the order gives", "r: First[Pos, u32]", ""},
		{"an array of them", "a: [2]First[u32, Pos]", CodeRefinementShape},
		{"a function in the payload the result gives", "r: One[u32, (u32) -> u32]", CodeCallableInitializer},
		{"a function in the argument the order gives", "r: One[(u32) -> u32, u32]", ""},
		// Each parameter at its own place: as it was.
		{"a refinement first, in the declaration's order", "r: Plain[Pos, u32]", CodeRefinementShape},
		{"a refinement second, in the declaration's order", "r: Plain[u32, Pos]", ""},
		{"a function first, in the declaration's order", "r: Plain[(u32) -> u32, u32]", CodeCallableInitializer},
	} {
		for _, compiledLanes := range []bool{true, false} {
			tc, _ := checkIndexedSourceOf(t, declarations, "main: (): i32 {\n  "+c.declaration+"\n  0\n}\n", compiledLanes)
			var codes []string
			for _, d := range tc.Diagnostics() {
				codes = append(codes, d.Code)
			}
			want := []string(nil)
			if c.code != "" {
				want = []string{c.code}
			}
			if !reflect.DeepEqual(codes, want) {
				t.Errorf("%s (compiled lanes %v): %s gives %v, want %v: %v", c.name, compiledLanes, c.declaration, codes, want, tc.Errors())
			}
		}
	}
}

// TestResourcePathsOfAMovedPayload: a resource held in the payload of a
// variant is the path root.$Variant (docs/spec/50-borrowing.md section 9),
// and the payload is the one a value of the instance holds. With
// `Swap: A => One[B, A]`, a One[u32, H] holds an H and a One[H, u32] holds
// none: the walk bound the parameters in the declaration's order and
// found the resource in the instance that has none.
func TestResourcePathsOfAMovedPayload(t *testing.T) {
	tc, _ := checkIndexedSourceOf(t, `
H: type = struct { fd: u32 }

One[A, B]: type =
  | Swap: A => One[B, A]
  | Nothing

Plain[A, B]: type =
  | Left: A
  | Right: B
`, `
use: (a: One[u32, H], b: One[H, u32], c: Plain[H, u32], d: Plain[u32, H]): i32 = 0
main: (): i32 = 0
`, false)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the program was rejected: %v", errors)
	}
	resources := map[string]bool{"H": true}
	h := tc.resolveInPackageScope(&ast.Identifier{Value: "H"})
	u32 := tc.resolveInPackageScope(&ast.Identifier{Value: "u32"})
	for _, c := range []struct {
		instance  *GenericType
		variant   string
		paths     []string
		payloadIs Type
	}{
		{&GenericType{Name: "One", TypeArgs: []Type{u32, h}}, "Swap", []string{"r.$Swap"}, h},
		{&GenericType{Name: "One", TypeArgs: []Type{h, u32}}, "Swap", nil, u32},
		{&GenericType{Name: "Plain", TypeArgs: []Type{h, u32}}, "Left", []string{"r.$Left"}, h},
		{&GenericType{Name: "Plain", TypeArgs: []Type{u32, h}}, "Left", []string{"r.$Right"}, u32},
	} {
		if got := tc.resourcePathsOf("r", c.instance, resources); !reflect.DeepEqual(got, c.paths) {
			t.Errorf("the resource paths of %s are %v, want %v", c.instance, got, c.paths)
		}
		if got := tc.payloadTypeOfVariant(c.instance, c.variant); got == nil || !latticeAtomIdentical(got, c.payloadIs) {
			t.Errorf("the payload of %s in %s is %v, want %v", c.variant, c.instance, got, c.payloadIs)
		}
	}
}

// TestValueTypeOfAMovedPayloadIsAsked: a type argument that a generic
// declaration puts in a field or a payload must be a value type, and an
// argument it puts nowhere is a phantom (docs/spec/20-types.md sections
// 3.2 and 9). Which argument a payload takes is read off its variant's
// result (docs/spec/30-adts-patterns.md section 9.4): with
// `Swap: A => One[B, A]` the payload of One[u32, E] is the second
// argument. The judgment paired a parameter with the argument at its own
// place, took that second argument for a phantom, and One[u32, E] with a
// struct E without fields passed `oak vet` and stopped in the C compiler
// on a payload no compiled lane lays out.
//
// The argument at the parameter's own place stays held: an instance that
// excludes the variant lays its payload out in the declaration's order
// (docs/spec/90-backend.md section 5c), as Tri[E, u8, u32] does here.
func TestValueTypeOfAMovedPayloadIsAsked(t *testing.T) {
	const declarations = `
E: type = struct { }

One[A, B]: type =
  | Swap: A => One[B, A]

Tri[A, B, C]: type =
  | Turn: A => Tri[B, A, i64]
  | Last: C

Plain[A, B]: type =
  | Hold: A
`
	const everyCommand, compiledLanes, accepted = "every command", "the compiled lanes", ""
	for _, c := range []struct {
		name, instance string
		refused        string // which commands are refused the instance (OAK-T0901)
	}{
		{"a zero-sized struct in the payload the result gives", "One[u32, E]", compiledLanes},
		{"a zero-sized struct at the parameter's own place", "One[E, u32]", compiledLanes},
		{"any in the payload the result gives", "One[u32, any]", everyCommand},
		{"any at the parameter's own place", "One[any, u32]", everyCommand},
		{"value types at both places", "One[u32, u8]", accepted},
		// Turn names A second and fixes the third index: Tri[_, _, i64]
		// has the variant, and its payload is the second argument.
		{"three parameters, the payload the result gives", "Tri[u8, E, i64]", compiledLanes},
		// Tri[E, u8, u32] excludes Turn, whose payload is laid out in the
		// declaration's order: the first argument.
		{"three parameters, an instance that excludes the variant", "Tri[E, u8, u32]", compiledLanes},
		{"three parameters, value types", "Tri[u8, u16, i64]", accepted},
		// Each parameter at its own place: as it was.
		{"a zero-sized struct in a payload, in the declaration's order", "Plain[E, u32]", compiledLanes},
		{"a zero-sized struct that is a phantom", "Plain[u32, E]", accepted},
		{"any in a payload, in the declaration's order", "Plain[any, u32]", everyCommand},
		{"any that is a phantom", "Plain[u32, any]", accepted},
	} {
		for _, lanes := range []bool{true, false} {
			tc, _ := checkIndexedSourceOf(t, declarations, "use: (r: "+c.instance+"): i32 = 0\nmain: (): i32 = 0\n", lanes)
			var codes []string
			for _, d := range tc.Diagnostics() {
				codes = append(codes, d.Code)
			}
			want := []string(nil)
			if c.refused == everyCommand || (c.refused == compiledLanes && lanes) {
				want = []string{CodeNotValueType}
			}
			if !reflect.DeepEqual(codes, want) {
				t.Errorf("%s (compiled lanes %v): %s gives %v, want %v: %v", c.name, lanes, c.instance, codes, want, tc.Errors())
			}
		}
	}
}

// TestBorrowStorageOfAMovedPayloadIsAsked: the borrow checker asks two
// judgments whether a value holds a borrow and where
// (ContainsBorrowStorage, BorrowPaths; docs/spec/50-borrowing.md), and a
// type argument is storage only where the declaration stores it. Which
// argument a payload stores is read off its variant's result
// (docs/spec/30-adts-patterns.md section 9.4): with `Swap: A => One[B, A]`
// the payload of One[u32, []u8] is the view. Both judgments paired a
// parameter with the argument at its own place, found no borrow in that
// instance, and a function returned it with a view of its own local.
//
// The first judgment goes on counting the argument at the parameter's own
// place, so that nothing it refused is admitted: One[[]u8, u32] holds no
// view in any value, and is storage to it as it was. The second lists
// the paths of a value, which are the payloads the result gives.
func TestBorrowStorageOfAMovedPayloadIsAsked(t *testing.T) {
	tc, _ := checkIndexedSourceOf(t, `
One[A, B]: type =
  | Swap: A => One[B, A]

Tri[A, B, C]: type =
  | Turn: A => Tri[B, A, i64]
  | Last: C

Plain[A, B]: type =
  | Hold: A
`, `
use: (a: One[u32, []u8], b: One[[]u8, u32], c: Tri[u8, []u8, i64], d: Tri[[]u8, u8, u32], e: Plain[[]u8, u32], f: Plain[u32, []u8]): i32 = 0
main: (): i32 = 0
`, false)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the program was rejected: %v", errors)
	}
	u8 := tc.resolveInPackageScope(&ast.Identifier{Value: "u8"})
	u32 := tc.resolveInPackageScope(&ast.Identifier{Value: "u32"})
	i64 := tc.resolveInPackageScope(&ast.Identifier{Value: "i64"})
	view := &ArrayType{ElementType: u8, IsSlice: true}
	span := &ArrayType{ElementType: u8, IsSpan: true}
	for _, c := range []struct {
		name     string
		instance *GenericType
		stores   bool
		paths    []BorrowPath
	}{
		{"a view in the payload the result gives", &GenericType{Name: "One", TypeArgs: []Type{u32, view}}, true, []BorrowPath{{Path: "$Swap"}}},
		{"a span in the payload the result gives", &GenericType{Name: "One", TypeArgs: []Type{u32, span}}, true, []BorrowPath{{Path: "$Swap", Span: true}}},
		{"a view at the parameter's own place", &GenericType{Name: "One", TypeArgs: []Type{view, u32}}, true, nil},
		{"no borrow at either place", &GenericType{Name: "One", TypeArgs: []Type{u32, u8}}, false, nil},
		// Turn names A second and fixes the third index.
		{"three parameters, the payload the result gives", &GenericType{Name: "Tri", TypeArgs: []Type{u8, view, i64}}, true, []BorrowPath{{Path: "$Turn"}}},
		{"three parameters, a view in the payload without a result", &GenericType{Name: "Tri", TypeArgs: []Type{u8, u8, view}}, true, []BorrowPath{{Path: "$Last"}}},
		{"three parameters, no borrow", &GenericType{Name: "Tri", TypeArgs: []Type{u8, u8, i64}}, false, nil},
		// Each parameter at its own place: as it was.
		{"a view in a payload, in the declaration's order", &GenericType{Name: "Plain", TypeArgs: []Type{view, u32}}, true, []BorrowPath{{Path: "$Hold"}}},
		{"a view that is a phantom", &GenericType{Name: "Plain", TypeArgs: []Type{u32, view}}, false, nil},
	} {
		if got := tc.Env().ContainsBorrowStorage(c.instance); got != c.stores {
			t.Errorf("%s: %s stores a borrow: %v, want %v", c.name, c.instance, got, c.stores)
		}
		paths, complete := tc.Env().BorrowPaths(c.instance)
		if !complete || !reflect.DeepEqual(paths, c.paths) {
			t.Errorf("%s: the borrow paths of %s are %v (complete %v), want %v", c.name, c.instance, paths, complete, c.paths)
		}
	}
}

// TestRecursiveValueTypeThroughAMovedPayloadIsFound: a type that contains
// itself by value has no size (OAK-T0902), and an argument of a generic
// type is contained by value only where the declaration stores it: a
// phantom is no containment (docs/spec/20-types.md section 9). Which
// argument a payload stores is read off its variant's result
// (docs/spec/30-adts-patterns.md section 9.4): with `Swap: A => One[B, A]`
// a One[u32, Node] holds a Node. The check paired a parameter with the
// argument at its own place and found no cycle in
// `Node: type = struct { next: One[u32, Node] }`; the interpreter then
// built the zero value of a Node, which holds a Node, without end.
//
// The argument at the parameter's own place stays contained: an instance
// that excludes the variant lays its payload out in the declaration's
// order (docs/spec/90-backend.md section 5c), as Tri[Node, u8, u32] does.
func TestRecursiveValueTypeThroughAMovedPayloadIsFound(t *testing.T) {
	const declarations = `
One[A, B]: type =
  | Swap: A => One[B, A]

Tri[A, B, C]: type =
  | Turn: A => Tri[B, A, i64]
  | Last: C

Plain[A, B]: type =
  | Hold: A

Pair[X]: type = struct { r: One[u32, X], n: u32 }
`
	for _, c := range []struct {
		name, field string
		recursive   bool
	}{
		{"itself in the payload the result gives", "One[u32, Node]", true},
		{"itself at the parameter's own place", "One[Node, u32]", true},
		{"itself through a generic record that holds the instance", "Pair[Node]", true},
		{"a view of itself in the payload the result gives", "One[u32, []Node]", false},
		{"three parameters, the payload the result gives", "Tri[u8, Node, i64]", true},
		{"three parameters, an instance that excludes the variant", "Tri[Node, u8, u32]", true},
		{"three parameters, no containment", "Tri[u8, u8, u32]", false},
		// Each parameter at its own place: as it was.
		{"itself in a payload, in the declaration's order", "Plain[Node, u32]", true},
		{"itself as a phantom", "Plain[u32, Node]", false},
	} {
		for _, lanes := range []bool{true, false} {
			tc, _ := checkIndexedSourceOf(t, declarations, "Node: type = struct { next: "+c.field+", k: u32 }\nmain: (): i32 = 0\n", lanes)
			var codes []string
			for _, d := range tc.Diagnostics() {
				codes = append(codes, d.Code)
			}
			want := []string(nil)
			if c.recursive {
				want = []string{CodeRecursiveValueType}
			}
			if !reflect.DeepEqual(codes, want) {
				t.Errorf("%s (compiled lanes %v): a struct with a field %s gives %v, want %v: %v", c.name, lanes, c.field, codes, want, tc.Errors())
			}
		}
	}
}
