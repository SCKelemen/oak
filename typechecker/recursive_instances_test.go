package typechecker

import (
	"slices"
	"strings"
	"testing"
)

// A generic record that names itself is built once (docs/spec/20-types.md
// §11.2). An instance was kept only after its fields were resolved, so a
// field that names the instance, behind a view, a span or a function type,
// began the instantiation again and the compiler overflowed its stack.

const recursiveRecordDeclarations = `
Box[T]: type = Put: T | Nil
Idx[T]: type = struct { raw: u32 }
Node[T]: type = struct { next: Idx[Node[T]], val: T }
Tree[T]: type = struct { value: T, kids: []Tree[T] }
Chain[T]: type = struct { value: T, rest: [*]Chain[T] }
Step[T]: type = struct { value: T, next: (Step[T]) -> T }
Ping[T]: type = struct { value: T, pongs: []Pong[T] }
Pong[T]: type = struct { value: T, pings: []Ping[T] }
Shelf[T]: type = struct { value: T, kids: []Box[Shelf[T]] }
Forest[T]: type = struct { trees: []Bush[T] }
Bush[T]: type = Leaf: T | Limb: Forest[T]
Wrap[T]: type = Whole: Shelf[T] | Empty
`

// recordedInstances lists the symbols of the instances the checker
// recorded for the backends, sorted.
func recordedInstances(tc *TypeChecker) []string {
	var recorded []string
	for _, inst := range tc.ADTInstantiations() {
		recorded = append(recorded, inst.MangledName())
	}
	slices.Sort(recorded)
	return recorded
}

func TestRecordInstanceThatNamesItselfIsBuiltOnce(t *testing.T) {
	tc := checkedSource(t, recursiveRecordDeclarations+`
tree: (x: Tree[u8]): u8 = x.value
chain: (x: Chain[u8]): u8 = x.value
step: (x: Step[u8]): u8 = x.value
ping: (x: Ping[u8]): u8 = x.value
shelf: (x: Shelf[u8]): u8 = x.value
forest: (x: Forest[u8]): u8 = u8(0)
wrap: (x: Wrap[u16]): u8 = u8(0)
node: (x: Node[u8]): u8 = x.val
index: (x: Idx[Node[u8]]): u32 = x.raw
`)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	// A typed index of the record is one instance, whether the record's
	// own field names it or the program does.
	index, _ := tc.env.Get("index")
	handle := tc.recordInstantiationCache["Idx_Node_u8"]
	if node := tc.recordInstantiationCache["Node_u8"]; handle == nil || node == nil ||
		node.Fields["next"] != Type(handle) || index.Type.(*FunctionType).Parameters[0] != Type(handle) {
		t.Errorf("Node[u8].next and Idx[Node[u8]] are not the one instance Idx_Node_u8")
	}
	// The field that names the instance holds it by name, as a plain
	// record's reference to itself does.
	fields := map[string]string{
		"Tree_u8.kids":    "[]Tree_u8",
		"Chain_u8.rest":   "[*]Chain_u8",
		"Step_u8.next":    "fn(Step_u8) -> u8",
		"Ping_u8.pongs":   "[]Pong_u8",
		"Pong_u8.pings":   "[]Ping_u8",
		"Shelf_u8.kids":   "[]Box[Shelf_u8]",
		"Forest_u8.trees": "[]Bush[u8]",
	}
	for path, want := range fields {
		symbol, field, _ := strings.Cut(path, ".")
		record := tc.recordInstantiationCache[symbol]
		if record == nil {
			t.Errorf("no instance %s", symbol)
			continue
		}
		if got := record.Fields[field].String(); got != want {
			t.Errorf("%s is %s, want %s", path, got, want)
		}
	}
	// A payload that is the record by value is the instance itself, not a
	// reference to one that was being built when the payload was resolved.
	u8, u16 := &PrimitiveType{Name: "u8"}, &PrimitiveType{Name: "u16"}
	payloads := []struct {
		sum      *GenericType
		variant  string
		instance string
	}{
		{&GenericType{Name: "Bush", TypeArgs: []Type{u8}}, "Limb", "Forest_u8"},
		{&GenericType{Name: "Wrap", TypeArgs: []Type{u16}}, "Whole", "Shelf_u16"},
		{&GenericType{Name: "Box", TypeArgs: []Type{tc.recordInstantiationCache["Shelf_u8"]}}, "Put", "Shelf_u8"},
	}
	for _, check := range payloads {
		_, variants, _, ok := tc.ADTVariantsOf(check.sum)
		if !ok {
			t.Errorf("%s has no variants", check.sum)
			continue
		}
		for _, variant := range variants {
			if variant.Name != check.variant {
				continue
			}
			if instance := tc.recordInstantiationCache[check.instance]; instance == nil || variant.Payload != Type(instance) {
				t.Errorf("the payload of %s.%s is %v, not the instance %s", check.sum, check.variant, variant.Payload, check.instance)
			}
		}
	}
	want := []string{
		"Box_Shelf_u16", "Box_Shelf_u8", "Bush_u8", "Chain_u8", "Forest_u8", "Idx_Node_u8",
		"Node_u8", "Ping_u8", "Pong_u8", "Shelf_u16", "Shelf_u8", "Step_u8", "Tree_u8", "Wrap_u16",
	}
	if recorded := recordedInstances(tc); !slices.Equal(recorded, want) {
		t.Errorf("recorded %q, want %q", recorded, want)
	}
}

// The order in which a program names a record and a sum that hold each
// other does not change what the sum's payload is.
func TestRecordAndSumThatHoldEachOtherInEitherOrder(t *testing.T) {
	for _, first := range []string{"Forest[u8]", "Bush[u8]"} {
		tc := checkedSource(t, recursiveRecordDeclarations+"use: (x: "+first+"): u8 = u8(0)\n")
		if errors := tc.Errors(); len(errors) != 0 {
			t.Fatalf("%s first: unexpected errors:\n%s", first, strings.Join(errors, "\n"))
		}
		bush := &GenericType{Name: "Bush", TypeArgs: []Type{&PrimitiveType{Name: "u8"}}}
		if got, want := payloadSpellings(t, tc, bush), []string{"Leaf: u8", "Limb: Forest_u8"}; !slices.Equal(got, want) {
			t.Errorf("%s first: payloads %q, want %q", first, got, want)
		}
		_, variants, _, _ := tc.ADTVariantsOf(bush)
		if forest := tc.recordInstantiationCache["Forest_u8"]; forest == nil || variants[1].Payload != Type(forest) {
			t.Errorf("%s first: the payload of Bush[u8].Limb is %v, not the instance Forest[u8]", first, variants[1].Payload)
		}
		if recorded, want := recordedInstances(tc), []string{"Bush_u8", "Forest_u8"}; !slices.Equal(recorded, want) {
			t.Errorf("%s first: recorded %q, want %q", first, recorded, want)
		}
	}
}

// The declarations alone are templates. A record that names itself in a
// sum's payload under the sum's parameter (Whole: Shelf[T]) records no
// instance, and none that has the parameter for an argument.
func TestRecursiveRecordDeclarationsRecordNoInstance(t *testing.T) {
	tc := checkedSource(t, recursiveRecordDeclarations)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	if recorded := recordedInstances(tc); len(recorded) != 0 {
		t.Errorf("the declarations alone recorded %q", recorded)
	}
}

// A record whose field names a larger instance of it behind a view has no
// last instance. It is reported once, as the same sum is.
func TestRecordWithNoLastInstanceIsReported(t *testing.T) {
	tc := checkedSource(t, `
Box[T]: type = Put: T | Nil
Grow[T]: type = struct { value: T, more: []Grow[Box[T]] }
start: (g: Grow[u8]): u8 = u8(0)
`)
	reported, cascade := 0, 0
	for _, message := range tc.Errors() {
		if strings.Contains(message, "cannot instantiate Grow: an instance's fields name a larger instance of it") {
			reported++
		}
		if strings.Contains(message, "cannot instantiate Grow with these arguments") {
			cascade++
		}
	}
	if reported != 1 || cascade != 0 {
		t.Fatalf("reported %d times with %d follow-on errors, want once with none:\n%s", reported, cascade, strings.Join(tc.Errors(), "\n"))
	}
}

// A generic record that holds itself by value has infinite size. The
// declaration is reported; instantiating it used to overflow the stack
// before the report was printed.
func TestGenericRecordHeldByValueIsReported(t *testing.T) {
	tc := checkedSource(t, `
Opt[T]: type = Some: T | None
List[T]: type = struct { head: T, tail: List[T] }
Link[T]: type = struct { head: T, next: Opt[Link[T]] }
Pile[T]: type = struct { head: T, kids: [2]Pile[T] }
main: (): i32 { l: List[u8]; k: Link[u8]; p: Pile[u8]; 0 }
`)
	errors := strings.Join(tc.Errors(), "\n")
	for _, name := range []string{"List", "Link", "Pile"} {
		if want := "recursive value type " + name + " has infinite size"; !strings.Contains(errors, want) {
			t.Errorf("want %q among:\n%s", want, errors)
		}
	}
}
