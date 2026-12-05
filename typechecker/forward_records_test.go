package typechecker

import (
	"slices"
	"strings"
	"testing"
)

// A record that names itself where it does not store itself, behind a
// view, a span or a function type, is that record wherever the field is
// read (docs/spec/40-records.md section 13a). The field kept the name, so
// `weight(n.kids[0])` was "expected Node, got Node (a type name with no
// declaration)", `n.kids[0].kids[0]` was "index expression not supported
// for type: Node", and a literal could not be given its own field's type.

// checkedWithout checks source and fails on any error.
func checkedWithout(t *testing.T, source string) *TypeChecker {
	t.Helper()
	tc := checkedSource(t, source)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected errors:\n%s", strings.Join(errors, "\n"))
	}
	return tc
}

// resultOf is the declared result type of the function name.
func resultOf(t *testing.T, tc *TypeChecker, name string) Type {
	t.Helper()
	scheme, ok := tc.env.Get(name)
	if !ok {
		t.Fatalf("no function %s", name)
	}
	return scheme.Type.(*FunctionType).ReturnType
}

func TestRecordNamedInItsOwnFieldIsThatRecord(t *testing.T) {
	tc := checkedWithout(t, `
Node: type = struct { value: u8, kids: []Node }
Chain: type = struct { value: u8, rest: [*]Chain }
Step: type = struct { value: u8, next: (Step) -> u8 }

weight: (n: Node): u8 = n.value
first: (n: Node): u8 = weight(n.kids[0])
second: (n: Node): u8 { k: Node = n.kids[1]; k.value }
deep: (n: Node): u8 = n.kids[0].kids[0].kids[0].value
pick: (n: Node): Node = n.kids[0]
grow: (kids: []Node): Node = Node { value: u8(1), kids: kids }
link: (c: Chain): u8 = c.rest[0].rest[0].value
run: (s: Step): u8 { f: (Step) -> u8 = s.next; f(s) }
`)
	// What the field stores is the name: no type contains itself.
	node, _ := tc.env.GetType("Node")
	record := node.(*RecordType)
	stored, isView := record.Fields["kids"].(*ArrayType)
	if !isView {
		t.Fatalf("Node.kids is %s", record.Fields["kids"])
	}
	if _, named := stored.ElementType.(*ADTType); !named {
		t.Errorf("the stored element of Node.kids is %T, want the name", stored.ElementType)
	}
	// What an expression has is the record.
	if got := resultOf(t, tc, "pick"); got != Type(record) {
		t.Errorf("pick returns %v, not the record Node", got)
	}
	if read := tc.declaredRecords(record.Fields["kids"]).(*ArrayType); read.ElementType != Type(record) || !read.IsSlice {
		t.Errorf("Node.kids reads as %s with element %T, want a view of the record", read, read.ElementType)
	}
}

// The element's own type is known: a wrong use is reported as what it is.
func TestRecordNamedInItsOwnFieldKeepsItsFieldTypes(t *testing.T) {
	tc := checkedSource(t, `
Node: type = struct { value: u8, kids: []Node }
wide: (n: Node): u16 = n.kids[0].value
none: (n: Node): u8 = n.kids[0].missing
`)
	errors := strings.Join(tc.Errors(), "\n")
	if strings.Contains(errors, "no declaration") || strings.Contains(errors, "not supported for type") {
		t.Errorf("the element is still a name:\n%s", errors)
	}
	if !strings.Contains(errors, "missing") {
		t.Errorf("want the unknown field reported:\n%s", errors)
	}
}

// Records that name each other cannot both come first: Pong is checked
// while Ping has no type yet, and its pings keep the name.
func TestRecordsNamedBeforeTheirDeclarationInACycle(t *testing.T) {
	tc := checkedWithout(t, `
Ping: type = struct { value: u8, pongs: []Pong }
Pong: type = struct { value: u8, pings: []Ping }
Forest: type = struct { trees: []Tree, n: u32 }
Tree: type = Leaf: u8 | Fork: Forest

far: (p: Ping): u8 = p.pongs[0].pings[0].pongs[0].value
back: (p: Pong): Ping = p.pings[0]
count: (t: Tree): u32 = t ? | .Leaf(v) => u32(1) | .Fork(f) => f.n
inner: (t: Tree): Tree = t ? | .Leaf(v) => t | .Fork(f) => f.trees[0]
plant: (f: Forest): Tree = .Fork(f)
`)
	ping, _ := tc.env.GetType("Ping")
	if got := resultOf(t, tc, "back"); got != ping {
		t.Errorf("back returns %v, not the record Ping", got)
	}
	pong, _ := tc.env.GetType("Pong")
	if pings, isView := pong.(*RecordType).Fields["pings"].(*ArrayType); !isView {
		t.Errorf("Pong.pings is %s", pong.(*RecordType).Fields["pings"])
	} else if _, named := pings.ElementType.(*ADTType); !named {
		t.Errorf("the stored element of Pong.pings is %T, want the name", pings.ElementType)
	}
}

// A field annotated with a builtin type's name stores no declaration,
// whatever the program declares under the name (docs/spec/20-types.md
// section 11.0c), so it puts none before the record that has it. Beside
// `u32: type = First | Second: Tree` the field `n: u32` of Forest was
// taken to store that sum type, which stores a Tree, which stores the
// Forest: the order found no declaration to put first, a Tree was checked
// before the Forest it holds, its payload stayed a name, and a Tree
// counted as holding no borrow. With the sum type under another name the
// Forest is first (requests note, D70).
func TestStoredRecordIsDeclaredFirstBesideATypeUnderABuiltinsName(t *testing.T) {
	declarations := []string{
		"Forest: type = struct { trees: []Tree, n: u32 }",
		"Tree: type = Leaf: u8 | Fork: Forest",
		"u32: type = First | Second: Tree",
	}
	for _, order := range [][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}} {
		source := declarations[order[0]] + "\n" + declarations[order[1]] + "\n" + declarations[order[2]] + "\n"
		tc := checkedWithout(t, source)
		payload := tc.adtPayloadTypes["Tree"]["Fork"]
		if forest, isRecord := payload.(*RecordType); !isRecord || forest.Name != "Forest" {
			t.Errorf("the stored payload of Tree.Fork is %T, want the record Forest, in:\n%s", payload, source)
		}
		if !tc.env.ContainsBorrowStorage(&ADTType{Name: "Tree"}) {
			t.Errorf("a Tree holds no borrow in:\n%s", source)
		}
		if paths, complete := tc.env.BorrowPaths(&ADTType{Name: "Tree"}); !complete || len(paths) != 1 || paths[0].Path != "$Fork.trees" {
			t.Errorf("the borrows of a Tree are %+v (complete %v) in:\n%s", paths, complete, source)
		}
	}
}

// What a declaration stores is declared before it, whatever the order of
// the source: a payload or a field held by value is the record, not its
// name, so what the record holds is seen in the type that stores it. With
// the record that points back declared first, the sum was checked first,
// its payload was a name, and a Tree counted as holding no borrow.
func TestStoredRecordIsDeclaredFirstInEitherOrder(t *testing.T) {
	declarations := [][2]string{
		{"Forest: type = struct { trees: []Tree, n: u32 }", "Tree: type = Leaf: u8 | Fork: Forest"},
		{"Inner: type = struct { items: []Outer, n: u32 }", "Outer: type = struct { inner: Inner, v: u8 }"},
	}
	for _, pair := range declarations {
		for _, source := range []string{pair[0] + "\n" + pair[1] + "\n", pair[1] + "\n" + pair[0] + "\n"} {
			tc := checkedWithout(t, source)
			if payload, isSum := tc.adtPayloadTypes["Tree"]["Fork"]; isSum {
				if forest, isRecord := payload.(*RecordType); !isRecord || forest.Name != "Forest" {
					t.Errorf("the stored payload of Tree.Fork is %T, want the record Forest, in:\n%s", payload, source)
				}
				if !tc.env.ContainsBorrowStorage(&ADTType{Name: "Tree"}) {
					t.Errorf("a Tree holds no borrow in:\n%s", source)
				}
				if paths, complete := tc.env.BorrowPaths(&ADTType{Name: "Tree"}); !complete || len(paths) != 1 || paths[0].Path != "$Fork.trees" {
					t.Errorf("the borrows of a Tree are %+v (complete %v) in:\n%s", paths, complete, source)
				}
				continue
			}
			outer, _ := tc.env.GetType("Outer")
			if inner, isRecord := outer.(*RecordType).Fields["inner"].(*RecordType); !isRecord || inner.Name != "Inner" {
				t.Errorf("the stored field Outer.inner is %T, want the record Inner, in:\n%s", outer.(*RecordType).Fields["inner"], source)
			}
			if !tc.env.ContainsBorrowStorage(outer) {
				t.Errorf("an Outer holds no borrow in:\n%s", source)
			}
		}
	}
}

// The two analyses that say what borrows a value carries resolve a name
// written before its record all the same: among declarations that store
// each other no order exists, the checker reports that and checks on.
func TestBorrowStorageSeesThroughANameWrittenBeforeItsRecord(t *testing.T) {
	tc := checkedWithout(t, `
Node: type = struct { value: u8, kids: []Node }
`)
	node, _ := tc.env.GetType("Node")
	record := node.(*RecordType)
	name := record.Fields["kids"].(*ArrayType).ElementType
	if _, named := name.(*ADTType); !named {
		t.Fatalf("the stored element of Node.kids is %T, want the name", name)
	}
	if !tc.env.ContainsBorrowStorage(name) {
		t.Errorf("the name of Node holds no borrow, and a Node does")
	}
	if paths, complete := tc.env.BorrowPaths(name); !complete || len(paths) != 1 || paths[0].Path != "kids" {
		t.Errorf("the borrows of the name of Node are %+v (complete %v), want the path kids", paths, complete)
	}
}

// A record that holds itself by value has infinite size and stays
// refused; the name's resolution does not make it a type.
func TestRecordHeldByValueStaysRefused(t *testing.T) {
	tc := checkedSource(t, `
List: type = struct { head: u8, tail: List }
main: (): i32 { l: List; 0 }
`)
	want := "recursive value type List has infinite size"
	if errors := tc.Errors(); !slices.ContainsFunc(errors, func(message string) bool { return strings.Contains(message, want) }) {
		t.Fatalf("want %q among:\n%s", want, strings.Join(errors, "\n"))
	}
}

// An instance of a generic record that names itself is that instance where
// its field is read, as the record that is not generic is.
func TestGenericRecordNamedInItsOwnFieldIsThatInstance(t *testing.T) {
	tc := checkedWithout(t, `
Tree[T]: type = struct { value: T, kids: []Tree[T] }
Step[T]: type = struct { value: T, next: (Step[T]) -> T }

weight: (t: Tree[u8]): u8 = t.value
first: (t: Tree[u8]): u8 = weight(t.kids[0])
deep: (t: Tree[u8]): u8 = t.kids[0].kids[0].kids[0].value
pick: (t: Tree[u8]): Tree[u8] = t.kids[0]
grow: (kids: []Tree[u8]): Tree[u8] = Tree { value: u8(1), kids: kids }
run: (s: Step[u8]): u8 { f: (Step[u8]) -> u8 = s.next; f(s) }
`)
	instance := tc.recordInstantiationCache["Tree_u8"]
	if got := resultOf(t, tc, "pick"); instance == nil || got != Type(instance) {
		t.Errorf("pick returns %v, not the instance Tree[u8]", got)
	}
}

// A name the program writes that is spelled like an instance's symbol is
// no declared type, and the resolution of names does not make it one.
func TestNameSpelledLikeAnInstanceIsNotTheInstance(t *testing.T) {
	tc := checkedSource(t, `
Box[T]: type = struct { item: T }
Tree[T]: type = struct { value: T, kids: []Tree[T] }

take: (b: Box_u8): u8 = u8(0)
give: (b: Box[u8]): u8 = take(b)
leaf: (t: Tree_u8): u8 = u8(0)
root: (t: Tree[u8]): u8 = leaf(t)
`)
	errors := strings.Join(tc.Errors(), "\n")
	for _, name := range []string{"Box_u8", "Tree_u8"} {
		if want := name + " (a type name with no declaration)"; !strings.Contains(errors, want) {
			t.Errorf("want %q among:\n%s", want, errors)
		}
	}
}
