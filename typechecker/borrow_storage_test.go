package typechecker

import (
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/object"
)

func TestBorrowStorageRecursivePayloads(t *testing.T) {
	tc := New(object.NewEnvironment())
	byteType := &PrimitiveType{Name: "u8"}
	view := &ArrayType{IsSlice: true, Length: -1, ElementType: byteType}
	parameter := &ADTType{Name: "T"}
	generic := func(name string, argument Type) Type {
		return &GenericType{Name: name, TypeArgs: []Type{argument}}
	}
	define := func(name string, payload Type) {
		tc.adtTypes[name] = &object.ADTType{
			Name: name, TypeParams: []string{"T"},
			Variants: []*object.ADTVariantDef{{Name: "Value", Payload: "checked"}},
		}
		tc.adtPayloadTypes[name] = map[string]Type{"Value": payload}
	}
	define("Box", parameter)
	define("Phantom", byteType)
	define("Loop", generic("Loop", generic("Box", parameter)))
	define("Changes", &RecordType{Fields: map[string]Type{
		"next":  generic("Changes", view),
		"value": parameter,
	}})
	define("Nested", generic("Box", generic("Phantom", parameter)))
	for _, fixture := range []struct {
		name string
		typ  Type
		want bool
	}{
		{"stored argument", generic("Box", view), true},
		{"phantom argument", generic("Phantom", view), false},
		{"nested phantom", generic("Nested", view), false},
		{"expanding recursion", generic("Loop", byteType), false},
		{"changing recursion", generic("Changes", byteType), true},
		{"owned instantiation", generic("Box", byteType), false},
	} {
		t.Run(fixture.name, func(t *testing.T) {
			if got := tc.Env().ContainsBorrowStorage(fixture.typ); got != fixture.want {
				t.Fatalf("got %v, want %v", got, fixture.want)
			}
		})
	}
}

// The path walk must use the type arguments of each application, and only
// declare a shape complete if it can name every possible borrowed field.
func TestBorrowPathCoverage(t *testing.T) {
	tc := New(object.NewEnvironment())
	byteType := &PrimitiveType{Name: "u8"}
	view := &ArrayType{IsSlice: true, Length: -1, ElementType: byteType}
	span := &ArrayType{IsSpan: true, Length: -1, ElementType: byteType}
	parameter := &ADTType{Name: "T"}
	app := func(name string, arg Type) Type { return &GenericType{Name: name, TypeArgs: []Type{arg}} }
	define := func(name string, payload Type) {
		tc.adtTypes[name] = &object.ADTType{Name: name, TypeParams: []string{"T"}, Variants: []*object.ADTVariantDef{{Name: "V", Payload: "value"}}}
		tc.adtPayloadTypes[name] = map[string]Type{"V": payload}
	}
	define("Box", parameter)
	define("Wrapper", app("Box", app("Box", parameter)))
	define("Loop", app("Loop", app("Box", parameter)))
	define("Tree", &RecordType{Fields: map[string]Type{"here": parameter, "again": app("Tree", parameter)}})
	define("Array", &ArrayType{Length: 1, ElementType: parameter})
	define("Either", &UnionType{Types: []Type{byteType, parameter}})
	define("Both", &IntersectionType{Types: []Type{byteType, parameter}})
	var deep Type = &RecordType{Order: []string{"z", "a"}, Fields: map[string]Type{"z": span, "a": view}}
	for range 64 {
		deep = &RecordType{Fields: map[string]Type{"inner": deep}}
	}
	prefix := strings.Repeat("inner.", 64)
	recursiveRecord := &RecordType{Fields: map[string]Type{"value": span}}
	recursiveRecord.Fields["next"] = recursiveRecord
	for _, c := range []struct {
		name     string
		typ      Type
		want     []BorrowPath
		complete bool
	}{
		{"deep fields in declaration order", deep, []BorrowPath{{prefix + "z", true}, {prefix + "a", false}}, true},
		{"wrapped substitution", app("Wrapper", span), []BorrowPath{{"$V.$V.$V", true}}, true},
		{"same generic nested explicitly", app("Box", app("Box", view)), []BorrowPath{{"$V.$V", false}}, true},
		{"recursive borrowed payload", app("Tree", view), nil, false},
		{"recursive scalar payload", app("Tree", byteType), nil, true},
		{"expanding phantom", app("Loop", view), nil, true},
		{"opaque array", app("Box", app("Array", view)), nil, false},
		{"opaque union", app("Either", span), nil, false},
		{"opaque intersection", app("Both", span), nil, false},
		{"owned array", app("Array", byteType), nil, true},
		{"recursive record", recursiveRecord, nil, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			got, complete := tc.Env().BorrowPaths(c.typ)
			if complete != c.complete || !slices.Equal(got, c.want) {
				t.Fatalf("BorrowPaths = %v, %v; want %v, %v", got, complete, c.want, c.complete)
			}
		})
	}
}

func TestBorrowPathsSharedStorage(t *testing.T) {
	env := New(object.NewEnvironment()).Env()
	diamond := func(leaf Type, depth int) Type {
		for range depth {
			leaf = &RecordType{Order: []string{"a", "b"}, Fields: map[string]Type{"a": leaf, "b": leaf}}
		}
		return leaf
	}
	byteType := &PrimitiveType{Name: "u8"}
	if env.ContainsBorrowStorage(diamond(byteType, 40)) {
		t.Fatal("shared owned subtrees were classified as borrowed")
	}
	if paths, ok := env.BorrowPaths(diamond(byteType, 40)); !ok || len(paths) != 0 {
		t.Fatalf("shared owned storage should have no borrow paths")
	}
	view := &ArrayType{IsSlice: true, Length: -1, ElementType: byteType}
	if paths, ok := env.BorrowPaths(diamond(view, 40)); ok || len(paths) != 0 {
		t.Fatal("an interrupted expansion must discard every partial path")
	}
	if paths, ok := env.BorrowPaths(diamond(view, 12)); !ok || len(paths) != 1<<12 {
		t.Fatalf("representable shared borrows: got %d paths, complete=%t", len(paths), ok)
	}
}

// Exhaust all directed graphs of three record types. A root admits a finite
// path list exactly when it cannot reach a cycle that can still reach a view.
func TestBorrowStorageGraphOracle(t *testing.T) {
	env := New(object.NewEnvironment()).Env()
	view := &ArrayType{IsSlice: true, Length: -1, ElementType: &PrimitiveType{Name: "u8"}}
	const n = 3
	names := [n]string{"a", "b", "c"}
	var presence []bool
	for edges := 0; edges < 1<<(n*n); edges++ {
		var reach [n][n]bool
		for i := range n {
			for j := range n {
				reach[i][j] = edges&(1<<(i*n+j)) != 0
			}
		}
		for k := range n {
			for i := range n {
				for j := range n {
					reach[i][j] = reach[i][j] || reach[i][k] && reach[k][j]
				}
			}
		}
		for mask := 0; mask < 1<<n; mask++ {
			var records [n]*RecordType
			var has [n]bool
			for i := range n {
				records[i] = &RecordType{Fields: make(map[string]Type)}
				for j := range n {
					has[i] = has[i] || (i == j || reach[i][j]) && mask&(1<<j) != 0
				}
			}
			for i, r := range records {
				for j := range n {
					if edges&(1<<(i*n+j)) != 0 {
						r.Fields[names[j]] = records[j]
					}
				}
				if mask&(1<<i) != 0 {
					r.Fields["data"] = view
				}
			}
			for i, r := range records {
				finite := true
				for j := range n {
					if (i == j || reach[i][j]) && reach[j][j] && has[j] {
						finite = false
					}
				}
				paths, complete := env.BorrowPaths(r)
				borrowed := env.ContainsBorrowStorage(r)
				presence = append(presence, borrowed)
				if borrowed != has[i] || complete != finite || complete && (len(paths) > 0) != has[i] {
					t.Fatalf("edges=%09b borrowed=%03b root=%d: want borrowed=%t finite=%t, got borrowed=%t paths=%v complete=%t", edges, mask, i, has[i], finite, borrowed, paths, complete)
				}
			}
		}
	}
	t.Run("Lean", func(t *testing.T) { checkBorrowStorageGraphLean(t, presence) })
}

func cyclicBorrowStorageDiamond(backToRoot bool) (*TypeEnvironment, *RecordType) {
	tc := New(object.NewEnvironment())
	u8 := &PrimitiveType{Name: "u8"}
	tc.adtTypes["Scalar"] = &object.ADTType{
		Name: "Scalar", TypeParams: []string{"T"},
		Variants: []*object.ADTVariantDef{{Name: "Item"}},
	}
	tc.adtPayloadTypes["Scalar"] = map[string]Type{"Item": &ADTType{Name: "T"}}
	scalar := &GenericType{Name: "Scalar", TypeArgs: []Type{u8}}
	leaf := &RecordType{Fields: map[string]Type{}}
	root := leaf
	for range 14 {
		root = &RecordType{Fields: map[string]Type{"left": root, "right": root, "value": scalar}}
	}
	leaf.Fields["back"] = leaf
	if backToRoot {
		leaf.Fields["back"] = root
	}
	return tc.Env(), root
}

func BenchmarkBorrowStorageCyclicDiamond(b *testing.B) {
	for _, backToRoot := range []bool{false, true} {
		b.Run("backToRoot="+strconv.FormatBool(backToRoot), func(b *testing.B) {
			env, root := cyclicBorrowStorageDiamond(backToRoot)
			b.ReportAllocs()
			for b.Loop() {
				if env.ContainsBorrowStorage(root) {
					b.Fatal("unexpected borrowed storage")
				}
			}
		})
	}
}

func TestBorrowStorageCyclicDiamonds(t *testing.T) {
	for _, backToRoot := range []bool{false, true} {
		env, root := cyclicBorrowStorageDiamond(backToRoot)
		// A fixed array delegates its element to the storage-presence query.
		array := &ArrayType{Length: 1, ElementType: root}
		allocs := testing.AllocsPerRun(1, func() {
			paths, complete := env.BorrowPaths(array)
			if !complete || len(paths) != 0 {
				t.Fatalf("borrow-free cyclic diamond, backToRoot=%t: %v, %t", backToRoot, paths, complete)
			}
		})
		// One generic application per unfolded branch would allocate at least
		// 2^14 times. The graph has only 15 distinct record nodes.
		if allocs > 500 {
			t.Errorf("backToRoot=%t: %.0f allocations on 15 record nodes", backToRoot, allocs)
		}
		root.Fields["data"] = &ArrayType{IsSpan: true, ElementType: &PrimitiveType{Name: "u8"}}
		if paths, complete := env.BorrowPaths(array); complete || len(paths) != 0 {
			t.Fatalf("borrowed cyclic diamond, backToRoot=%t: %v, %t", backToRoot, paths, complete)
		}
	}
}

// The phantom argument evaluates a parent before a sibling query of its
// child. The child's initial back edge cannot establish permanent absence.
func TestBorrowStorageProvisionalGenericArgument(t *testing.T) {
	tc := New(object.NewEnvironment())
	tc.adtTypes["Phantom"] = &object.ADTType{
		Name: "Phantom", TypeParams: []string{"T"},
		Variants: []*object.ADTVariantDef{{Name: "Empty"}},
	}
	parent := &UnionType{}
	child := &ArrayType{Length: 1, ElementType: parent}
	parent.Types = []Type{child, &ArrayType{IsSlice: true, ElementType: &PrimitiveType{Name: "u8"}}}
	masked := &GenericType{Name: "Phantom", TypeArgs: []Type{parent}}
	if tc.Env().ContainsBorrowStorage(masked) {
		t.Fatal("the borrow in a phantom argument is not stored")
	}
	root := &UnionType{Types: []Type{masked, child}}
	if !tc.Env().ContainsBorrowStorage(root) {
		t.Fatal("the sibling stores the borrow reached through its parent")
	}
}

func TestBorrowPathsBudgetOnOwnedGenericDiamond(t *testing.T) {
	tc := New(object.NewEnvironment())
	parameter := &ADTType{Name: "T"}
	name := "Leaf"
	tc.adtTypes[name] = &object.ADTType{Name: name, TypeParams: []string{"T"}, Variants: []*object.ADTVariantDef{{Name: "Value"}}}
	tc.adtPayloadTypes[name] = map[string]Type{"Value": parameter}
	for i := range 17 {
		child := name
		name = "Layer" + strconv.Itoa(i)
		tc.adtTypes[name] = &object.ADTType{Name: name, TypeParams: []string{"T"}, Variants: []*object.ADTVariantDef{{Name: "Left"}, {Name: "Right"}}}
		tc.adtPayloadTypes[name] = map[string]Type{
			"Left":  &GenericType{Name: child, TypeArgs: []Type{parameter}},
			"Right": &GenericType{Name: child, TypeArgs: []Type{parameter}},
		}
	}
	root := func(arg Type) Type { return &GenericType{Name: name, TypeArgs: []Type{arg}} }
	u8 := &PrimitiveType{Name: "u8"}
	if paths, complete := tc.Env().BorrowPaths(root(u8)); !complete || len(paths) != 0 {
		t.Fatal("a borrow-free shape has a complete empty list regardless of its unfolded size")
	}
	if paths, complete := tc.Env().BorrowPaths(root(&ArrayType{IsSlice: true, ElementType: u8})); complete || len(paths) != 0 {
		t.Fatal("an over-budget shape containing a borrow must discard its partial list")
	}
}

func TestBorrowStorageSharedGenericArguments(t *testing.T) {
	tc := New(object.NewEnvironment())
	tc.adtTypes["Pair"] = &object.ADTType{
		Name: "Pair", TypeParams: []string{"T", "U"},
		Variants: []*object.ADTVariantDef{{Name: "Left"}, {Name: "Right"}},
	}
	tc.adtPayloadTypes["Pair"] = map[string]Type{"Left": &ADTType{Name: "T"}, "Right": &ADTType{Name: "U"}}
	var typ Type = &PrimitiveType{Name: "u8"}
	for range 14 {
		typ = &GenericType{Name: "Pair", TypeArgs: []Type{typ, typ}}
	}
	allocs := testing.AllocsPerRun(1, func() {
		if tc.Env().ContainsBorrowStorage(typ) {
			t.Fatal("shared scalar generic arguments were classified as borrowed")
		}
	})
	if allocs > 500 {
		t.Fatalf("%.0f allocations on 14 shared generic applications", allocs)
	}
}
