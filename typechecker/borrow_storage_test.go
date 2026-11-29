package typechecker

import (
	"slices"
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
				if env.ContainsBorrowStorage(r) != has[i] || complete != finite || complete && (len(paths) > 0) != has[i] {
					t.Fatalf("edges=%09b borrowed=%03b root=%d: want borrowed=%t finite=%t, got paths=%v complete=%t", edges, mask, i, has[i], finite, paths, complete)
				}
			}
		}
	}
}
