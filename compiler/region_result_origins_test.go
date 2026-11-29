package compiler

import (
	"fmt"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

const regionOriginPrelude = `Pair[R]: type = struct { first: View[u8,R], second: View[u8,R] }
Wrapper[R]: type = struct { data: View[u8,R] }
right[R]: (pair: Pair[R]): View[u8,R] = pair.second
wrapRight[R]: (pair: Pair[R]): Wrapper[R] = Wrapper { data: pair.second }
identity[R]: (src: View[u8,R]): View[u8,R] = src
`

// Renaming or storing a result must preserve every owner permitted by its
// callee's region contract. The callee is free to select either field.
func TestSingleRegionResultOrigins(t *testing.T) {
	for _, form := range []struct{ name, body string }{
		{"direct", "right(pair)"},
		{"binding", "v := right(pair); v"},
		{"binding alias", "v := right(pair); w := v; w"},
		{"subslice", "v := right(pair); w := subslice(v, 0, 1); w"},
		{"another call", "v := right(pair); w := identity(v); w"},
		{"copied into record", "v := right(pair); w: Wrapper = Wrapper { data: v }; w.data"},
		{"record result", "w := wrapRight(pair); w.data"},
		{"record copy", "w := wrapRight(pair); x := w; x.data"},
		{"record field alias", "w := wrapRight(pair); v := w.data; v"},
	} {
		for _, fields := range []struct {
			name, first, second string
			accept              bool
		}{
			{"both allowed", "src", "src", true},
			{"first local", "view(&local)", "src", false},
			{"second local", "src", "view(&local)", false},
			{"both local", "view(&local)", "view(&local)", false},
		} {
			t.Run(form.name+"/"+fields.name, func(t *testing.T) {
				source := regionOriginPrelude + fmt.Sprintf(`choose[R]: (src: View[u8,R]): View[u8,R] {
 local: [1]u8
 pair: Pair = Pair { first: %s, second: %s }
 %s
}`, fields.first, fields.second, form.body)
				_, err := New().WithSource("origin.oak", source).Check().Get()
				if fields.accept {
					if err != nil {
						t.Fatal(err)
					}
				} else if err == nil || !strings.Contains(err.Error(), "OAK-B0113") {
					t.Fatalf("expected region rejection, got %v", err)
				}
			})
		}
	}
}

// A single region on a record parameter admits every path of that
// parameter as a backing owner, including when the paths differ.
func TestSingleRegionResultWithSeveralAllowedPaths(t *testing.T) {
	const source = regionOriginPrelude + `choose[R]: (p: Pair[R], flag: Bool): View[u8,R] {
  v := right(p)
  w := flag ? v | p.first
  x := identity(w)
  x
}
main: (): i32 {
  a: [1]u8 = [u8(19)]
  b: [1]u8 = [u8(23)]
  p: Pair = Pair { first: view(&a), second: view(&b) }
  left := choose(p, false)
  rightValue := choose(p, true)
  i32(left[0]) + i32(rightValue[0])
}`
	if code, abnormal := buildAndRun(t, "multiple_owners", source); code != 42 || abnormal {
		t.Fatalf("compiled exit %d, abnormal %v", code, abnormal)
	}
	if code := interpretChecked(t, source); code != 42 {
		t.Fatalf("interpreted exit %d", code)
	}
}

func TestLeanRegionResultOriginsCorrespondence(t *testing.T) {
	lake := findLake()
	if lake == "" {
		t.Skip("Lean toolchain unavailable")
	}
	var driver strings.Builder
	driver.WriteString("import Oak.RegionResultOrigins\nopen Oak.RegionResultOrigins\n")
	// The two parameter fields both outlive the callee but have distinct
	// identities. The third candidate belongs to the callee.
	arguments := []string{"a", "b", "view(&local)"}
	for i, first := range arguments {
		for j, second := range arguments {
			for _, body := range []struct{ source, model string }{
				{"v", "pure v"},
				{"identity(v)", "callResult 7 [v]"},
				{"flag ? v | b", "callResult 8 [v, .one 1]"},
			} {
				src := regionOriginPrelude + fmt.Sprintf(`choose[R]: (p: Pair[R], flag: Bool): View[u8,R] {
  a := p.first
  b := p.second
  local: [1]u8
  pair: Pair = Pair { first: %s, second: %s }
  v := right(pair)
  result := %s
  result
}`, first, second, body.source)
				_, err := New().WithSource("correspondence.oak", src).Check().Get()
				if err != nil && !strings.Contains(err.Error(), "OAK-B0113") {
					t.Fatalf("unexpected diagnostic: %v\n%s", err, src)
				}
				fmt.Fprintf(&driver, "example : ((do let v ← callResult %d [.one %d, .one %d]; %s).map (admit [0,1])) = some %t := by decide\n", i, i, j, body.model, err == nil)
			}
		}
	}
	checkBorrowCorrespondence(t, lake, "Oak.RegionResultOrigins", driver.String())
}

func TestDeepAndGenericRegionPaths(t *testing.T) {
	var layers strings.Builder
	layers.WriteString("Leaf[R]: type = struct { data: View[u8,R] }\n")
	last := "Leaf"
	for i := range 20 {
		name := fmt.Sprintf("Layer%d", i)
		fmt.Fprintf(&layers, "%s[R]: type = struct { inner: %s[R] }\n", name, last)
		last = name
	}
	record := last + "[R]"
	read := "p" + strings.Repeat(".inner", 20) + ".data"
	const wrapped = "Wrapped[View[u8,R]]"
	const sums = "Box[T]: type = Full: T | Empty\nWrapped[T]: type = Pack: Box[Box[T]]\n"
	for _, c := range []struct {
		name, decls, param, result, expression string
		local                                  bool
	}{
		{"record identity", layers.String(), record, record, "p", false},
		{"record projection", layers.String(), record, "View[u8,R]", read, false},
		{"record rejects local", layers.String(), record, "View[u8,R]", "{ local: [1]u8; view(&local) }", true},
		{"generic identity", sums, wrapped, wrapped, "p", false},
		{"generic rejects local payload", sums, wrapped, wrapped, "{ local: [1]u8; .Pack(.Full(.Full(view(&local)))) }", true},
	} {
		t.Run(c.name, func(t *testing.T) {
			source := fmt.Sprintf("%spass[R]: (p: %s): %s = %s", c.decls, c.param, c.result, c.expression)
			_, err := New().WithSource("deep_region.oak", source).Check().Get()
			if c.local {
				if err == nil || !strings.Contains(err.Error(), "OAK-B0113") || !strings.Contains(err.Error(), `local owner "local"`) {
					t.Fatalf("expected the local owner in the region diagnostic, got %v", err)
				}
			} else if err != nil {
				t.Fatal(err)
			}
		})
	}
}

// Compare the executable Go path list with the finite storage model, through
// successive applications of a declaration whose argument is itself generic.
func TestLeanBorrowPathCoverageCorrespondence(t *testing.T) {
	lake := findLake()
	if lake == "" {
		t.Skip("Lean toolchain unavailable")
	}
	const decls = "Box[T]: type = Full: T | Empty\nWrapped[T]: type = Pack: Box[Box[T]]"
	model, err := New().WithSource("wrapped.oak", decls).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	var driver strings.Builder
	driver.WriteString(`import Oak.BorrowPathCoverage
open Oak.BorrowPathCoverage
def wrapped : Shape := .field "$Pack" (.field "$Full" (.field "$Full" (.parameter 0)))
`)
	byteType := &typechecker.PrimitiveType{Name: "u8"}
	for _, leaf := range []struct {
		typ   typechecker.Type
		shape string
	}{
		{byteType, ".owned"},
		{&typechecker.ArrayType{IsSlice: true, Length: -1, ElementType: byteType}, "(.descriptor false)"},
		{&typechecker.ArrayType{IsSpan: true, Length: -1, ElementType: byteType}, "(.descriptor true)"},
		{&typechecker.StringType{}, "(.container (.descriptor false))"},
	} {
		typ, shape := leaf.typ, leaf.shape
		for depth := 0; depth <= 8; depth++ {
			paths, complete := model.TypeChecker.Env().BorrowPaths(typ)
			expected := "none"
			if complete {
				var entries []string
				for _, path := range paths {
					var parts []string
					if path.Path != "" {
						for _, field := range strings.Split(path.Path, ".") {
							parts = append(parts, strconv.Quote(field))
						}
					}
					entries = append(entries, fmt.Sprintf("([%s], %t)", strings.Join(parts, ", "), path.Span))
				}
				expected = "some [" + strings.Join(entries, ", ") + "]"
			}
			fmt.Fprintf(&driver, "example : paths (fun _ => none) %s = %s := by decide\n", shape, expected)
			typ = &typechecker.GenericType{Name: "Wrapped", TypeArgs: []typechecker.Type{typ}}
			shape = "(substitute (fun _ => " + shape + ") wrapped)"
		}
	}
	checkBorrowCorrespondence(t, lake, "Oak.BorrowPathCoverage", driver.String())
}

func TestRegionIncludesArrayInGenericPayload(t *testing.T) {
	const source = `Stored[T]: type = Many: [1]T
Inputs[R]: type = struct { plain: View[u8,R], other: Stored[%s] }
copy[R]: (p: Inputs[R]): Inputs[R] = p`
	for _, element := range []string{"u8", "View[u8,R]"} {
		t.Run(element, func(t *testing.T) {
			_, err := New().WithSource("payload.oak", fmt.Sprintf(source, element)).Check().Get()
			if element == "u8" {
				if err != nil {
					t.Fatal(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), "OAK-B0113") {
				t.Fatalf("expected an untrackable return field diagnostic, got %v", err)
			}
		})
	}
}
