package compiler

import (
	"fmt"
	"strings"
	"testing"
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
  v: []u8 = right(p)
  w: []u8 = flag ? v | p.first
  x: []u8 = identity(w)
  x
}
main: (): i32 {
  a: [1]u8 = [u8(19)]
  b: [1]u8 = [u8(23)]
  p: Pair = Pair { first: view(&a), second: view(&b) }
  left: []u8 = choose(p, false)
  rightValue: []u8 = choose(p, true)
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
