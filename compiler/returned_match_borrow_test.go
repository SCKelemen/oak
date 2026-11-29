package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

const returnedMatchPrelude = `Boxed[T]: type = Full: T | Empty
box[R]: (src: View[u8, R]): Boxed[View[u8, R]] = .Full(src)
`

func returnedMatchProgram(first, second, rightBinder, left, right string) string {
	return returnedMatchPrelude + fmt.Sprintf(`choose: (src: []u8, flag: Bool): []u8 {
  local: [1]u8
  a: Boxed[[]u8] = box(%s)
  b: Boxed[[]u8] = box(%s)
  flag ? { a ? | .Full(v) => %s | .Empty => src } | { b ? | .Full(%s) => %s | .Empty => src }
}`, first, second, left, rightBinder, right)
}

func TestReturnedMatchBorrowOrigins(t *testing.T) {
	for _, tc := range []struct {
		name, first, second, rightBinder, left, right string
		reject                                        bool
	}{
		{"local in first arm", "view(&local)", "src", "v", "v", "v", true},
		{"local in second arm", "src", "view(&local)", "v", "v", "v", true},
		{"renamed sibling", "view(&local)", "src", "item", "v", "item", true},
		{"both borrow parameter", "src", "src", "v", "v", "v", false},
		{"unused local payload", "view(&local)", "src", "v", "src", "v", false},
		{"later unused local payload", "src", "view(&local)", "v", "v", "src", false},
		{"arm-local aliases", "src", "src", "v", "{ tmp := v; tmp }", "{ tmp := v; tmp }", false},
		{"local via arm-local alias", "view(&local)", "src", "v", "{ tmp := v; tmp }", "{ tmp := v; tmp }", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			checkReturnedMatch(t, returnedMatchProgram(tc.first, tc.second, tc.rightBinder, tc.left, tc.right), tc.reject)
		})
	}
	t.Run("owned payload sliced", func(t *testing.T) {
		checkReturnedMatch(t, returnedMatchPrelude+`choose: (src: []u8): []u8 {
  local: [2]u8
  b: Boxed[[2]u8] = .Full(local)
  b ? | .Full(v) => v[0:1] | .Empty => src
}`, true)
	})
	t.Run("copy of array payload", func(t *testing.T) {
		checkReturnedMatch(t, returnedMatchPrelude+`choose: (src: []u8): []u8 {
  local: [2]u8; b: Boxed[[2]u8] = .Full(local)
  b ? | .Full(v) => { tmp := v; tmp[0:1] } | .Empty => src
}`, true)
	})
	const row = "Row: type = struct { cells: [2]u8 }\n"
	t.Run("owned field of value parameter", func(t *testing.T) {
		checkReturnedMatch(t, row+"choose: (src: []u8, row: Row): []u8 = row.cells[0:1]", true)
	})
	t.Run("owned field behind caller view", func(t *testing.T) {
		checkReturnedMatch(t, row+"choose[R]: (rows: View[Row,R]): View[u8,R] = rows[0].cells[0:1]", false)
	})
	t.Run("two caller regions at the same depth", func(t *testing.T) {
		checkReturnedMatch(t, returnedMatchPrelude+`choose[A,B]: (src: View[u8,A], other: View[u8,B], flag: Bool): View[u8,A] {
  a := box(other); b := box(src)
  flag ? { a ? | .Full(v) => v | .Empty => src } | { b ? | .Full(v) => v | .Empty => src }
}`, true)
	})
	t.Run("same-named payload fields with distinct owners", func(t *testing.T) {
		checkReturnedMatch(t, `Boxed[T]: type = Full: T | Empty
Packet[R]: type = struct { bytes: View[u8,R] }
box[R]: (src: View[u8,R]): Boxed[Packet[R]] = .Full(Packet { bytes: src })
choose: (src: []u8, flag: Bool): []u8 {
  local: [1]u8
  a: Boxed[Packet] = box(view(&local))
  b: Boxed[Packet] = box(src)
  flag ? { a ? | .Full(v) => v.bytes | .Empty => src } | { b ? | .Full(v) => v.bytes | .Empty => src }
}`, true)
	})
	t.Run("nested binding ends before outer payload is returned", func(t *testing.T) {
		checkReturnedMatch(t, returnedMatchPrelude+`choose: (src: []u8): []u8 {
  local: [1]u8; a := box(src); b := box(view(&local))
  a ? | .Full(v) => { _ = b ? | .Full(v) => len(v) | .Empty => u32(0); v } | .Empty => src
}`, false)
	})
}

func TestMatchPayloadPreservesLiveLoan(t *testing.T) {
	const local = "local: [1]u8; v := view(&local); b := box(src); "
	for _, tc := range []struct{ name, body, code string }{
		{"restored parameter", "b := box(src); _ = b ? | .Full(src) => len(src) | .Empty => u32(0); src", ""},
		{"parameter in sibling arm", "b := box(src); b ? | .Full(src) => src | .Empty => src", ""},
		{"payload shadows its scrutinee", "b := box(src); b ? | .Full(b) => b | .Empty => src", ""},
		{"write inside arm", local + "_ = b ? | .Full(v) => { local[0] = 3; len(v) } | .Empty => u32(0); src", "OAK-B0103"},
		{"write after arm", local + "_ = b ? | .Full(v) => len(v) | .Empty => u32(0); local[0] = 3; src", "OAK-B0103"},
		{"writable child still suspends its parent", "local: [2]u8; p := span(&local); v := subslice(p, 0, 1); b := box(src); _ = b ? | .Full(v) => { p[0] = 3; len(v) } | .Empty => u32(0); src", "OAK-B0107"},
		{"hidden child blocks an overlapping sibling", "local: [2]u8; p := span(&local); v := subslice(p, 0, 1); b := box(src); _ = b ? | .Full(v) => { w := subslice(p, 0, 1); len(w) } | .Empty => u32(0); src", "OAK-B0108"},
		{"writable parent visible after arm", "local: [2]u8; v := span(&local); b := box(src); _ = b ? | .Full(v) => len(v) | .Empty => u32(0); v[0] = 3; src", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			program := returnedMatchPrelude + "choose: (src: []u8): []u8 { " + tc.body + " }"
			_, err := New().WithSource("shadow.oak", program).Check().Get()
			if tc.code == "" && err != nil || tc.code != "" && (err == nil || !strings.Contains(err.Error(), tc.code)) {
				t.Fatalf("expected diagnostic %q, got %v", tc.code, err)
			}
			if err != nil && strings.Contains(err.Error(), "$arm:") {
				t.Errorf("diagnostic exposed an internal borrow name: %v", err)
			}
		})
	}
}

func checkReturnedMatch(t *testing.T, source string, reject bool) {
	t.Helper()
	_, err := New().WithSource("returned_match.oak", source).Check().Get()
	if !reject && err != nil {
		t.Fatal(err)
	}
	if reject && (err == nil || !strings.Contains(err.Error(), "OAK-B0113")) {
		t.Fatalf("expected a returned-borrow region diagnostic, got %v", err)
	}
}

func TestE2EReturnedMatchBorrowOrigins(t *testing.T) {
	// The C backend monomorphizes named record arguments to a generic ADT.
	// Each arm projects the descriptor field of its own matched record.
	const program = `Boxed[T]: type = Full: T | Empty
Packet[R]: type = struct { bytes: View[u8,R] }
box[R]: (src: View[u8,R]): Boxed[Packet[R]] = .Full(Packet { bytes: src })
choose: (src: []u8, flag: Bool): []u8 {
  a: Boxed[Packet] = box(subslice(src, 0, 1))
  b: Boxed[Packet] = box(subslice(src, 1, 1))
  flag ? { a ? | .Full(v) => { tmp: []u8 = v.bytes; tmp } | .Empty => src } | { b ? | .Full(v) => { tmp: []u8 = v.bytes; tmp } | .Empty => src }
}
shadow: (src: []u8): []u8 {
  b := box(subslice(src, 1, 1))
  n := b ? | .Full(src) => src.bytes[0] | .Empty => u8(0)
  m := b ? | .Full(b) => b.bytes[0] | .Empty => u8(0)
  assert(n == 25 && m == 25)
  src
}
main: (): i32 {
  data: [2]u8 = [u8(17), u8(25)]
  v: []u8 = view(&data)
  a: []u8 = choose(v, true)
  b: []u8 = choose(v, false)
  c: []u8 = shadow(v)
  assert(a[0] == 17 && b[0] == 25 && c[0] == 17)
  42
}`
	if code, abnormal := buildAndRun(t, "returned_match", program); code != 42 || abnormal {
		t.Fatalf("compiled exit %d, abnormal %v", code, abnormal)
	}
	if code := interpretChecked(t, program); code != 42 {
		t.Fatalf("interpreted exit %d, want 42", code)
	}
}

// Check the production source verdict against the executable Lean rule.
// Each arm varies its scrutinee's owner and whether its payload is returned.
// Sibling binders either share a spelling or have distinct names.
func TestLeanReturnedMatchBorrowCorrespondence(t *testing.T) {
	lake := findLake()
	if lake == "" {
		t.Skip("Lean toolchain unavailable")
	}
	var driver strings.Builder
	driver.WriteString("import Oak.ReturnedMatchBorrow\nopen Oak.ReturnedMatchBorrow\n")
	type arm struct{ argument, body, model string }
	arms := func(name string, id int) []arm {
		var cases []arm
		for owner, argument := range []string{"src", "view(&local)"} {
			for _, use := range []bool{false, true} {
				body, model := "src", "(.borrow 0)"
				if use {
					body = "{ tmp := " + name + "; tmp }"
					model = fmt.Sprintf("(.bind 3 (.use %d) (.use 3))", id)
				}
				matched := fmt.Sprintf("(.choice (.bind %d (.borrow %d) %s) (.borrow 0))", id, owner, model)
				cases = append(cases, arm{argument, body, matched})
			}
		}
		return cases
	}
	for i, name := range []string{"v", "w"} {
		for _, left := range arms("v", 1) {
			for _, right := range arms(name, 1+i) {
				source := returnedMatchProgram(left.argument, right.argument, name, left.body, right.body)
				_, err := New().WithSource("correspondence.oak", source).Check().Get()
				if err != nil && !strings.Contains(err.Error(), "OAK-B0113") {
					t.Fatalf("unexpected diagnostic: %v\n%s", err, source)
				}
				fmt.Fprintf(&driver, "example : admit 1 (fun _ => none) [0] (.choice %s %s) = %t := by decide\n", left.model, right.model, err == nil)
			}
		}
	}
	checkBorrowCorrespondence(t, lake, "Oak.ReturnedMatchBorrow", driver.String())
}

func checkBorrowCorrespondence(t *testing.T, lake, module, source string) {
	t.Helper()
	dir := filepath.Join("..", "spec", "lean")
	build := exec.Command(lake, "build", module)
	build.Dir = dir
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("Lean build: %v\n%s", err, out)
	}
	path := filepath.Join(t.TempDir(), "BorrowCorrespondence.lean")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	check := exec.Command(lake, "env", "lean", path)
	check.Dir = dir
	if out, err := check.CombinedOutput(); err != nil {
		t.Fatalf("Lean disagrees with the checked source: %v\n%s", err, out)
	}
}
