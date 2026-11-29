package typechecker

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"

	"github.com/SCKelemen/oak/object"
)

// Rows use the executable Lean bridge's storage graph format. Nodes 0 and 1
// are the bodies of two nominal types with independent parameter bindings.
type borrowSourceFixture struct {
	Nodes [][]int `json:"nodes"`
	Width int     `json:"width"`
	Roots []int   `json:"roots"`
}

func borrowSourceResults(f borrowSourceFixture) string {
	tc := New(object.NewEnvironment())
	names := []string{"First", "Second"}
	params := []string{"T", "U"}
	byteType := &PrimitiveType{Name: "u8"}
	view := &ArrayType{IsSlice: true, ElementType: byteType}
	var typ func(int) Type
	typ = func(index int) Type {
		row := f.Nodes[index]
		switch row[0] {
		case 0:
			return byteType
		case 1:
			return view
		case 2:
			return &ADTType{Name: params[row[1]]}
		case 3:
			var members []Type
			for _, child := range row[1:] {
				members = append(members, typ(child))
			}
			return &UnionType{Types: members}
		default:
			app := &GenericType{Name: names[row[1]]}
			for _, child := range row[2:] {
				app.TypeArgs = append(app.TypeArgs, typ(child))
			}
			return app
		}
	}
	for i, name := range names {
		tc.adtTypes[name] = &object.ADTType{Name: name, TypeParams: params, Variants: []*object.ADTVariantDef{{Name: "V"}}}
		tc.adtPayloadTypes[name] = map[string]Type{"V": typ(i)}
	}
	var bits []byte
	for mask := range 1 << f.Width {
		args := make([]Type, f.Width)
		for i := range args {
			args[i] = byteType
			if mask&(1<<i) != 0 {
				args[i] = view
			}
		}
		for _, root := range f.Roots {
			b := byte('0')
			if tc.Env().ContainsBorrowStorage(&GenericType{Name: names[root], TypeArgs: args}) {
				b = '1'
			}
			bits = append(bits, b)
		}
	}
	return string(bits)
}

func TestBorrowSourcesLean(t *testing.T) {
	lake, err := exec.LookPath("lake")
	if err != nil {
		if os.Getenv("OAK_REQUIRE_BORROW_PRESENCE_LEAN") != "" {
			t.Fatal(err)
		}
		t.Skip("lake unavailable for generic borrow-source comparison")
	}
	// Direct descriptors, both parameter slots, self and mutual recursion,
	// swapped and phantom inputs, new intrinsic borrows, and nested applications.
	bodies := [][]int{{}, {3}, {4}, {5}, {6}, {7}, {8, 7}, {9, 4}, {10}, {11}, {7, 4}, {6, 5}, {10, 11}, {8, 11}}
	var input bytes.Buffer
	var want []string
	for _, first := range bodies {
		for _, second := range bodies {
			f := borrowSourceFixture{Width: 2, Roots: []int{0, 1}, Nodes: [][]int{
				append([]int{3}, first...), append([]int{3}, second...),
				{0}, {1}, {2, 0}, {2, 1},
				{4, 0, 4, 5}, {4, 1, 5, 4}, {4, 0, 2, 5}, {4, 1, 3, 2},
				{4, 0, 7, 5}, {4, 1, 4, 6},
			}}
			if err := json.NewEncoder(&input).Encode(f); err != nil {
				t.Fatal(err)
			}
			want = append(want, borrowSourceResults(f))
		}
	}
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()
	dir := filepath.Join("..", "spec", "lean")
	build := exec.CommandContext(ctx, lake, "build", "Oak.BorrowSources")
	build.Dir = dir
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("Lean build: %v\n%s", err, out)
	}
	cmd := exec.CommandContext(ctx, lake, "env", "lean", "--run", "CheckBorrowSources.lean")
	cmd.Dir, cmd.Stdin = dir, &input
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("Lean oracle: %v\n%s", err, out)
	}
	got := bytes.Fields(out)
	if len(got) != len(want) {
		t.Fatalf("Lean returned %d tables for %d graphs: %.120s", len(got), len(want), out)
	}
	for i, row := range want {
		if string(got[i]) != row {
			t.Fatalf("body pair (%v, %v): Go=%s, Lean=%s", bodies[i/len(bodies)], bodies[i%len(bodies)], row, got[i])
		}
	}
	t.Logf("Go and Lean agree on %d generic decisions in %d graphs", len(want)*8, len(want))
}
