package compiler

import (
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The theorem decider is handed a constant table only when a function or
// theorem names it, and only up to proofTableElements, so nothing is
// allocated for the rest (ProofConstantTables). Building every unwritten
// top-level array made `oak prove` take gigabytes on a package with a
// large zeroed buffer and fail to allocate one of 2^60 bytes, though no
// theorem read either. The program is parsed, not checked: the tables are
// read off the syntax, and no interpreter allocates the large globals.
func TestProofConstantTablesOnlyReadAndSmall(t *testing.T) {
	src := `
huge: [1152921504606846976]u8
wide: [4294967296]u8 = [4294967296]u8{}
small: [4]u32 = [4]u32{ 1, 2, 3, 4 }
signed: [2]i8 = [2]i8{ -1, 2 }
over: [4097]u32
unread: [4]u32 = [4]u32{ 5, 6, 7, 8 }
written: [2]u32 = [2]u32{ 1, 2 }
floats: [2]f32 = [2]f32{ 1.0, 2.0 }

touch: (): u32 = {
  written[0] = u32(9)
  huge[0] == u8(0) && wide[1] == u8(0) ? over[4096] | written[1]
}

reads: theorem (i: u32) { i >= u32(4) || small[i] >= u32(1) || signed[0] < i8(0) || floats[0] > f32(0.0) }
main: (): i32 = 0
`
	p := parser.New(layout.New(scanner.New(src)))
	root := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse: %s", strings.Join(errs, "; "))
	}
	tables := ProofConstantTables(root)
	var names []string
	for name := range tables {
		names = append(names, name)
	}
	sort.Strings(names)
	if strings.Join(names, " ") != "signed small" {
		t.Fatalf("tables %v, want [signed small]: huge, wide and over past the bound, unread named by no body, written written, floats not integers", names)
	}
	if got := tables["small"]; got.Width != 32 || got.Signed || len(got.Values) != 4 || got.Values[3] != 4 {
		t.Errorf("small = %+v", got)
	}
	if got := tables["signed"]; got.Width != 8 || !got.Signed || len(got.Values) != 2 || got.Values[0] != 0xFF {
		t.Errorf("signed = %+v", got)
	}
}
