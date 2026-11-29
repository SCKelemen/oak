package compiler

import (
	"fmt"
	"strings"
	"testing"
)

func TestScalarCastRefinementAccess(t *testing.T) {
	const prefix = "Positive: type = u8 where value > u8(0)\nSmall: type = u8 where value < u8(4)\n"
	for _, tc := range []struct {
		name, field, target string
		writable, ok        bool
	}{
		{"read base as positive", "u8", "Positive", false, false},
		{"read different refinement", "[2]Small", "Positive", false, false},
		{"write base to positive field", "[2]Positive", "u8", true, false},
		{"read base through refined span", "u8", "Positive", true, false},
		{"write different refinement", "Small", "Positive", true, false},
		{"read refined as base", "[2]Positive", "u8", false, true},
		{"read exact refinement", "Positive", "Positive", false, false},
		{"write exact refinement", "[2]Positive", "Positive", true, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			mode, op := "[]", "view_as"
			if tc.writable {
				mode, op = "[*]", "span_as"
			}
			src := prefix + fmt.Sprintf("Row: type = struct { cell: %s }\ncount: (rows: %sRow): u32 { flat: %s%s = %s[%s](rows); len(flat) }", tc.field, mode, mode, tc.target, op, tc.target)
			_, err := New().WithSource("access.oak", src).Check().Get()
			if tc.ok && err != nil {
				t.Fatal(err)
			}
			if !tc.ok {
				cause := "field cell of Row holds the refinement"
				if tc.target != "u8" {
					cause = "not the refinement " + tc.target
				}
				if err == nil || !strings.Contains(err.Error(), "OAK-T0604") || !strings.Contains(err.Error(), cause) {
					t.Fatalf("expected OAK-T0604 for %q, got %v", cause, err)
				}
			}
		})
	}
}

func TestScalarCastRespectsRecordVisibility(t *testing.T) {
	for _, access := range []string{"transparent", "opaque", "sealed"} {
		for _, writable := range []bool{false, true} {
			t.Run(fmt.Sprintf("%s/writable=%t", access, writable), func(t *testing.T) {
				decl, binding, mode, op := "pub", "h := ", "[]", "view_as"
				switch access {
				case "opaque":
					decl = "pub(opaque)"
				case "sealed":
					binding = "h: { Handle: type } = "
				}
				if writable {
					mode, op = "[*]", "span_as"
				}
				read := "count: (rows: " + mode + "%s): u32 { flat: " + mode + "u8 = " + op + "[u8](rows); len(flat) }"
				root := writeModule(t, map[string]string{
					"oak.mod":            helloManifest,
					"handles/handle.oak": "package handles\n" + decl + " Handle: type = struct { cell: u8 }\npub " + fmt.Sprintf(read, "Handle") + "\n",
					"main.oak":           "package main\n" + binding + "import(\"example.com/hello/handles\")\n" + fmt.Sprintf(read, "h.Handle") + "\nmain: (): i32 = 42\n",
				})
				_, err := New().WithPackageDir(root).Check().Get()
				if access == "transparent" && err != nil {
					t.Fatal(err)
				}
				if access != "transparent" && (err == nil || !strings.Contains(err.Error(), "cannot reinterpret")) {
					t.Fatalf("expected a hidden representation diagnostic, got %v", err)
				}
			})
		}
	}
}

func TestScalarCastRefinedCStorage(t *testing.T) {
	const src = `
Positive: type = u8 where value > u8(0)
Row: type = struct { a: Positive, b: Positive }
write: (rows: [*]Row): () {
  rows[0].b = Positive(u8(32))
}
read: (rows: []Row): u8 {
  flat: []u8 = view_as[u8](rows)
  flat[0] + view_as[u8](rows)[1]
}
main: (): i32 {
  rows: [1]Row = [Row { a: Positive(u8(10)), b: Positive(u8(1)) }]
  write(span(&rows))
  i32(read(view(&rows)))
}`
	code, abnormal := buildAndRun(t, "refined_storage", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%t), want 42", code, abnormal)
	}
}

func TestScalarSpanInlineOwner(t *testing.T) {
	const row = "Row: type = struct { a: u8, b: u8 }\n"
	const makeRows = "rows: [1]Row = [Row { a: 10, b: 20 }]\n"
	const flat = "flat: [*]u8 = span_as[u8](span(&rows))\n"
	src := row + "main: (): i32 {\n" + makeRows + "{\n" + flat + "flat[1] = 32\n}\ni32(rows[0].a + rows[0].b)\n}"
	code, abnormal := buildAndRun(t, "inline_scalar_span", src)
	if abnormal || code != 42 {
		t.Fatalf("compiled exit = (%d,%t), want 42", code, abnormal)
	}
	for _, conflict := range []string{"rows[0].a = 1", "again: [*]u8 = span_as[u8](span(&rows))"} {
		bad := row + "main: (): i32 {\n" + makeRows + flat + conflict + "\n i32(flat[1])\n}"
		_, err := New().WithSource("alias.oak", bad).Check().Get()
		if err == nil || !strings.Contains(err.Error(), "borrowcheck failed") {
			t.Fatalf("expected conflicting loan for %q, got %v", conflict, err)
		}
	}
}
