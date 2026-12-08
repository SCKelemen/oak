package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// D111: a refinement's helper, a literal's view and a view of an owned
// Buffer must be written after every type and helper they name, and at
// file scope rather than inside the expression that first needs them.
func TestD111HelperEmission(t *testing.T) {
	cases := []struct {
		name   string
		source string
		check  func(t *testing.T, generated string)
	}{
		{
			name: "refinement names a record",
			source: "Slot: type = struct { x: u8, y: u8 }\n" +
				"Small: type = u8 where Slot{ x: value, y: 0 }.x < 4\n" +
				"main: (): i32 = 0\n",
			check: func(t *testing.T, generated string) {
				t.Helper()
				record := strings.Index(generated, "typedef struct oak_Slot {")
				guard := strings.Index(generated, "static inline oak_Small oak_refine_oak_Small( u8 value ) {")
				if record < 0 || guard < 0 || record > guard {
					t.Fatalf("the refinement guard is emitted before its record (record %d, guard %d):\n%s", record, guard, generated)
				}
			},
		},
		{
			name: "refinement predicate holds a list literal",
			source: "Small: type = u8 where [value, u8(2), u8(3)][0] < u8(4)\n" +
				"main: (): i32 = 0\n",
			check: func(t *testing.T, generated string) {
				t.Helper()
				view := strings.Index(generated, "typedef struct oak_view_u8 {")
				guard := strings.Index(generated, "static inline oak_Small oak_refine_oak_Small( u8 value ) {")
				if view < 0 || guard < 0 || view > guard {
					t.Fatalf("the list's view is emitted after the refinement guard (view %d, guard %d):\n%s", view, guard, generated)
				}
				if !strings.Contains(generated, "oak_view_index_u8( (oak_view_u8){ (u8[]){ value,") {
					t.Fatalf("the list literal is not a view compound literal:\n%s", generated)
				}
			},
		},
		{
			name: "owned Buffer view in an expression",
			source: "package main\n\n" +
				"malloc: (n: c.Size): c.Ptr = c.extern(\"malloc\")\n" +
				"free: (q: c.Ptr): () = c.extern(\"free\")\n" +
				"run: (): u32 {\n" +
				"  q: c.Ptr = malloc(c.Size(u32(64)))\n" +
				"  result: u32 = 0\n" +
				"  unsafe {\n" +
				"    b: Buffer[i64] = c.own[i64](q, u32(4))\n" +
				"    result = len(view(&b)) + 38\n" +
				"    free(c.disown(b))\n" +
				"  }\n" +
				"  result\n" +
				"}\n" +
				"main: (): i32 = i32_bits_u32(run())\n",
			check: func(t *testing.T, generated string) {
				t.Helper()
				view := strings.Index(generated, "typedef struct oak_view_i64 {")
				run := strings.Index(generated, "OAK_PRIVATE u32 oak_run(")
				if view < 0 || run < 0 || view > run {
					t.Fatalf("the Buffer's view is emitted inside the function (view %d, run %d):\n%s", view, run, generated)
				}
				if strings.Count(generated, "typedef struct oak_view_i64 {") != 1 {
					t.Fatalf("the Buffer's view is emitted more than once:\n%s", generated)
				}
			},
		},
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := New().WithSource("main.oak", tc.source).WithCodegenChecks().SemanticModel().Get(); err != nil {
				t.Fatalf("a check for vet refused the program: %v", err)
			}
			generated, err := New().WithSource("main.oak", tc.source).EmitC().Get()
			if err != nil {
				t.Fatalf("EmitC: %v", err)
			}
			tc.check(t, generated)
			path := filepath.Join(t.TempDir(), "program.c")
			if err := os.WriteFile(path, []byte(generated), 0o644); err != nil {
				t.Fatal(err)
			}
			args := append(append([]string{}, testCFlags...), "-fsyntax-only", path)
			if output, err := exec.Command(cc, args...).CombinedOutput(); err != nil {
				t.Fatalf("the C compiler rejected the emitted C: %v\n%s", err, output)
			}
		})
	}
}
