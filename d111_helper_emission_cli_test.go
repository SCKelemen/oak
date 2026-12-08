package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

// TestD111VetBuildAgreement runs the three D111 shapes through vet, the C
// lane and the native lane. It also compiles the C written by --emit-c:
// a successful emitter is not enough if its output is not C.
func TestD111VetBuildAgreement(t *testing.T) {
	cases := []struct {
		name     string
		files    map[string]string
		target   string
		wantExit int
	}{
		{
			name: "refinement names a record",
			files: map[string]string{
				"main.oak": "Slot: type = struct { x: u8, y: u8 }\n" +
					"Small: type = u8 where Slot{ x: value, y: 0 }.x < 4\n" +
					"main: (): i32 = 0\n",
			},
			target:   "main.oak",
			wantExit: 0,
		},
		{
			name: "refinement predicate holds a list literal",
			files: map[string]string{
				"main.oak": "Small: type = u8 where [value, u8(2), u8(3)][0] < u8(4)\n" +
					"main: (): i32 = 0\n",
			},
			target:   "main.oak",
			wantExit: 0,
		},
		{
			name: "owned Buffer view in an expression",
			files: map[string]string{
				"oak.mod": "module example.com/d111\noak 0.1.0\n",
				"main.oak": "package main\n\n" +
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
			},
			target:   ".",
			wantExit: 42,
		},
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTree(t, tc.files)
			target := tc.target
			if target != "." {
				target = filepath.Join(dir, target)
			} else {
				target = dir
			}
			if code, log := oak(t, "vet", target); code != 0 {
				t.Fatalf("oak vet: exit %d\n%s", code, log)
			}

			emitted := filepath.Join(t.TempDir(), "program.c")
			if code, log := oak(t, "build", "--emit-c", "-o", emitted, target); code != 0 {
				t.Fatalf("oak build --emit-c: exit %d\n%s", code, log)
			}
			if _, err := os.Stat(emitted); err != nil {
				t.Fatalf("--emit-c wrote no C: %v", err)
			}
			if output, err := exec.Command(cc, "-std=c11", "-fsyntax-only", emitted).CombinedOutput(); err != nil {
				t.Fatalf("the C compiler rejected --emit-c output: %v\n%s", err, output)
			}

			for _, lane := range [][]string{{"build"}, {"build", "--native"}} {
				binary := filepath.Join(t.TempDir(), "program")
				args := append(append([]string{}, lane...), "-o", binary, target)
				if code, log := oak(t, args...); code != 0 {
					t.Fatalf("oak %v: exit %d\n%s", lane, code, log)
				}
				if got := exitCode(t, exec.Command(binary).Run()); got != tc.wantExit {
					t.Fatalf("oak %v program exits %d, want %d", lane, got, tc.wantExit)
				}
			}
		})
	}
}
