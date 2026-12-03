package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// Nothing a valid program does reaches the user as C compiler output (road
// map gate G12): the user wrote Oak, and a line about `program.c` is a
// message about a file they never saw. The review found three ways it
// happened (compiler-pipeline F5, diagnostics finding 4): a record the C
// lane cannot lay out stopped the C compiler on a marker, and a statement
// with an unused value and a comparison of a name with itself built with a
// C compiler warning. The tests here run the commands as a user does and
// read what they print.

// cCompilerLine is a line a C compiler or a linker prints about what it
// was given: "program.c:486:1: warning: expression result unused", "1
// warning generated.", "ld: warning: ...". Oak's own diagnostics carry
// their code in brackets ("warning[OAK-T0501]: ...") and do not match.
var cCompilerLine = regexp.MustCompile(`(?m)^.*(?:: (?:warning|error|fatal error|note): |\bwarnings? generated\b|\berrors? generated\b|program\.c).*$`)

// buildsQuietly are valid programs whose emitted C made the C compiler
// speak, by the shape of statement or expression that did it, with the
// exit status of each.
var buildsQuietly = []struct {
	name, src string
	exit      int
}{
	{
		// probes/sf/h18_eq_as_statement.oak: "expression result unused".
		name: "a comparison as a statement",
		src: `main: (): i32 = {
  n: i32 = 3
  n == 4
  n - 3
}
`,
		exit: 0,
	},
	{
		// probes/sf/j06.oak: `c: i32 = a b` is a declaration and then the
		// statement `b`.
		name: "a name as a statement",
		src: `main: (): i32 {
  a: i32 = 1
  b: i32 = 2
  c: i32 = a b
  c
}
`,
		exit: 1,
	},
	{
		name: "values as statements",
		src: `P: type = struct { a: u8, b: u32 }
Opt: type =
  | Some: u8
  | None
inc: (n: u32): u32 = n + u32(1)
main: (): i32 {
  n: i32 = 3
  u: u32 = 5
  b: Bool = true
  p: P = P { a: 1, b: 2 }
  xs: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]
  v: []u8 = view(&xs)
  x: f64 = 1.5
  n
  7
  n == 4
  n + 1
  u * u32(2)
  p.a
  p
  xs[1]
  v[2]
  u8(1)
  u64(u)
  len(v)
  -n
  !b
  b && b
  x * 2.0
  x < 3.0
  true
  inc(u)
  _ = n
  _ = inc(u)
  _ = p.b
  Opt.Some(u8(1))
  P { a: 3, b: 4 }
  b ? 1 | 2
  n - 3
}
`,
		exit: 0,
	},
	{
		name: "value arms of a match that is a statement",
		src: `Opt: type =
  | Some: u8
  | None
main: (): i32 {
  n: u32 = 3
  o: Opt = .Some(u8(4))
  b: Bool = true
  r: i32 = 42
  n ?
    | 0 => 1
    | 1 => 2
    | _ => 3
  o ?
    | .Some(v) => v
    | .None => u8(0)
  b ? 5 | 6
  b ? n | n + u32(1)
  o ?
    | .Some(v) => { r = r + 0 }
    | .None => { r = 7 }
  r
}
`,
		exit: 42,
	},
	{
		// mine/sa_true.oak: "self-comparison always evaluates to true".
		// A float is still compared: 1.5 equals itself, and NaN does not.
		name: "a read compared with itself",
		src: `P: type = struct { a: u8, b: u32 }
Q: type = struct { p: P, n: u8 }
total: u32 = 9
inc: (n: u32): u32 = n + u32(1)
refl: theorem (x: u8) { x == x }
at: (v: []u8, i: u32): Bool {
  i < len(v) ? v[i] == v[i] | false
}
main: (): i32 {
  n: i32 = 3
  b: Bool = true
  p: P = P { a: 1, b: 2 }
  q: Q = Q { p: p, n: 4 }
  x: f64 = 1.5
  zero: f64 = 0.0
  nan: f64 = zero / zero
  f: (u32) -> u32 = inc
  ptr: c.Ptr = c.null()
  xs: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]
  r: i32 = 0
  n == n ? { r = r + 1 }
  n != n ? { r = r + 1000 }
  n <= n ? { r = r + 2 }
  n < n ? { r = r + 1000 }
  n >= n ? { r = r + 4 }
  n > n ? { r = r + 1000 }
  b == b ? { r = r + 8 }
  p.a == p.a ? { r = r + 16 }
  x == x ? { r = r + 32 }
  x != x ? { r = r + 1000 }
  total == total ? { r = r + 64 }
  f == f ? { r = r + 128 }
  ptr == ptr ? { r = r + 256 }
  xs[1] == xs[1] ? { r = r + 512 }
  q.p.b == q.p.b ? { r = r + 1024 }
  at(view(&xs), 2) ? { r = r + 2048 }
  true == true ? { r = r + 4096 }
  true != true ? { r = r + 1000 }
  nan == nan ? { r = r + 1000 }
  nan != nan ? { r = r + 8192 }
  r == 16383 ? 42 | 7
}
`,
		exit: 42,
	},
	{
		// "result of comparison of constant 300 with expression of type
		// 'u8' is always true".
		name: "a constant the narrower operand cannot hold",
		src: `main: (): i32 {
  x: u8 = 200
  y: i8 = -3
  wide: u16 = 300
  r: i32 = 0
  x < u16(300) ? { r = r + 1 }
  x == u16(300) ? { r = r + 100 }
  u16(300) > x ? { r = r + 2 }
  x != wide ? { r = r + 4 }
  y > i16(-200) ? { r = r + 8 }
  y < i32(70000) ? { r = r + 16 }
  u32(x) < u32(256) ? { r = r + 32 }
  r == 63 ? 42 | r
}
`,
		exit: 42,
	},
	{
		// "logical not is only applied to the left hand side of this
		// comparison".
		name: "a logical not on the left of a comparison",
		src: `P: type = struct { a: u8, b: u32 }
main: (): i32 {
  a: Bool = true
  b: Bool = false
  n: i32 = 3
  p: P = P { a: 1, b: 2 }
  q: P = P { a: 1, b: 3 }
  r: i32 = 0
  !a == b ? { r = r + 1 }
  !(a == b) ? { r = r + 2 }
  !(n == 4) == a ? { r = r + 4 }
  !a != !b ? { r = r + 8 }
  p != q == a ? { r = r + 16 }
  !(p == q) == a ? { r = r + 32 }
  r == 63 ? 42 | r
}
`,
		exit: 42,
	},
}

func TestBuildOfAValidProgramPrintsNoCCompilerOutput(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	// Every build compiles: a cached executable would hide what the C
	// compiler said when it was made.
	t.Setenv("OAKCACHE", "off")
	t.Setenv("OAK_CFLAGS", "")
	lanes := [][]string{nil, {"--opt", "3"}}
	if runtime.GOARCH == "arm64" {
		lanes = append(lanes, []string{"--native"})
	}
	for _, tt := range buildsQuietly {
		for _, lane := range lanes {
			t.Run(tt.name+strings.Join(append([]string{""}, lane...), " "), func(t *testing.T) {
				dir := t.TempDir()
				path := filepath.Join(dir, "main.oak")
				if err := os.WriteFile(path, []byte(tt.src), 0o600); err != nil {
					t.Fatal(err)
				}
				binary := filepath.Join(dir, "program")
				args := append(append([]string{"build"}, lane...), "-o", binary, path)
				code, out := oak(t, args...)
				if code != 0 {
					t.Fatalf("oak %s: exit %d\n%s", strings.Join(args, " "), code, out)
				}
				if said := cCompilerLine.FindAllString(out, -1); len(said) != 0 {
					t.Errorf("oak %s passed C compiler output through:\n%s", strings.Join(args, " "), strings.Join(said, "\n"))
				}
				if got := exitCode(t, exec.CommandContext(t.Context(), binary).Run()); got != tt.exit {
					t.Errorf("oak %s: the program exits %d, want %d", strings.Join(args, " "), got, tt.exit)
				}
			})
		}
	}
}

// A record with a field that has no placement (docs/spec/40-records.md
// section 6) is refused by `oak vet` and by `oak build` alike, with one
// Oak diagnostic that names the record, the field and the reason, where
// vet accepted it and the build stopped in the C compiler on
// `oak_record_oak_R_has_no_supported_C_layout`. `oak prove` evaluates the
// record as its fields and still decides a theorem that builds one.
func TestRecordWithoutALayoutIsOneOakDiagnostic(t *testing.T) {
	for _, tt := range []struct {
		name, src, want, theorem string
	}{
		{
			// Library request D11.
			name: "an array of no elements",
			src: `R: type = struct { a: u8, z: [0]u32 }

mk: (a: u8): R {
  r: R
  r.a = a
  r
}

keeps: theorem (x: u8) { mk(x).a == x }

main: (): i32 = 0
`,
			want:    "error[OAK-R0305]: 1:27: record R has no layout: field z: the array [0]u32 has no elements, and so no placement",
			theorem: "decided   keeps:",
		},
		{
			// compiler-pipeline F5: the record is never used. 2^32 bytes
			// is under the limit of the host's lanes (OAK-R0306, below) and
			// over what the layout model counts for a field.
			name: "more bytes than a u32 counts",
			src: `Big: type = struct { cells: [65536][65536]u8 }

same: theorem (x: u8) { x + u8(0) == x }

main: (): i32 = 7
`,
			want:    "error[OAK-R0305]: 1:22: record Big has no layout: field cells: the array [65536][65536]u8 is larger than a u32 can count",
			theorem: "decided   same:",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, "main.oak")
			if err := os.WriteFile(path, []byte(tt.src), 0o600); err != nil {
				t.Fatal(err)
			}
			binary := filepath.Join(dir, "program")
			commands := [][]string{{"vet", path}, {"build", "-o", binary, path}}
			if runtime.GOARCH == "arm64" {
				commands = append(commands, []string{"build", "--native", "-o", binary, path})
			}
			for _, args := range commands {
				code, out := oak(t, args...)
				if want := placed(tt.want, path); code != 1 || strings.Count(out, "error[") != 1 || !strings.Contains(out, want) {
					t.Errorf("oak %s: exit %d, want 1 with the one diagnostic %q\n%s", strings.Join(args, " "), code, want, out)
				}
				if said := cCompilerLine.FindAllString(out, -1); len(said) != 0 || strings.Contains(out, "has_no_supported_C_layout") {
					t.Errorf("oak %s passed C compiler output through:\n%s", strings.Join(args, " "), out)
				}
				if _, err := os.Stat(binary); err == nil {
					t.Errorf("oak %s left an executable", strings.Join(args, " "))
				}
			}
			code, out := oak(t, "prove", path)
			if code != 0 || !strings.Contains(out, tt.theorem) {
				t.Errorf("oak prove: exit %d, want 0 with %q\n%s", code, tt.theorem, out)
			}
		})
	}
}

// A type larger than the C compiler lays out (docs/spec/90-backend.md
// section 6b) is refused by `oak vet` and by `oak build` alike, with one
// Oak diagnostic that gives the type, its size, the target and the limit,
// where vet accepted it and the build stopped in the C compiler on `array
// is too large (65536 elements)` (compiler-pipeline F5, the part that was
// left: a local, the payload of a sum, a global). `oak prove` lays nothing
// out and still decides a theorem of the program.
func TestTypeOverTheSizeLimitIsOneOakDiagnostic(t *testing.T) {
	if _, pointerBits := target.Host().DataModel(); pointerBits != 64 {
		t.Skip("the sizes are those of a host with 64-bit pointers")
	}
	const huge = "[65536][65536][65536][65536]u8"
	const theorem = "same: theorem (x: u8) { x + u8(0) == x }\n\n"
	tooLarge := ": the type " + huge + " is 18446744073709551616 bytes, and a type built for " + target.Host().String() + " is at most 1152921504606846975 bytes"
	for _, tt := range []struct {
		name, src, at string
		// proves is false for the global: the interpreter makes the value
		// of a global when it loads the program, and this one has 2^64
		// elements.
		proves bool
	}{
		{name: "a local", src: theorem + "main: (): i32 {\n  a: " + huge + "\n  7\n}\n", at: "4:3", proves: true},
		{name: "the payload of a sum", src: "Big: type =\n  | Has: " + huge + "\n  | Not\n\n" + theorem + "main: (): i32 = 7\n", at: "2:5", proves: true},
		{name: "a parameter", src: "first: (a: " + huge + "): u8 = 3\n\n" + theorem + "main: (): i32 = 7\n", at: "1:9", proves: true},
		{name: "a field of a record", src: "Big: type = struct { cells: " + huge + " }\n\n" + theorem + "main: (): i32 = 7\n", at: "1:22", proves: true},
		{name: "a global", src: "big: " + huge + "\n\nmain: (): i32 = 7\n", at: "1:1"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, "main.oak")
			if err := os.WriteFile(path, []byte(tt.src), 0o600); err != nil {
				t.Fatal(err)
			}
			binary := filepath.Join(dir, "program")
			want := "error[OAK-R0306]: " + path + ":" + tt.at + tooLarge
			commands := [][]string{{"vet", path}, {"build", "-o", binary, path}}
			if runtime.GOARCH == "arm64" {
				commands = append(commands, []string{"build", "--native", "-o", binary, path})
			}
			for _, args := range commands {
				code, out := oak(t, args...)
				if code != 1 || strings.Count(out, "error[") != 1 || !strings.Contains(out, want) {
					t.Errorf("oak %s: exit %d, want 1 with the one diagnostic %q\n%s", strings.Join(args, " "), code, want, out)
				}
				if said := cCompilerLine.FindAllString(out, -1); len(said) != 0 || strings.Contains(out, "too large") {
					t.Errorf("oak %s passed C compiler output through:\n%s", strings.Join(args, " "), out)
				}
				if _, err := os.Stat(binary); err == nil {
					t.Errorf("oak %s left an executable", strings.Join(args, " "))
				}
			}
			if !tt.proves {
				return
			}
			code, out := oak(t, "prove", path)
			if code != 0 || !strings.Contains(out, "decided   same:") {
				t.Errorf("oak prove: exit %d, want 0 with the theorem decided\n%s", code, out)
			}
		})
	}
}

// An owned array of 2^32 or more elements (docs/spec/90-backend.md section
// 6d) has a zero value in a built program, and its length is one Oak
// diagnostic where a compiled lane would have to hold it in a u32. Found
// after #1104: `big: [4294967296]u8` as a global or a local stopped the
// build in the C compiler on `initializer for aggregate with no elements
// requires explicit braces`, and `len`, a view and the whole slice of a
// 4294967297-element array built and were 1, the first two with a C
// compiler warning and the third with none.
func TestArrayOfMoreElementsThanAU32Counts(t *testing.T) {
	if _, pointerBits := target.Host().DataModel(); pointerBits != 64 {
		t.Skip("an array of 2^32 elements is over the size limit of a 32-bit host")
	}
	write := func(t *testing.T, src string) (path, binary string) {
		t.Helper()
		dir := t.TempDir()
		path = filepath.Join(dir, "main.oak")
		if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
		return path, filepath.Join(dir, "program")
	}
	// The probe, with a nested array beside its global, at every level; and
	// with a local, in a function nothing calls (no stack holds 4 GiB), at
	// the levels where the C compiler removes it: without optimization a
	// frame of 4 GiB is clang's -Wframe-larger-than, whatever the local's
	// element count.
	globals := "big: [4294967296]u8\n\nrows: [2][4294967296]u8\n\n"
	local := "unused: (): u8 {\n  a: [4294967296]u8\n  a[0]\n}\n\n"
	for name, tt := range map[string]struct {
		src    string
		levels []string
	}{
		"the zero value of a global builds": {globals + "main: (): i32 = 42\n", []string{"0", "1", "3"}},
		"the zero value of a local builds":  {globals + local + "main: (): i32 = 42\n", []string{"1", "3"}},
	} {
		t.Run(name, func(t *testing.T) {
			path, binary := write(t, tt.src)
			if code, out := oak(t, "vet", path); code != 0 {
				t.Fatalf("oak vet: exit %d, want 0\n%s", code, out)
			}
			for _, level := range tt.levels {
				args := []string{"build", "--opt", level, "-o", binary, path}
				code, out := oak(t, args...)
				if said := cCompilerLine.FindAllString(out, -1); code != 0 || len(said) != 0 {
					t.Fatalf("oak %s: exit %d, want 0 and no C compiler output\n%s", strings.Join(args, " "), code, out)
				}
				if got := exitCode(t, exec.CommandContext(t.Context(), binary).Run()); got != 42 {
					t.Errorf("oak %s: the program exits %d, want 42", strings.Join(args, " "), got)
				}
			}
		})
	}
	const inAU32 = ", which holds at most 4294967295"
	for _, tt := range []struct{ name, src, want string }{
		{
			name: "len",
			src:  "main: (): i32 {\n  a: [4294967297]u8\n  i32_bits_u32(len(a))\n}\n",
			want: "error[OAK-R0307]: 3:19: len of [4294967297]u8 is 4294967297, and a compiled lane returns it as a u32" + inAU32,
		},
		{
			name: "a view",
			src:  "main: (): i32 {\n  a: [4294967297]u8\n  i32_bits_u32(len(view(&a)))\n}\n",
			want: "error[OAK-R0307]: 3:24: a view of [4294967297]u8 has 4294967297 elements, and a compiled lane holds its length in a u32" + inAU32,
		},
		{
			name: "the whole slice",
			src:  "main: (): i32 {\n  a: [4294967297]u8\n  i32_bits_u32(len(a[:]))\n}\n",
			want: "error[OAK-R0307]: 3:21: this slice of [4294967297]u8 has 4294967297 elements, and a compiled lane holds a view's length in a u32" + inAU32,
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			path, binary := write(t, tt.src)
			commands := [][]string{{"vet", path}, {"build", "-o", binary, path}}
			if runtime.GOARCH == "arm64" {
				commands = append(commands, []string{"build", "--native", "-o", binary, path})
			}
			for _, args := range commands {
				code, out := oak(t, args...)
				if want := placed(tt.want, path); code != 1 || strings.Count(out, "error[") != 1 || !strings.Contains(out, want) {
					t.Errorf("oak %s: exit %d, want 1 with the one diagnostic %q\n%s", strings.Join(args, " "), code, want, out)
				}
				if said := cCompilerLine.FindAllString(out, -1); len(said) != 0 {
					t.Errorf("oak %s passed C compiler output through:\n%s", strings.Join(args, " "), out)
				}
				if _, err := os.Stat(binary); err == nil {
					t.Errorf("oak %s left an executable", strings.Join(args, " "))
				}
			}
		})
	}
}
