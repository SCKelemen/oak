package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestScalarCastLayoutEligibility(t *testing.T) {
	cases := []struct {
		name, record, target, diagnostic string
	}{
		{"natural", "struct { a: u32, b: u32 }", "u32", ""},
		{"dense raised record", "struct(align: 8) { a: u32, b: u32 }", "u32", ""},
		{"dense raised field", "struct { a(align: 8): u32, b: u32 }", "u32", ""},
		{"packed byte", "struct(packed) { a: u8, b: u8 }", "u8", ""},
		{"packed aligned", "struct(packed, align: 4) { a: u32, b: u32 }", "u32", ""},
		{"tail gap", "struct(align: 16) { a: u32, b: u32 }", "u32", "tail padding"},
		{"field gap", "struct { a: u32, b(align: 8): u32 }", "u32", "padding before field"},
		{"packed tail", "struct(packed, align: 16) { a: u32, b: u32 }", "u32", "tail padding"},
		{"packed underaligned", "struct(packed) { a: u32, b: u32 }", "u32", "alignment"},
		{"oversized field", "struct { a: [4611686018427387904]u32 }", "u32", "exceeds"},
	}
	for _, c := range cases {
		for _, kind := range []string{"view", "span"} {
			t.Run(c.name+"/"+kind, func(t *testing.T) {
				slice := "[]"
				if kind == "span" {
					slice = "[*]"
				}
				src := fmt.Sprintf("Row: type = %s\ncast: (rows: %sRow): u32 { flat: %s%s = %s_as[%s](rows); len(flat) }", c.record, slice, slice, c.target, kind, c.target)
				_, err := New().WithSource("layout.oak", src).EmitC().Get()
				if c.diagnostic == "" && err != nil {
					t.Fatal(err)
				}
				if c.diagnostic != "" && (err == nil || !strings.Contains(err.Error(), c.diagnostic)) {
					t.Fatalf("compiled with %v, want diagnostic containing %q", err, c.diagnostic)
				}
			})
		}
	}
}

func TestScalarCastEvaluatesDescriptorOnce(t *testing.T) {
	const src = `
Row: type = struct(align: 8) { a: u32, b: u32 }
Bank: type = struct { rows: [1]Row }
calls: u32 = 0
start: (): u32 { calls = calls + 1; 1 }
write: (rows: [*]Row): () {
  flat: [*]u32 = span_as[u32](rows)
  flat[1] = 17
}
main: (): i32 {
  banks: [2]Bank = [Bank { rows: [Row { a: 1, b: 2 }] }, Bank { rows: [Row { a: 11, b: 13 }] }]
  rows: [1]Row = [Row { a: 7, b: 9 }]
  flat: []u32 = view_as[u32](view(&banks[start()].rows))
  write(span(&rows))
  (flat[0] == 11 && flat[1] == 13 && calls == 1 && rows[0].b == 17) ? 42 | i32_bits_u32(calls)
}`
	if code, abnormal := buildAndRun(t, "cast_once", src); abnormal || code != 42 {
		t.Fatalf("cast execution exit = %d, abnormal = %v, want 42", code, abnormal)
	}
}

func TestScalarCastLengthBoundary(t *testing.T) {
	if runtime.GOOS != "darwin" && runtime.GOOS != "linux" || ^uint(0) <= 0xffffffff {
		t.Skip("requires a 64-bit POSIX host with anonymous mappings")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	const src = `
Row: type = struct { a: [3]u8 }
pub read_count: (rows: []Row): u32 { flat: []u8 = view_as[u8](rows); len(flat) }
pub write_count: (rows: [*]Row): u32 { flat: [*]u8 = span_as[u8](rows); len(flat) }
pub chosen: (rows: []Row, use: Bool): u32 = use ? len(view_as[u8](rows)) | u32(42)
pub both: (rows: []Row, use: Bool): Bool = use && len(view_as[u8](rows)) != 0
`
	program, err := New().WithSource("large_cast.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	const harness = `
#include <sys/mman.h>
#include <signal.h>
#include <unistd.h>
static void trapped(int signum) { (void)signum; _exit(47); }
int main(int argc, char **argv) {
  u32 limit = UINT32_MAX / 3u;
  size_t size = 3ull * (limit + 1ull);
  int flags = MAP_PRIVATE | MAP_ANON;
#ifdef MAP_NORESERVE
  flags |= MAP_NORESERVE;
#endif
  oak_Row *rows = mmap(NULL, size, PROT_READ | PROT_WRITE, flags, -1, 0);
  if (rows == MAP_FAILED) return 2;
  u32 n = argc > 1 ? limit + 1 : limit;
  if (argc > 1) { signal(SIGILL, trapped); signal(SIGTRAP, trapped); }
  oak_view_oak_Row full = { rows, limit + 1 };
  if (oak_chosen(full, 0) != 42 || oak_both(full, 0)) return 7;
  if (argc > 1 && argv[1][0] == 'c') return oak_chosen(full, 1) == 2u ? 8 : 9;
  if (argc > 1 && argv[1][0] == 'b') return oak_both(full, 1) ? 10 : 11;
  if (argc > 1 && argv[1][0] == 'w') return oak_write_count((oak_span_oak_Row){ rows, n }) == 2u ? 3 : 4;
  if (argc > 1) return oak_read_count((oak_view_oak_Row){ rows, n }) == 2u ? 3 : 4;
  if (oak_read_count((oak_view_oak_Row){ NULL, 0 }) != 0) return 5;
  return oak_read_count((oak_view_oak_Row){ rows, n }) == UINT32_MAX &&
         oak_write_count((oak_span_oak_Row){ rows, n }) == UINT32_MAX ? 0 : 6;
}
`
	dir := t.TempDir()
	path := filepath.Join(dir, "bound.c")
	if err := os.WriteFile(path, []byte(program+harness), 0600); err != nil {
		t.Fatal(err)
	}
	binary := filepath.Join(dir, "bound")
	if out, err := exec.Command(cc, "-std=gnu99", "-O2", path, "-o", binary).CombinedOutput(); err != nil {
		t.Fatalf("compiling: %v\n%s", err, out)
	}
	if err := exec.Command(binary).Run(); err != nil {
		t.Fatalf("valid boundary: %v", err)
	}
	for _, kind := range []string{"read", "write", "chosen", "both"} {
		err := exec.Command(binary, kind).Run()
		exit, ok := err.(*exec.ExitError)
		if !ok || exit.ExitCode() != 47 {
			t.Errorf("one record beyond the %s limit: got %v, want a trap", kind, err)
		}
	}
}

func TestScalarCastBaseAlignment(t *testing.T) {
	// The enclosing record begins on an eight-byte boundary. Its second
	// field begins at offset one, even though Row itself is naturally
	// aligned, so the field is not borrowed (docs/spec/50-borrowing.md
	// section 2a): no view the checker admits has a base the cast refuses.
	const src = `
Row: type = struct { a: u32, b: u32 }
Box: type = struct(packed, align: 8) { tag: u8, rows: [1]Row }
count: (rows: []Row): u32 { flat: []u32 = view_as[u32](rows); len(flat) }
main: (): i32 {
  box: Box = Box { tag: 0, rows: [Row { a: 11, b: 13 }] }
  i32_bits_u32(count(view(&box.rows)))
}`
	if _, err := New().WithSource("cast_alignment.oak", src).EmitC().Get(); err == nil || !strings.Contains(err.Error(), CodePackedBorrow) {
		t.Fatalf("unaligned packed field: got %v, want %s at the borrow", err, CodePackedBorrow)
	}
	// The cast still checks its base (docs/spec/50-borrowing.md section
	// 8d), for a descriptor built outside the checker's reach, as foreign
	// code can build one: nonempty it traps, and empty it stays empty.
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	const casts = `
Row: type = struct { a: u32, b: u32 }
pub read_count: (rows: []Row): u32 { flat: []u32 = view_as[u32](rows); len(flat) }
pub write_count: (rows: [*]Row): u32 { flat: [*]u32 = span_as[u32](rows); len(flat) }
`
	program, err := New().WithSource("foreign_cast.oak", casts).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	const harness = `
#include <signal.h>
#include <unistd.h>
static void trapped(int signum) { (void)signum; _exit(47); }
int main(int argc, char **argv) {
  static u64 storage[4];
  oak_Row *aligned = (oak_Row *)storage;
  oak_Row *odd = (oak_Row *)((unsigned char *)storage + 1);
  if (argc > 1) {
    signal(SIGILL, trapped); signal(SIGTRAP, trapped);
    if (argv[1][0] == 'w') return (int)oak_write_count((oak_span_oak_Row){ odd, 1 });
    return (int)oak_read_count((oak_view_oak_Row){ odd, 1 });
  }
  if (oak_read_count((oak_view_oak_Row){ aligned, 2 }) != 4) return 3;
  if (oak_write_count((oak_span_oak_Row){ aligned, 2 }) != 4) return 4;
  if (oak_read_count((oak_view_oak_Row){ odd, 0 }) != 0) return 5;
  if (oak_write_count((oak_span_oak_Row){ odd, 0 }) != 0) return 6;
  return 0;
}
`
	dir := t.TempDir()
	path := filepath.Join(dir, "foreign_cast.c")
	if err := os.WriteFile(path, []byte(program+harness), 0600); err != nil {
		t.Fatal(err)
	}
	binary := filepath.Join(dir, "foreign_cast")
	if out, err := exec.Command(cc, "-std=gnu99", "-O1", path, "-o", binary).CombinedOutput(); err != nil {
		t.Fatalf("compiling: %v\n%s", err, out)
	}
	if err := exec.Command(binary).Run(); err != nil {
		t.Fatalf("aligned descriptors and unaligned empty ones: %v", err)
	}
	for _, kind := range []string{"read", "write"} {
		err := exec.Command(binary, kind).Run()
		exit, ok := err.(*exec.ExitError)
		if !ok || exit.ExitCode() != 47 {
			t.Errorf("unaligned nonempty %s descriptor: got %v, want a cast trap", kind, err)
		}
	}
	const aligned = `
Row: type = struct(packed) { a: u32, b: u32 }
Box: type = struct(align: 8) { rows: [1]Row }
count: (rows: [align 8]Row): u32 { flat: []u32 = view_as[u32](rows); flat[0] + flat[1] }
main: (): i32 {
  box: Box = Box { rows: [Row { a: 17, b: 25 }] }
  i32_bits_u32(count(view(&box.rows)))
}`
	if code, abnormal := buildAndRun(t, "aligned_packed_cast", aligned); abnormal || code != 42 {
		t.Fatalf("explicit aligned source exit = %d, abnormal = %v, want 42", code, abnormal)
	}
}

// The guard must run only on the selected arm. Its mathematical boundary is
// checked over an arbitrary Lean array without allocating 2^32 scalar cells.
func TestScalarCastLengthInConditionalAndOperand(t *testing.T) {
	const source = `
Row: type = struct { a: u16, b: u16, c: u16 }
pub pick: (rows: []Row, enabled: Bool): u32 =
  enabled ? len(view_as[u16](rows)) + u32(7) | u32(42)
pub short: (rows: []Row, enabled: Bool): Bool =
  enabled && len(view_as[u16](rows)) != u32(0)
main: (): i32 {
  rows: [1]Row = [Row { a: 2, b: 3, c: 4 }]
  (pick(view(&rows), false) == 42 && pick(view(&rows), true) == 10 &&
   short(view(&rows), true) && !short(view(&rows), false)) ? 42 | 1
}`
	if code, abnormal := buildAndRun(t, "conditional_cast", source); abnormal || code != 42 {
		t.Fatalf("conditional cast exit = %d, abnormal = %v", code, abnormal)
	}
	comp := New().WithSource("conditional_cast.oak", source)
	extracted, err := comp.EmitLeanRoots("Oak.TestCast", []string{"pick", "short"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	checkFunctionArgumentLean(t, extracted+`
open Oak.TestCast
example (xs : Array Row) (fuel : Nat) : pick xs false fuel = some 42 := by
  simp [pick]
example (xs : Array Row) (fuel : Nat) (h : 1431655765 < xs.size) :
    pick xs true fuel = none := by
  simp [pick, Nat.not_le.mpr h]
example (xs : Array Row) (fuel : Nat) : short xs false fuel = some false := by
  simp [short]
example (xs : Array Row) (fuel : Nat) (h : 1431655765 < xs.size) :
    short xs true fuel = none := by
  simp [short, Nat.not_le.mpr h]
`, false)
}
