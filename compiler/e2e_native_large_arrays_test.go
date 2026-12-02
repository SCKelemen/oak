package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/nativegen"
)

// The native lane's work on a large array is bounded
// (docs/spec/94-assembler.md section 9, "Bounds on what is laid out").
// Three costs had no bound. A local was zeroed with one instruction for
// every sixteen bytes before its frame was measured: `a: [4294967297]u8`
// asked for 268 million instructions and `oak build --native` did not
// return. Every top-level array that nothing writes was built as a table,
// byte for byte, before any body was lowered: `big: [4294967296]u8` cost
// four gigabytes for a program whose `main` is `42`. And a result, or a
// copy between two places outside the frame, was emitted whatever its
// size: a function that returns 65,536 bytes held seven gigabytes when its
// build was stopped after thirty seconds. The first two programs are in
// the corpus, which built them on the C lane only. A table whose elements
// are written out is as large as its literal and has no bound; the zero
// tables of a program, each of them one number of the source, have one
// together.
//
// The lane now declines first: the function, or the table, is the C
// backend's, with a reason, and the program builds under `--native` and
// gives the C lane's value. These tests hold the bounds from both sides:
// past each the cost is small and the reason is stated, and just under
// each the body is still lowered, and proven where it was.
//
// One more bound is on the count and not on the cost: the lanes count an
// array in 32 bits, and an array of more elements is left to the C backend
// where it is resolved (TestNativeArrayPastTheCountIsLeftToTheCBackend).

// The two programs of the corpus.
const (
	corpusLongLocal  = "../regressions/cases/post-review/d25-slice-of-a-long-array-that-fits.oak"
	corpusLongGlobal = "../regressions/cases/post-review/d25-long-array-is-zeroed.oak"
)

// What lowering a program whose arrays are past the bounds may cost. The
// lane declines before it allocates or emits, so the cost is that of a
// small program: twelve mebibytes at the most in these tests, which is the
// verifier's on the bodies that are lowered. Without the bounds the first
// is four gigabytes and the second is never reached. The limit is half
// the bound on zero tables, so a table laid out past that bound does not
// pass for cheap.
const (
	declinedAllocation = 32 << 20
	declinedTime       = 30 * time.Second
)

// inlineReason and tableReason are the reasons the lane declines with.
func inlineReason(what string, bytes int64) string {
	return fmt.Sprintf("%s of %d bytes (the lane fills or copies at most %d bytes in place)", what, bytes, nativegen.MaxInlineBytes)
}

func tableReason(name string, bytes int64) string {
	return fmt.Sprintf("the zero table %s of %d bytes (the lane lays out at most %d bytes of zero tables)", name, bytes, nativegen.MaxTableBytes)
}

// countReason is the reason the lane declines an array of more elements
// than it counts with.
func countReason(name string, elements int64) string {
	return fmt.Sprintf("the array %s of %d elements: the lane counts an array in 32 bits", name, elements)
}

// lowerLargeArrays lowers every function of a program on the native lane,
// with the verifier, and says what the lowering allocated and how long it
// took.
func lowerLargeArrays(t *testing.T, name, source string) (model *SemanticModel, allocated uint64, took time.Duration) {
	t.Helper()
	var msgs []string
	comp := New().WithSource(name+".oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			msgs = append(msgs, d.Message)
		}
	})
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	started := time.Now()
	model, err := comp.SemanticModel().Get()
	took = time.Since(started)
	runtime.ReadMemStats(&after)
	if err != nil {
		t.Fatalf("%s: the native lane must build the program: %v\n%s", name, err, strings.Join(msgs, "\n"))
	}
	return model, after.TotalAlloc - before.TotalAlloc, took
}

// declinedCheaply holds a lowering that declined to the cost of a small
// program.
func declinedCheaply(t *testing.T, name string, allocated uint64, took time.Duration) {
	t.Helper()
	if allocated > declinedAllocation {
		t.Errorf("%s: lowering allocated %d MB, want at most %d MB: an array past a bound is declined before anything is allocated for it", name, allocated>>20, declinedAllocation>>20)
	}
	if took > declinedTime {
		t.Errorf("%s: lowering took %s, want at most %s: an array past a bound is declined before anything is emitted for it", name, took.Round(time.Millisecond), declinedTime)
	}
}

// corpusSource is a program of the corpus.
func corpusSource(t *testing.T, path string) string {
	t.Helper()
	source, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return string(source)
}

// literalOf spells an array literal of n elements.
func literalOf(typ string, n int) string {
	elements := make([]string, n)
	for i := range elements {
		elements[i] = fmt.Sprint(i%250 + 1)
	}
	return fmt.Sprintf("[%d]%s{%s}", n, typ, strings.Join(elements, ", "))
}

// A local past nativegen.MaxInlineBytes leaves its function to the C
// backend before the lane lowers any of it: the zero value of an array, of
// a record with an array in it, and of an array of records, and an array
// literal. The reason names the local and the bound. The longest arrays
// here are the longest the lane counts; one element more and the reason is
// the count's (TestNativeArrayPastTheCountIsLeftToTheCBackend).
func TestNativeLargeLocalIsDeclinedBeforeItIsLowered(t *testing.T) {
	requireArm64Host(t)
	past := nativegen.MaxInlineBytes + 1
	for _, c := range []struct {
		name, source, function, want string
	}{
		{"2^32 - 1 bytes", "main: (): i32 {\n  a: [4294967295]u8\n  a[0] == u8(0) ? 42 | 1\n}\n", "main", inlineReason("the local a", 4294967295)},
		{"2^32 - 1 words", "main: (): i32 {\n  a: [4294967295]u64\n  a[0] == u64(0) ? 42 | 1\n}\n", "main", inlineReason("the local a", 4294967295*8)},
		{"one byte past the bound", fmt.Sprintf("main: (): i32 {\n  a: [%d]u8\n  a[0] == u8(0) ? 42 | 1\n}\n", past), "main", inlineReason("the local a", int64(past))},
		{"a literal one byte past the bound", fmt.Sprintf("main: (): i32 {\n  a: [%d]u8 = %s\n  a[0] == u8(1) ? 42 | 1\n}\n", past, literalOf("u8", past)), "main", inlineReason("the local a", int64(past))},
		{"a record that holds an array", "Buf: type = struct { data: [1048576]u8, n: u32 }\n\nmain: (): i32 {\n  b: Buf\n  b.n == u32(0) ? 42 | 1\n}\n", "main", inlineReason("the local b", 1048580)},
		{"an array of records", "Pair: type = struct { a: u64, b: u64 }\n\nmain: (): i32 {\n  pool: [1048576]Pair\n  pool[0].a == u64(0) ? 42 | 1\n}\n", "main", inlineReason("the local pool", 16777216)},
	} {
		t.Run(c.name, func(t *testing.T) {
			model, allocated, took := lowerLargeArrays(t, "local", c.source)
			declinedCheaply(t, c.name, allocated, took)
			if verdict, lowered := model.NativeVerdicts[c.function]; lowered {
				t.Fatalf("%s was lowered natively (%s): a local past the bound leaves its function to the C backend", c.function, verdict.Kind)
			}
			if got := model.NativeFallbacks[c.function]; got != c.want {
				t.Errorf("%s is left to the C backend with\n  %q, want\n  %q", c.function, got, c.want)
			}
		})
	}
}

// At the bound itself nothing is declined for it: the frame decides, as it
// did. A local of nativegen.MaxInlineBytes bytes is zeroed, and its
// function is then left to the C backend because the frame that would hold
// it and the function's other slots is past the lane's.
func TestNativeLocalAtTheBoundIsTheFramesToDecide(t *testing.T) {
	requireArm64Host(t)
	source := fmt.Sprintf("main: (): i32 {\n  a: [%d]u8\n  a[0] == u8(0) ? 42 | 1\n}\n", nativegen.MaxInlineBytes)
	model, _, _ := lowerLargeArrays(t, "local", source)
	if got := model.NativeFallbacks["main"]; !strings.HasPrefix(got, "a frame of ") {
		t.Errorf("main is left to the C backend with %q, want the frame's reason: a local of exactly %d bytes is within the bound on filling in place", got, nativegen.MaxInlineBytes)
	}
}

// A function of many locals, each under the bound, is declined at the
// first declaration that finds the frame's slots already past the lane's
// frame: the sum is bounded as each local is. Without it every local was
// filled, 250 instructions each, before the frame was measured.
func TestNativeManyLocalsAreDeclinedAtTheFrame(t *testing.T) {
	requireArm64Host(t)
	var source strings.Builder
	source.WriteString("main: (): i32 {\n")
	for i := 0; i < 600; i++ {
		fmt.Fprintf(&source, "  a%d: [%d]u8\n", i, largestProvenLocal)
	}
	source.WriteString("  a0[0] == u8(0) ? 42 | 1\n}\n")
	model, allocated, took := lowerLargeArrays(t, "locals", source.String())
	declinedCheaply(t, "600 locals", allocated, took)
	// Two locals fit the slots' count before the third declaration looks.
	want := fmt.Sprintf("a frame of more than %d bytes before the local a2", nativegen.MaxInlineBytes)
	if got := model.NativeFallbacks["main"]; got != want {
		t.Errorf("main is left to the C backend with\n  %q, want\n  %q", got, want)
	}
}

// Just under the bound a local is still lowered natively and proven: the
// largest array a frame of this function holds, zeroed in place and read.
func TestNativeLocalUnderTheBoundIsLoweredAndProven(t *testing.T) {
	requireArm64Host(t)
	source := fmt.Sprintf("main: (): i32 {\n  a: [%d]u8\n  a[0] == u8(0) ? 42 | 1\n}\n", largestProvenLocal)
	model, _, _ := lowerLargeArrays(t, "local", source)
	verdict, lowered := model.NativeVerdicts["main"]
	if !lowered {
		t.Fatalf("main was not lowered natively: %s", model.NativeFallbacks["main"])
	}
	if verdict.Kind != asm.VerdictProven {
		t.Errorf("main: want proven, got %s: %s", verdict.Kind, verdict.Message)
	}
	if code, abnormal := runNativeLane(t, "local", source); abnormal || code != 42 {
		t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
	}
}

// largestProvenLocal is the largest zeroed byte array that main above can
// hold: the lane's largest frame less the eighty bytes of the frame that
// are not the array.
const largestProvenLocal = 4000

// A top-level array of zeros past nativegen.MaxTableBytes is not laid out
// as a table: nothing is allocated for it, the object carries no bytes for
// it, and a body that names it is left to the C backend with the reason. A
// body that does not name it is lowered as before.
func TestNativeLargeTableIsNotLaidOut(t *testing.T) {
	requireArm64Host(t)
	past := int64(nativegen.MaxTableBytes) + 1
	for _, c := range []struct {
		name, source string
		// declined are the functions left to the C backend, each with its
		// reason; proven are the functions lowered and proven.
		declined map[string]string
		proven   []string
	}{
		{
			// Its other function declares a local of 2^32 elements, which
			// the lane does not count.
			"the corpus's long global", corpusSource(t, corpusLongGlobal),
			map[string]string{"unused": countReason("a", 4294967296)},
			[]string{"main"},
		},
		{
			"one byte past the bound, read",
			fmt.Sprintf("big: [%d]u8\n\nmain: (): i32 = big[%d] == u8(0) ? 42 | 1\n", past, past-1),
			map[string]string{"main": tableReason("big", past)},
			nil,
		},
		{
			"one word past the bound, read",
			fmt.Sprintf("big: [%d]u64\n\nmain: (): i32 = big[0] == u64(0) ? 42 | 1\n", nativegen.MaxTableBytes/8+1),
			map[string]string{"main": tableReason("big", nativegen.MaxTableBytes+8)},
			nil,
		},
		{
			"one byte past the bound, not read",
			fmt.Sprintf("big: [%d]u8\n\nmain: (): i32 = 42\n", past),
			nil,
			[]string{"main"},
		},
	} {
		t.Run(c.name, func(t *testing.T) {
			model, allocated, took := lowerLargeArrays(t, "table", c.source)
			declinedCheaply(t, c.name, allocated, took)
			for _, table := range model.NativeData {
				t.Errorf("the object carries %s, %d bytes: an array of zeros past the bound is not a table of the native lane", table.Name, len(table.Bytes))
			}
			for function, want := range c.declined {
				if verdict, lowered := model.NativeVerdicts[function]; lowered {
					t.Errorf("%s was lowered natively (%s), want it left to the C backend: %s", function, verdict.Kind, want)
					continue
				}
				if got := model.NativeFallbacks[function]; got != want {
					t.Errorf("%s is left to the C backend with\n  %q, want\n  %q", function, got, want)
				}
			}
			for _, function := range c.proven {
				verdict, lowered := model.NativeVerdicts[function]
				if !lowered {
					t.Errorf("%s was not lowered natively: %s", function, model.NativeFallbacks[function])
					continue
				}
				if verdict.Kind != asm.VerdictProven {
					t.Errorf("%s: want proven, got %s: %s", function, verdict.Kind, verdict.Message)
				}
			}
		})
	}
}

// The bound is on the zero tables of a program together, in the order
// they are declared: three of half the bound each, and the first two are
// laid out, which is the whole of the bound. The body that reads the third
// is left to the C backend, and the bodies that read the first two are
// lowered and proven. Each reads its table's first element: the lane
// reaches a constant offset below 2^24 inside a table, which is less than
// these tables are long.
func TestNativeZeroTablesShareTheBound(t *testing.T) {
	requireArm64Host(t)
	half := int64(nativegen.MaxTableBytes / 2)
	source := fmt.Sprintf(`first: [%[1]d]u8
second: [%[1]d]u8
third: [%[1]d]u8

one: (): u8 = first[0]
two: (): u8 = second[0]
three: (): u8 = third[0]

main: (): i32 = (one() == u8(0) && two() == u8(0) && three() == u8(0)) ? 42 | 1
`, half)
	model, _, _ := lowerLargeArrays(t, "tables", source)
	laid := int64(0)
	for _, table := range model.NativeData {
		laid += int64(len(table.Bytes))
	}
	if len(model.NativeData) != 2 || laid != nativegen.MaxTableBytes {
		t.Errorf("the object carries %d tables of %d bytes together, want the first two, %d bytes", len(model.NativeData), laid, nativegen.MaxTableBytes)
	}
	for _, function := range []string{"one", "two"} {
		verdict, lowered := model.NativeVerdicts[function]
		if !lowered {
			t.Errorf("%s was not lowered natively: %s", function, model.NativeFallbacks[function])
			continue
		}
		if verdict.Kind != asm.VerdictProven {
			t.Errorf("%s: want proven, got %s: %s", function, verdict.Kind, verdict.Message)
		}
	}
	if got, want := model.NativeFallbacks["three"], tableReason("third", half); got != want {
		t.Errorf("three is left to the C backend with\n  %q, want\n  %q", got, want)
	}
	if code, abnormal := runNativeLane(t, "tables", source); abnormal || code != 42 {
		t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
	}
}

// At the bound a zero table of words is laid out as one of bytes is
// (TestNativeZeroTableInEveryMode), and a table whose elements are
// written out does not count against the bound: declared before a zero
// table of exactly nativegen.MaxTableBytes bytes, it leaves that table
// laid out, and the body that reads both is lowered and proven. The source
// that spells a written-out table is its bound.
func TestNativeTableAtTheBoundIsLaidOutAndProven(t *testing.T) {
	requireArm64Host(t)
	bound := int64(nativegen.MaxTableBytes)
	for _, c := range []struct {
		name, source string
		tables       int
		bytes        int64
	}{
		{"words", fmt.Sprintf("big: [%d]u64\n\nmain: (): i32 = big[0] == u64(0) ? 42 | 1\n", bound/8), 1, bound},
		{"a written-out table beside it", fmt.Sprintf("lit: [4]u8 = [4]u8{1, 2, 3, 4}\nbig: [%d]u8\n\nmain: (): i32 = (lit[3] == u8(4) && big[0] == u8(0)) ? 42 | 1\n", bound), 2, bound + 4},
	} {
		t.Run(c.name, func(t *testing.T) {
			model, _, _ := lowerLargeArrays(t, "table", c.source)
			carried := int64(0)
			for _, table := range model.NativeData {
				carried += int64(len(table.Bytes))
			}
			if len(model.NativeData) != c.tables || carried != c.bytes {
				t.Fatalf("the object carries %d tables of %d bytes together, want %d of %d bytes", len(model.NativeData), carried, c.tables, c.bytes)
			}
			verdict, lowered := model.NativeVerdicts["main"]
			if !lowered {
				t.Fatalf("main was not lowered natively: %s", model.NativeFallbacks["main"])
			}
			if verdict.Kind != asm.VerdictProven {
				t.Errorf("main: want proven, got %s: %s", verdict.Kind, verdict.Message)
			}
			if code, abnormal := runNativeLane(t, "table", c.source); abnormal || code != 42 {
				t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
			}
		})
	}
}

// zeroTable is a program whose `main` reads one byte of a top-level array
// of n bytes that nothing writes and that has no initializer.
func zeroTable(n, index int64) string {
	return fmt.Sprintf("big: [%d]u8\n\nmain: (): i32 = big[%d] == u8(0) ? 42 | 1\n", n, index)
}

// runLinkedByOak runs an executable the Oak assembler linked for this
// host, a Mach-O on darwin and a static ELF on Linux, and returns its exit
// status.
func runLinkedByOak(t *testing.T, name string, image []byte) (int, bool) {
	t.Helper()
	switch runtime.GOOS {
	case "darwin":
		return runOakMachO(t, name, image)
	case "linux":
		path := filepath.Join(t.TempDir(), name)
		if err := os.WriteFile(path, image, 0o755); err != nil {
			t.Fatal(err)
		}
		_, code, abnormal := runE2EBinary(t, path)
		return code, abnormal
	}
	t.Skipf("the Oak assembler links no executable for %s", runtime.GOOS)
	return 0, false
}

// Up to nativegen.MaxTableBytes a zero table is laid out as it always was,
// in every mode: with a C backend (`--native`), linked by the Oak
// assembler (`--link oak`) and under the verified profile (`--verified`),
// `main` is lowered and proven and the program exits 42. The bound is a
// limit of the layout, which writes a zero table out in bytes, and not of
// the language; it is the largest zero table measured to build. One byte
// past it the table is not laid out and nothing is allocated for it: the
// build with a C backend leaves `main` to it and the program still exits
// 42, and the two builds that have none are refused with the array's size
// and the bound.
//
// The smallest program reads its table's last byte. The two at the bound
// read the first: the lane reaches a constant offset below 2^24 inside a
// table and leaves a farther one to the C backend, whatever the bound.
func TestNativeZeroTableInEveryMode(t *testing.T) {
	requireArm64Host(t)
	for _, c := range []struct {
		name         string
		bytes, index int64
	}{
		{"2 MiB", 2 << 20, 2<<20 - 1},
		{"at the bound", nativegen.MaxTableBytes, 0},
		{"one byte past the bound", nativegen.MaxTableBytes + 1, 0},
	} {
		source := zeroTable(c.bytes, c.index)
		laid := c.bytes <= nativegen.MaxTableBytes
		t.Run(c.name, func(t *testing.T) {
			t.Run("native", func(t *testing.T) {
				model, allocated, took := lowerLargeArrays(t, "table", source)
				verdict, lowered := model.NativeVerdicts["main"]
				if laid {
					if len(model.NativeData) != 1 || int64(len(model.NativeData[0].Bytes)) != c.bytes {
						t.Fatalf("the object carries %d tables, want one of %d bytes", len(model.NativeData), c.bytes)
					}
					if !lowered {
						t.Fatalf("main was not lowered natively: %s", model.NativeFallbacks["main"])
					}
					if verdict.Kind != asm.VerdictProven {
						t.Errorf("main: want proven, got %s: %s", verdict.Kind, verdict.Message)
					}
				} else {
					declinedCheaply(t, c.name, allocated, took)
					for _, table := range model.NativeData {
						t.Errorf("the object carries %s, %d bytes: a zero table past the bound is not laid out", table.Name, len(table.Bytes))
					}
					if lowered {
						t.Errorf("main was lowered natively (%s), want it left to the C backend", verdict.Kind)
					}
					if got, want := model.NativeFallbacks["main"], tableReason("big", c.bytes); got != want {
						t.Errorf("main is left to the C backend with\n  %q, want\n  %q", got, want)
					}
				}
				if code, abnormal := runNativeLane(t, "table", source); abnormal || code != 42 {
					t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
				}
			})
			for _, mode := range []struct {
				name     string
				verified bool
			}{{"link oak", false}, {"verified", true}} {
				t.Run(mode.name, func(t *testing.T) {
					comp := New().WithSource("table.oak", source)
					want := fmt.Sprintf("the global big is %d bytes of zeros that nothing writes, and the native lane lays out at most %d bytes of zero tables", c.bytes, nativegen.MaxTableBytes)
					if mode.verified {
						comp = comp.WithVerifiedProfile()
						want = "left to the C backend: " + tableReason("big", c.bytes) + " (1): main"
					}
					var before, after runtime.MemStats
					runtime.ReadMemStats(&before)
					image, err := comp.EmitExecutable().Get()
					runtime.ReadMemStats(&after)
					if laid {
						if err != nil {
							t.Fatalf("a zero table within the bound must build: %v", err)
						}
						if code, abnormal := runLinkedByOak(t, "table", image); abnormal || code != 42 {
							t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
						}
						return
					}
					declinedCheaply(t, c.name, after.TotalAlloc-before.TotalAlloc, 0)
					if err == nil || !strings.Contains(err.Error(), want) {
						t.Errorf("the build answers\n  %v\nwant a refusal that says\n  %s", err, want)
					}
				})
			}
		})
	}
}

// The two programs of the corpus build under the native lane and give the
// value the C lane gives: the corpus states it as their `build` result.
func TestNativeLargeArraysGiveTheCLanesValue(t *testing.T) {
	requireArm64Host(t)
	for _, c := range []struct {
		name, path string
		want       int
	}{
		{"long-local", corpusLongLocal, 91},
		{"long-global", corpusLongGlobal, 42},
	} {
		t.Run(c.name, func(t *testing.T) {
			if code, abnormal := runNativeLane(t, c.name, corpusSource(t, c.path)); abnormal || code != c.want {
				t.Errorf("the program exits with %d (abnormal exit: %v), want %d", code, abnormal, c.want)
			}
		})
	}
}

// Under the verified profile a function declined for a bound is what any
// function left to the C backend is: not proven, and named with its
// reason in the refusal (docs/spec/94-assembler.md section 9, "The
// verified profile"). `oak build --verified` links with the Oak assembler,
// as here.
func TestNativeLargeArraysUnderTheVerifiedProfile(t *testing.T) {
	requireArm64Host(t)
	for _, c := range []struct {
		name, source, want string
	}{
		{"a local", "main: (): i32 {\n  a: [1048576]u8\n  a[0] == u8(0) ? 42 | 1\n}\n", "left to the C backend: " + inlineReason("the local a", 1048576) + " (1): main"},
		{"a table", fmt.Sprintf("big: [%d]u8\n\nmain: (): i32 = big[0] == u8(0) ? 42 | 1\n", nativegen.MaxTableBytes+1), "left to the C backend: " + tableReason("big", nativegen.MaxTableBytes+1) + " (1): main"},
		{"an array past the count", corpusSource(t, corpusLongLocal), "left to the C backend: " + countReason("a", 4294967297) + " (1): main"},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("verified.oak", c.source).WithVerifiedProfile().EmitExecutable().Get()
			if err == nil {
				t.Fatal("the verified profile accepted a program with a function left to the C backend")
			}
			if !strings.Contains(err.Error(), c.want) {
				t.Errorf("the verified profile refuses with\n  %s\nwant it to say\n  %s", err, c.want)
			}
		})
	}
}

// A program linked by the Oak assembler has no C backend to leave a zero
// table to. It is refused, which is right where no lane can build it, and
// the refusal says what the array is and what the bound is.
func TestNativeLinkRefusesAZeroTablePastTheBound(t *testing.T) {
	requireArm64Host(t)
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	_, err := New().WithSource("linked.oak", corpusSource(t, corpusLongGlobal)).EmitExecutable().Get()
	runtime.ReadMemStats(&after)
	declinedCheaply(t, "the corpus's long global, linked natively", after.TotalAlloc-before.TotalAlloc, 0)
	want := fmt.Sprintf("the global big is 4294967296 bytes of zeros that nothing writes, and the native lane lays out at most %d bytes of zero tables", nativegen.MaxTableBytes)
	if err == nil || !strings.Contains(err.Error(), want) {
		t.Errorf("the natively linked build answers\n  %v\nwant a refusal that says\n  %s", err, want)
	}
}

// The RV64 lane has the same bound on a local it fills in place, and the
// same count.
func TestNativeLargeLocalIsDeclinedOnRV64(t *testing.T) {
	for _, c := range []struct {
		name, source, want string
	}{
		{"2^32 - 1 bytes", "main: (): i32 {\n  a: [4294967295]u8\n  a[0] == u8(0) ? 42 | 1\n}\n", inlineReason("the local a", 4294967295)},
		{"past the count", "main: (): i32 {\n  a: [4294967297]u8\n  a[0] == u8(0) ? 42 | 1\n}\n", countReason("a", 4294967297)},
	} {
		t.Run(c.name, func(t *testing.T) {
			var before, after runtime.MemStats
			runtime.ReadMemStats(&before)
			started := time.Now()
			model, err := New().WithSource("local.oak", c.source).WithTarget(rv64Linux).WithNativeBodies().WithNativeAsm().SemanticModel().Get()
			took := time.Since(started)
			runtime.ReadMemStats(&after)
			if err != nil {
				t.Fatal(err)
			}
			declinedCheaply(t, "rv64", after.TotalAlloc-before.TotalAlloc, took)
			if got := model.NativeFallbacks["main"]; got != c.want {
				t.Errorf("main is left to the C backend with\n  %q, want\n  %q", got, c.want)
			}
		})
	}
}

// returnedArray is a program whose function `get` returns a global array
// of n bytes by value: the lane writes a result that long into the
// caller's area, outside its own frame.
func returnedArray(n int) string {
	return fmt.Sprintf("big: [%[1]d]u8\n\nget: (n: u32): [%[1]d]u8 {\n  big[n] = u8(42)\n  big\n}\n\nmain: (): i32 = i32(get(u32(7))[7])\n", n)
}

// A result is written to the caller's area, which the callee's frame never
// held to anything, so the frame check that came after the body did not
// bound it: a function that returns 65,536 bytes held seven gigabytes in
// `oak build --native` when it was stopped after thirty seconds, and one
// that returns 16,384 did not finish in ten. Past nativegen.MaxInlineBytes
// a result leaves its function to the C backend before any of it is
// copied, with the reason, and the program gives the C lane's value.
func TestNativeLargeResultIsDeclinedBeforeItIsCopied(t *testing.T) {
	requireArm64Host(t)
	past := nativegen.MaxInlineBytes + 1
	for _, c := range []struct {
		name, source, want string
	}{
		{"64 KiB", returnedArray(65536), inlineReason("a result", 65536)},
		{"one byte past the bound", returnedArray(past), inlineReason("a result", int64(past))},
		{"a record that holds an array", "Buf: type = struct { data: [1048576]u8, n: u32 }\n\nheld: Buf\n\nget: (k: u32): Buf {\n  held.n = k\n  held\n}\n\nmain: (): i32 = i32_bits_u32(get(u32(42)).n)\n", inlineReason("a result", 1048580)},
	} {
		t.Run(c.name, func(t *testing.T) {
			model, allocated, took := lowerLargeArrays(t, "result", c.source)
			declinedCheaply(t, c.name, allocated, took)
			if verdict, lowered := model.NativeVerdicts["get"]; lowered {
				t.Fatalf("get was lowered natively (%s): a result past the bound leaves its function to the C backend", verdict.Kind)
			}
			if got := model.NativeFallbacks["get"]; got != c.want {
				t.Errorf("get is left to the C backend with\n  %q, want\n  %q", got, c.want)
			}
			if code, abnormal := runNativeLane(t, "result", c.source); abnormal || code != 42 {
				t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
			}
		})
	}
}

// At the bound a result is still the lane's: a function that returns
// nativegen.MaxInlineBytes bytes is lowered, as it was, and the program
// exits 42. Its verdict is the one it had, which is not a proof: the
// verifier does not read a global returned whole.
func TestNativeResultAtTheBoundIsLowered(t *testing.T) {
	requireArm64Host(t)
	source := returnedArray(nativegen.MaxInlineBytes)
	model, _, _ := lowerLargeArrays(t, "result", source)
	if _, lowered := model.NativeVerdicts["get"]; !lowered {
		t.Fatalf("get was not lowered natively: %s", model.NativeFallbacks["get"])
	}
	if code, abnormal := runNativeLane(t, "result", source); abnormal || code != 42 {
		t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
	}
}

// copiedRecord is a program whose function `put` copies a record of n + 4
// bytes from its parameter, which is the caller's memory, into an element
// of a global: a copy between two places outside the frame. The loop that
// runs once keeps `put` a function of its own.
func copiedRecord(n int) string {
	return fmt.Sprintf("Buf: type = struct { data: [%d]u8, n: u32 }\n\npool: [4]Buf\n\nput: (b: Buf, i: u32): u32 {\n  k: u32 = 0\n  while k < u32(1) {\n    pool[i] = b\n    k = k + u32(1)\n  }\n  pool[i].n\n}\n\nheld: Buf\n\nmain: (): i32 {\n  held.n = u32(42)\n  i32_bits_u32(put(held, u32(1)))\n}\n", n)
}

// A copy between two places outside the frame is bounded as a result is.
// It was emitted whatever its size, at a cost that grew with the square of
// it: 0.5 s for a record of 4,100 bytes, 1.5 s for one of 8,196, and for
// one of 16,388 the native build stopped in the assembler after five
// seconds, on a load whose offset the instruction cannot hold (`off: 16384
// is outside 0..16380`), where the C lane builds the program. Past
// nativegen.MaxInlineBytes the copy leaves its function to the C backend.
func TestNativeLargeCopyOutsideTheFrameIsDeclined(t *testing.T) {
	requireArm64Host(t)
	for _, c := range []struct {
		name  string
		array int
	}{
		{"four bytes past the bound", nativegen.MaxInlineBytes},
		{"16,388 bytes", 16384},
	} {
		t.Run(c.name, func(t *testing.T) {
			source := copiedRecord(c.array)
			model, allocated, took := lowerLargeArrays(t, "copy", source)
			declinedCheaply(t, c.name, allocated, took)
			if verdict, lowered := model.NativeVerdicts["put"]; lowered {
				t.Fatalf("put was lowered natively (%s): a copy past the bound leaves its function to the C backend", verdict.Kind)
			}
			if got, want := model.NativeFallbacks["put"], inlineReason("a copy", int64(c.array)+4); got != want {
				t.Errorf("put is left to the C backend with\n  %q, want\n  %q", got, want)
			}
			if code, abnormal := runNativeLane(t, "copy", source); abnormal || code != 42 {
				t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
			}
		})
	}
}

// At the bound such a copy is still the lane's: a record of exactly
// nativegen.MaxInlineBytes bytes is copied in place, `put` is lowered with
// the verdict it had, and the program exits 42.
func TestNativeCopyOutsideTheFrameAtTheBoundIsLowered(t *testing.T) {
	requireArm64Host(t)
	source := copiedRecord(nativegen.MaxInlineBytes - 4)
	model, _, _ := lowerLargeArrays(t, "copy", source)
	if _, lowered := model.NativeVerdicts["put"]; !lowered {
		t.Fatalf("put was not lowered natively: %s", model.NativeFallbacks["put"])
	}
	if code, abnormal := runNativeLane(t, "copy", source); abnormal || code != 42 {
		t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
	}
}

// An array passed by value is copied for the callee into the caller's
// frame, and the copy was emitted before the frame that holds it was
// measured: for an argument of one mebibyte, 65,536 pairs of instructions
// and 440 MB before `main` was left to the C backend for its frame. The
// copy is declined first.
func TestNativeLargeArgumentIsDeclinedBeforeItIsCopied(t *testing.T) {
	requireArm64Host(t)
	source := "big: [1048576]u8\n\nsum: (a: [1048576]u8, n: u32): u32 {\n  n == u32(0) ? u32(a[5]) | sum(a, n - u32(1))\n}\n\nmain: (): i32 {\n  big[5] = u8(42)\n  i32_bits_u32(sum(big, u32(2)))\n}\n"
	model, allocated, took := lowerLargeArrays(t, "argument", source)
	declinedCheaply(t, "an argument of 1 MiB", allocated, took)
	if got, want := model.NativeFallbacks["main"], inlineReason("a copy", 1048576); got != want {
		t.Errorf("main is left to the C backend with\n  %q, want\n  %q", got, want)
	}
	if code, abnormal := runNativeLane(t, "argument", source); abnormal || code != 42 {
		t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
	}
}

// writtenGlobal is a program that writes one element of a global array of
// n bytes and reads it back. Written, the array is not a table: the lane
// addresses it where the C backend keeps it.
func writtenGlobal(n int64, index string) string {
	return fmt.Sprintf("big: [%d]u8\n\nmain: (): i32 {\n  big[%s] = u8(42)\n  i32(big[%s])\n}\n", n, index, index)
}

// The lanes count an array in 32 bits (nativegen.MaxArrayElements): an
// index is compared in 32 bits against the length as a 32-bit constant,
// and an index of more bits traps when a high one is set. An array of more
// elements was taken with its length modulo 2^32. For `big:
// [4294967297]u8` and `last: u64 = 4294967296` the lane's `main` trapped at
// `big[last]`, an element the specification and the C backend store and
// read (docs/spec/90-backend.md section 6d), under the verdict `not
// verified (every path traps)`. For a literal index the lowering was right
// and the verifier, which read the length the same way, refused the build
// (OAK-C0000); for index 0 of 2^32 + 1 elements it proved the body through
// the same reading. Such an array now leaves the function that names it to
// the C backend where it is resolved: as a global, as a local and as a
// parameter. This is the lanes' limit, not a repair of the count.
//
// What is checked: that the function is not lowered, so it has no
// verdict; the reason it is left with; and, for the programs that are run,
// the exit status of the native lane's build, which is the C lane's. What
// is not: the trap. It was read from the machine code of the body the lane
// used to emit and was never run, because an image that holds an array of
// 2 GiB or more is not loaded on darwin/arm64 (docs/spec/90-backend.md
// section 6b). The programs run here because their `main` is the C
// backend's now and the C compiler removes an array it can show unused.
// The program that passes the array by value is not run.
func TestNativeArrayPastTheCountIsLeftToTheCBackend(t *testing.T) {
	requireArm64Host(t)
	for _, c := range []struct {
		name, source string
		// declined are the functions left to the C backend, each with its
		// reason; exit is the program's exit status, or -1 when it is not run.
		declined map[string]string
		exit     int
	}{
		{"a u64 index past 32 bits", "big: [4294967297]u8\n\nmain: (): i32 {\n  last: u64 = 4294967296\n  big[last] = u8(42)\n  i32(big[last])\n}\n", map[string]string{"main": countReason("big", 4294967297)}, 42},
		{"a literal index", writtenGlobal(4294967297, "1"), map[string]string{"main": countReason("big", 4294967297)}, 42},
		{"2^32 elements", writtenGlobal(4294967296, "0"), map[string]string{"main": countReason("big", 4294967296)}, 42},
		{"the first of 2^32 + 1 elements", writtenGlobal(4294967297, "0"), map[string]string{"main": countReason("big", 4294967297)}, 42},
		{"a zero table", "big: [4294967296]u8\n\nmain: (): i32 = big[0] == u8(0) ? 42 | 1\n", map[string]string{"main": countReason("big", 4294967296)}, 42},
		{"a local", corpusSource(t, corpusLongLocal), map[string]string{"main": countReason("a", 4294967297)}, 91},
		{"a parameter", "big: [4294967297]u8\n\nfirst: (a: [4294967297]u8, k: u32): u8 {\n  k == u32(0) ? a[0] | first(a, k - u32(1))\n}\n\nmain: (): i32 {\n  big[0] = u8(42)\n  i32(first(big, u32(1)))\n}\n", map[string]string{"first": countReason("a", 4294967297), "main": countReason("big", 4294967297)}, -1},
	} {
		t.Run(c.name, func(t *testing.T) {
			model, allocated, took := lowerLargeArrays(t, "count", c.source)
			declinedCheaply(t, c.name, allocated, took)
			for _, table := range model.NativeData {
				t.Errorf("the object carries %s, %d bytes: an array past the count is not a table of the native lane", table.Name, len(table.Bytes))
			}
			for function, want := range c.declined {
				if verdict, lowered := model.NativeVerdicts[function]; lowered {
					t.Errorf("%s was lowered natively (%s: %s), want it left to the C backend: %s", function, verdict.Kind, verdict.Message, want)
					continue
				}
				if got := model.NativeFallbacks[function]; got != want {
					t.Errorf("%s is left to the C backend with\n  %q, want\n  %q", function, got, want)
				}
			}
			if c.exit < 0 {
				return
			}
			if code, abnormal := runNativeLane(t, "count", c.source); abnormal || code != c.exit {
				t.Errorf("the program exits with %d (abnormal exit: %v), want %d", code, abnormal, c.exit)
			}
		})
	}
}

// At the count an array is still the lane's: `main` writes and reads the
// first element of a global of exactly nativegen.MaxArrayElements bytes,
// and is lowered and proven. The verdict is what is checked. The program
// is not run: its image holds the array, four gigabytes less a byte, and
// darwin/arm64 does not load it (docs/spec/90-backend.md section 6b).
func TestNativeArrayAtTheCountIsLowered(t *testing.T) {
	requireArm64Host(t)
	model, _, _ := lowerLargeArrays(t, "count", writtenGlobal(nativegen.MaxArrayElements, "0"))
	verdict, lowered := model.NativeVerdicts["main"]
	if !lowered {
		t.Fatalf("main was not lowered natively: %s", model.NativeFallbacks["main"])
	}
	if verdict.Kind != asm.VerdictProven {
		t.Errorf("main: want proven, got %s: %s", verdict.Kind, verdict.Message)
	}
}
