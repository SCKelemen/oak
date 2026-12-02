package compiler

import (
	"fmt"
	"os"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/nativegen"
)

// The native lane's work on a large array is bounded
// (docs/spec/94-assembler.md section 9, "Bounds on what is laid out"). Two
// costs had no bound. A local was zeroed with one instruction for every
// sixteen bytes before its frame was measured: `a: [4294967297]u8` asked
// for 268 million instructions and `oak build --native` did not return. And
// every top-level array that nothing writes was built as a table, byte for
// byte, before any body was lowered: `big: [4294967296]u8` cost four
// gigabytes for a program whose `main` is `42`. Both programs are in the
// corpus, which built them on the C lane only. A table whose elements are
// written out is as large as its literal and has no bound; the zero
// tables of a program, each of them one number of the source, have one
// together.
//
// The lane now declines first: the function, or the table, is the C
// backend's, with a reason, and the program builds under `--native` and
// gives the C lane's value. These tests hold the two bounds from both
// sides: past each the cost is small and the reason is stated, and just
// under each the body is still lowered and proven.

// The two programs of the corpus.
const (
	corpusLongLocal  = "../regressions/cases/post-review/d25-slice-of-a-long-array-that-fits.oak"
	corpusLongGlobal = "../regressions/cases/post-review/d25-long-array-is-zeroed.oak"
)

// What lowering a program whose arrays are past the bounds may cost. The
// lane declines before it allocates or emits, so the cost is that of a
// small program; without the bounds the first is four gigabytes and the
// second is never reached.
const (
	declinedAllocation = 64 << 20
	declinedTime       = 30 * time.Second
)

// inlineReason and tableReason are the reasons the lane declines with.
func inlineReason(what string, bytes int64) string {
	return fmt.Sprintf("%s of %d bytes (the lane fills or copies at most %d bytes in place)", what, bytes, nativegen.MaxInlineBytes)
}

func tableReason(name string, bytes int64) string {
	return fmt.Sprintf("the zero table %s of %d bytes (the lane lays out at most %d bytes of zero tables)", name, bytes, nativegen.MaxTableBytes)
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
// literal. The reason names the local and the bound.
func TestNativeLargeLocalIsDeclinedBeforeItIsLowered(t *testing.T) {
	requireArm64Host(t)
	past := nativegen.MaxInlineBytes + 1
	for _, c := range []struct {
		name, source, function, want string
	}{
		{"the corpus's long local", corpusSource(t, corpusLongLocal), "main", inlineReason("the local a", 4294967297)},
		{"2^33 words", "main: (): i32 {\n  a: [8589934592]u64\n  a[0] == u64(0) ? 42 | 1\n}\n", "main", inlineReason("the local a", 8589934592*8)},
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
			"the corpus's long global", corpusSource(t, corpusLongGlobal),
			map[string]string{"unused": inlineReason("the local a", 4294967296)},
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
// laid out. The body that reads the third is left to the C backend, and
// the bodies that read the first two are lowered and proven.
func TestNativeZeroTablesShareTheBound(t *testing.T) {
	requireArm64Host(t)
	half := int64(nativegen.MaxTableBytes / 2)
	source := fmt.Sprintf(`first: [%[1]d]u8
second: [%[1]d]u8
third: [%[1]d]u8

one: (): u8 = first[%[2]d]
two: (): u8 = second[%[2]d]
three: (): u8 = third[%[2]d]

main: (): i32 = (one() == u8(0) && two() == u8(0) && three() == u8(0)) ? 42 | 1
`, half, half-1)
	model, allocated, took := lowerLargeArrays(t, "tables", source)
	declinedCheaply(t, "three zero tables", allocated, took)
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

// At the bound a zero table is laid out, and the body that reads it is
// lowered natively and proven: the last element of a table of exactly
// nativegen.MaxTableBytes bytes, of bytes and of words. A table whose
// elements are written out is laid out past the bound too: the source
// that spells it is its bound.
func TestNativeTableAtTheBoundIsLaidOutAndProven(t *testing.T) {
	requireArm64Host(t)
	words := nativegen.MaxTableBytes/8 + 1
	for _, c := range []struct {
		name, source string
		bytes        int64
	}{
		{"bytes", fmt.Sprintf("big: [%d]u8\n\nmain: (): i32 = big[%d] == u8(0) ? 42 | 1\n", nativegen.MaxTableBytes, nativegen.MaxTableBytes-1), nativegen.MaxTableBytes},
		{"words", fmt.Sprintf("big: [%d]u64\n\nmain: (): i32 = big[%d] == u64(0) ? 42 | 1\n", nativegen.MaxTableBytes/8, nativegen.MaxTableBytes/8-1), nativegen.MaxTableBytes},
		{"a literal past the bound", fmt.Sprintf("big: [%d]u64 = %s\n\nmain: (): i32 = big[%d] == u64(%d) ? 42 | 1\n", words, literalOf("u64", words), words-1, (words-1)%250+1), int64(words) * 8},
	} {
		t.Run(c.name, func(t *testing.T) {
			source := c.source
			model, _, _ := lowerLargeArrays(t, "table", source)
			if len(model.NativeData) != 1 || int64(len(model.NativeData[0].Bytes)) != c.bytes {
				t.Fatalf("the object carries %d tables, want one of %d bytes", len(model.NativeData), c.bytes)
			}
			verdict, lowered := model.NativeVerdicts["main"]
			if !lowered {
				t.Fatalf("main was not lowered natively: %s", model.NativeFallbacks["main"])
			}
			if verdict.Kind != asm.VerdictProven {
				t.Errorf("main: want proven, got %s: %s", verdict.Kind, verdict.Message)
			}
			if code, abnormal := runNativeLane(t, "table", source); abnormal || code != 42 {
				t.Errorf("the program exits with %d (abnormal exit: %v), want 42", code, abnormal)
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
		{"a local", corpusSource(t, corpusLongLocal), "left to the C backend: " + inlineReason("the local a", 4294967297) + " (1): main"},
		{"a table", fmt.Sprintf("big: [%d]u8\n\nmain: (): i32 = big[0] == u8(0) ? 42 | 1\n", nativegen.MaxTableBytes+1), "left to the C backend: " + tableReason("big", nativegen.MaxTableBytes+1) + " (1): main"},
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

// The RV64 lane has the same bound on a local it fills in place.
func TestNativeLargeLocalIsDeclinedOnRV64(t *testing.T) {
	source := "main: (): i32 {\n  a: [4294967297]u8\n  a[0] == u8(0) ? 42 | 1\n}\n"
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	started := time.Now()
	model, err := New().WithSource("local.oak", source).WithTarget(rv64Linux).WithNativeBodies().WithNativeAsm().SemanticModel().Get()
	took := time.Since(started)
	runtime.ReadMemStats(&after)
	if err != nil {
		t.Fatal(err)
	}
	declinedCheaply(t, "rv64", after.TotalAlloc-before.TotalAlloc, took)
	if got, want := model.NativeFallbacks["main"], inlineReason("the local a", 4294967297); got != want {
		t.Errorf("main is left to the C backend with\n  %q, want\n  %q", got, want)
	}
}
