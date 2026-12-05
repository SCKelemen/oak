package compiler

import (
	"context"
	"encoding/binary"
	"fmt"
	"math"
	"math/big"
	"regexp"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/codegen/metal/gpu"
)

// The Metal realization of a kernel computes what the C realization
// computes (docs/spec/56-kernels.md): an operator has the value it has at
// the type the checker recorded for it. Two things broke that on the
// device and not on the host (docs/notes/library-language-requests-2026-11.md,
// D65).
//
// An operator reads its operands as Metal types them. A conditional that
// stands where a type is expected has each arm checked against that type
// (docs/spec/20-types.md section 3.1): under a u64, `(c ? n | m)` with
// n, m: u32 is a u64 to the checker, and `(c ? n : m)` is a uint in Metal.
// The sum of two of them was a uint sum, which wraps at 32 bits, where the
// C realization calls the helper of the recorded type; their complement
// was the complement of 32 bits; and over two u8 the difference was the
// int -2, of which a conversion to f32 took the float.
//
// A value handed to a helper was converted to the helper's parameter. An
// index, a window's start and a window's count of 64 bits went to a uint,
// which drops their high half before the check: an index of 2^32 + 1 read
// the element at 1 with the fault word at zero, where the C realization
// checks in 64 bits and traps.
//
// The rows below are held three ways: by the text of the emitted Metal,
// which needs no device; on the host, by the interpreter and by the C
// realization built and run; and on the device where there is one,
// through the runner the launch tests use.

// kernelRow is one kernel of these tests: an expression over a
// conditional of narrower arms, stored where a wider type is expected.
type kernelRow struct {
	name         string
	narrow, wide string // the type of n and m, and of w
	result       string // the element type of y; the wide type where empty
	helper       string // a function the kernel calls, or ""
	setup        string // a statement before the store, or ""
	body         string // the stored expression over c, n, m, w
	n, m, w      *big.Int
	// want is the value stored, at the checker's types. For an f32 result
	// it is the integer the float is of.
	want *big.Int
	// holds is what the Metal of the kernel holds, as fragments of its
	// text: the operator the row is about over the operand at its recorded
	// type. either is two spellings of one fragment, of which the type
	// selects one: `+ - *` are written plain at u32 and u64 and through
	// the unsigned carrier at every other type.
	holds  []string
	either []string
}

func (r kernelRow) element() string {
	if r.result != "" {
		return r.result
	}
	return r.wide
}

// kernelText is the row's helper and kernel. The condition and the
// operands come from the launch, so that no compiler knows them.
func (r kernelRow) kernelText() string {
	var b strings.Builder
	if r.helper != "" {
		b.WriteString(r.helper + "\n")
	}
	fmt.Fprintf(&b, "%s: (gid: u32, sel: u32, a: []%s, b: []%s, ws: []%s, y: [*]%s): () (kernel) = {\n", r.name, r.narrow, r.narrow, r.wide, r.element())
	fmt.Fprintf(&b, "  gid < len(y) ? {\n    c: Bool = sel != 0\n    n: %s = a[gid]\n    m: %s = b[gid]\n    w: %s = ws[gid]\n", r.narrow, r.narrow, r.wide)
	if r.setup != "" {
		b.WriteString("    " + r.setup + "\n")
	}
	fmt.Fprintf(&b, "    y[gid] = %s\n  }\n}\n", r.body)
	return b.String()
}

var mslNames = map[string]string{
	"u8": "uchar", "u16": "ushort", "u32": "uint", "u64": "ulong",
	"i8": "char", "i16": "short", "i32": "int", "i64": "long",
}

// kernelRows are the rows: the operators whose Metal reads its operands
// as Metal types them, over a conditional, a conditional of blocks and a
// nested one, at every pair of a narrower and a wider type of one
// signedness that a kernel has; the positions a kernel expects a type
// from; a conversion to f32 over a narrow pair; and a conditional whose
// arms already have the recorded type, whose text is what it was.
func kernelRows() []kernelRow {
	const cond = "(c ? n | m)"
	var rows []kernelRow
	number := 0
	add := func(narrow, wide string, row kernelRow) {
		number++
		row.name = fmt.Sprintf("k%d", number)
		row.narrow, row.wide = narrow, wide
		if row.m == nil {
			row.m = big.NewInt(3)
		}
		if row.w == nil {
			row.w = big.NewInt(7)
		}
		rows = append(rows, row)
	}
	two, one := big.NewInt(2), big.NewInt(1)
	for _, pair := range widenedPairs() {
		narrow, wide := pair[0], pair[1]
		if wide == "u128" {
			continue // a kernel has no u128
		}
		converted := fmt.Sprintf("((%s)($c ? $n : $m))", mslNames[wide])
		high := minus(greatest(narrow), 5)
		twice := new(big.Int).Mul(high, two)
		// The unsigned carrier of the wider type, in which `+ - *` are
		// computed where they are not written plain.
		carrier := "(" + mslNames["u"+wide[1:]] + ")"
		if narrow[0] == 'u' {
			half := new(big.Int).Lsh(one, bitsOf(narrow)-1)
			add(narrow, wide, kernelRow{body: "^" + cond, n: high, want: new(big.Int).Sub(greatest(wide), high), holds: []string{"~" + converted}})
			add(narrow, wide, kernelRow{body: cond + " + " + cond, n: high, want: twice,
				either: []string{converted + " + " + converted, carrier + converted + " + " + carrier + converted}})
			add(narrow, wide, kernelRow{body: cond + " - m", n: big.NewInt(3), m: big.NewInt(5), want: minus(greatest(wide), 1),
				either: []string{converted + " - $m", carrier + converted + " - " + carrier + "$m"}})
			add(narrow, wide, kernelRow{body: cond + " * " + cond, n: half, want: new(big.Int).Mul(half, half),
				either: []string{converted + " * " + converted, carrier + converted + " * " + carrier + converted}})
			add(narrow, wide, kernelRow{body: "-" + cond, n: big.NewInt(6), want: minus(greatest(wide), 5), holds: []string{"0u - " + carrier + converted}})
			// A block has the type of its value, so the conditional of two
			// blocks is the one that is converted.
			add(narrow, wide, kernelRow{body: "^(c ? { n } | { m })", n: high, want: new(big.Int).Sub(greatest(wide), high), holds: []string{"~" + converted}})
			add(narrow, wide, kernelRow{body: "(c ? " + cond + " | m) + m", n: high, want: plus(high, 3),
				holds: []string{fmt.Sprintf("((%s)($c ? %s : $m)) + ", mslNames[wide], converted)}})
			continue
		}
		low, top := least(narrow), greatest(narrow)
		add(narrow, wide, kernelRow{body: "-" + cond, n: low, want: new(big.Int).Neg(low), holds: []string{"0u - " + carrier + converted}})
		add(narrow, wide, kernelRow{body: cond + " + " + cond, n: high, want: twice, holds: []string{carrier + converted + " + " + carrier + converted}})
		add(narrow, wide, kernelRow{body: cond + " - m", n: plus(low, 3), m: big.NewInt(10), want: minus(low, 7), holds: []string{carrier + converted + " - " + carrier + "$m"}})
		add(narrow, wide, kernelRow{body: cond + " * " + cond, n: top, want: new(big.Int).Mul(top, top), holds: []string{carrier + converted + " * " + carrier + converted}})
	}
	// The positions, with the complement of a u32 conditional under a u64.
	n := big.NewInt(4294967290)
	wideCpl := new(big.Int).Sub(greatest("u64"), n)
	held := "~((ulong)($c ? $n : $m))"
	add("u32", "u64", kernelRow{setup: "x: u64 = ^" + cond, body: "x", n: n, want: wideCpl, holds: []string{held}})
	add("u32", "u64", kernelRow{setup: "x: u64 = w", body: "x", n: n, want: big.NewInt(7), holds: []string{"ulong $x = $w;"}})
	add("u32", "u64", kernelRow{helper: "takewide: (v: u64): u64 = v", body: "takewide(^" + cond + ")", n: n, want: wideCpl, holds: []string{held}})
	add("u32", "u64", kernelRow{helper: "flipwide: (c: Bool, n: u32, m: u32): u64 = ^" + cond, body: "flipwide(c, n, m)", n: n, want: wideCpl, holds: []string{held}})
	add("u32", "u64", kernelRow{body: "w + ^" + cond, n: n, want: plus(wideCpl, 7), holds: []string{"($w + (ulong)(" + held + "))"}})
	add("u32", "u64", kernelRow{body: "(w == ^" + cond + " ? 1 | 0)", n: n, w: wideCpl, want: big.NewInt(1), holds: []string{"($w == (ulong)(" + held + "))"}})
	// A narrow pair under a conversion that reads the difference as it
	// stands: Metal promotes two uchar to int, and the float of the int -2
	// is not the float of the u32 4294967294.
	add("u8", "u32", kernelRow{result: "f32", body: "f32_round_u32(" + cond + " - m)", n: big.NewInt(3), m: big.NewInt(5), want: minus(greatest("u32"), 1),
		holds: []string{"((float)(((uint)($c ? $n : $m)) - $m))"}})
	add("u16", "u64", kernelRow{result: "f32", body: "f32_round_u64(" + cond + " - m)", n: big.NewInt(3), m: big.NewInt(5), want: minus(greatest("u64"), 1),
		holds: []string{"((float)(((ulong)($c ? $n : $m)) - $m))"}})
	// Arms that have the recorded type already: the text is what it was.
	add("u32", "u64", kernelRow{body: "(c ? w | w) + w", n: n, want: big.NewInt(14), holds: []string{"$y[$gid] = (($c ? $w : $w) + $w);"}})
	add("u32", "u64", kernelRow{body: cond + " + m", result: "u32", n: big.NewInt(5), want: big.NewInt(8), holds: []string{"$y[$gid] = (($c ? $n : $m) + $m);"}})
	return rows
}

// kernelRowsProgram is the rows as one program. Its main runs each kernel
// once on the host and answers 42, or the number of the first row whose
// value is not the one the checker's types give.
func kernelRowsProgram(rows []kernelRow) string {
	var kernels, locals strings.Builder
	tail := "42"
	for i := len(rows) - 1; i >= 0; i-- {
		r := rows[i]
		want := r.want.String()
		if r.element() == "f32" {
			want = fmt.Sprintf("f32_round_%s(%s)", r.wide, want)
		}
		tail = fmt.Sprintf("(y%d[0] == %s ? %s | %d)", i, want, tail, i+1)
	}
	seen := map[string]bool{}
	for i, r := range rows {
		text := r.kernelText()
		if r.helper != "" {
			if seen[r.helper] {
				text = strings.TrimPrefix(text, r.helper+"\n")
			}
			seen[r.helper] = true
		}
		kernels.WriteString(text + "\n")
		zero := "0"
		if r.element() == "f32" {
			zero = "0.0"
		}
		fmt.Fprintf(&locals, "  a%[1]d: [1]%[2]s = [%[4]s]\n  b%[1]d: [1]%[2]s = [%[5]s]\n  ws%[1]d: [1]%[3]s = [%[6]s]\n  y%[1]d: [1]%[7]s = [%[8]s]\n",
			i, r.narrow, r.wide, r.n, r.m, r.w, r.element(), zero)
		fmt.Fprintf(&locals, "  %s(0, 1, view(&a%[2]d), view(&b%[2]d), view(&ws%[2]d), span(&y%[2]d))\n", r.name, i)
	}
	return kernels.String() + "main: (): i32 {\n" + locals.String() + "  " + tail + "\n}\n"
}

// metalBody is the text of one kernel of the emitted Metal with the
// helpers before it: everything a row's fragments may stand in.
func metalBody(t *testing.T, source, name string) string {
	t.Helper()
	body := regexp.MustCompile(`(?s)` + regexp.QuoteMeta(kernelLine(name)) + `.*?\n\}\n`).FindString(source)
	if body == "" {
		t.Fatalf("the emitted Metal has no kernel %s", name)
	}
	return body
}

// TestKernelOperandsAreWrittenAtTheirRecordedType reads the emitted Metal
// of every row: a conditional or a block whose arms are narrower than the
// type the checker recorded for it is converted to that type before any
// operator reads it, and one whose arms have that type is written as it
// was. A row whose Metal does not hold the operator it is about fails
// here, where no device is.
func TestKernelOperandsAreWrittenAtTheirRecordedType(t *testing.T) {
	rows := kernelRows()
	result, err := New().WithSource("rows.oak", kernelRowsProgram(rows)).EmitMetal().Get()
	if err != nil {
		t.Fatalf("the Metal emitter refuses the rows: %v", err)
	}
	for _, r := range rows {
		text := metalBody(t, result.Source, r.name)
		if r.helper != "" {
			// A helper is emitted ahead of the kernels, under a private name.
			text = result.Source
		}
		for _, fragment := range r.holds {
			if fragment = metalText(fragment); !strings.Contains(text, fragment) {
				t.Errorf("%s, %s at %s to %s: the Metal does not hold %q, so the row does not hold what it is about:\n%s", r.name, r.body, r.narrow, r.wide, fragment, text)
			}
		}
		if len(r.either) != 0 && !strings.Contains(text, metalText(r.either[0])) && !strings.Contains(text, metalText(r.either[1])) {
			t.Errorf("%s, %s at %s to %s: the Metal holds neither %q nor %q, so the row does not hold what it is about:\n%s", r.name, r.body, r.narrow, r.wide, r.either[0], r.either[1], text)
		}
		if len(r.holds)+len(r.either) == 0 {
			t.Errorf("%s, %s: the row says nothing of its Metal", r.name, r.body)
		}
	}
	// No row hands a 64-bit index or window to a check, so the file does
	// not carry the function that fits one to 32 bits.
	if strings.Contains(result.Source, "oak_fit") {
		t.Error("the Metal of the rows carries oak_fit, and no row needs it")
	}
}

// TestKernelOperatorsHaveOneValueOnTheHost runs the rows on the
// interpreter and through the C realization: each has the value the
// checker's types give it. The device is held to the same values below.
func TestKernelOperatorsHaveOneValueOnTheHost(t *testing.T) {
	rows := kernelRows()
	comp := func() Compilation { return New().WithSource("rows.oak", kernelRowsProgram(rows)) }
	if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
		t.Fatalf("a check for vet: %v", err)
	}
	t.Run("interpreter", func(t *testing.T) {
		if got := interpretCheckedCompilation(t, comp()); got != 42 {
			t.Errorf("interpreted %d, want 42 (the number of a row is the first that has another value)", got)
		}
	})
	t.Run("c", func(t *testing.T) {
		if _, code, abnormal := buildAndRunFrom(t, "kernel_rows", comp()); abnormal || code != 42 {
			t.Errorf("compiled exit=(%d, abnormal=%v), want 42 (the number of a row is the first that has another value)", code, abnormal)
		}
	})
}

// scalarBytes is a value of an integer type as the device's buffers hold
// it, and of f32 as the float of the integer.
func scalarBytes(t *testing.T, typ string, value *big.Int) gpu.Arg {
	t.Helper()
	if typ == "f32" {
		rounded, _ := new(big.Float).SetInt(value).Float32()
		out := make([]byte, 4)
		binary.LittleEndian.PutUint32(out, math.Float32bits(rounded))
		return out
	}
	size := int(bitsOf(typ) / 8)
	bits := new(big.Int).And(value, new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), bitsOf(typ)), big.NewInt(1)))
	out := make([]byte, size)
	bits.FillBytes(out)
	for i, j := 0, size-1; i < j; i, j = i+1, j-1 {
		out[i], out[j] = out[j], out[i]
	}
	return out
}

// TestE2EKernelOperatorsOnDevice launches every row on the device: the
// span holds the value the checker's types give, the one the host has,
// and the fault word is zero.
func TestE2EKernelOperatorsOnDevice(t *testing.T) {
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Minute)
	defer cancel()
	rows := kernelRows()
	result, err := New().WithSource("rows.oak", kernelRowsProgram(rows)).EmitMetal().Get()
	if err != nil {
		t.Fatalf("the Metal emitter refuses the rows: %v", err)
	}
	zero := big.NewInt(0)
	for _, r := range rows {
		res, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, r.name), 1, map[string]gpu.Arg{
			"sel": u32arg(1),
			"a":   scalarBytes(t, r.narrow, r.n),
			"b":   scalarBytes(t, r.narrow, r.m),
			"ws":  scalarBytes(t, r.wide, r.w),
			"y":   scalarBytes(t, r.element(), zero),
		})
		if err != nil {
			t.Errorf("%s, %s at %s to %s: %v", r.name, r.body, r.narrow, r.wide, err)
			continue
		}
		want := scalarBytes(t, r.element(), r.want)
		if res.Fault != 0 || string(res.Spans["y"]) != string(want) {
			t.Errorf("%s, %s at %s to %s with n = %s: the device has fault %d and %x, want %x (%s)", r.name, r.body, r.narrow, r.wide, r.n, res.Fault, res.Spans["y"], []byte(want), r.want)
		}
	}
}

// A value handed on at a narrower type than the checker's. The index of a
// buffer or of a local array that the checker did not prove, and a
// window's start and count, are checked against a length of 32 bits by
// helpers that take a uint; one of 64 bits is fitted to 32 first, and one
// that does not fit raises the fault its place raises.
const kernelHandedProgram = `
at64: (gid: u32, i: u64, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[i] }
}

ati64: (gid: u32, i: i64, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[i] }
}

local64: (gid: u32, i: u64, y: [*]u32): () (kernel) = {
  gid < len(y) ? {
    t: [4]u32 = [10, 20, 30, 40]
    y[gid] = t[i]
  }
}

stored64: (gid: u32, i: u64, y: [*]u32): () (kernel) = {
  gid < len(y) ? {
    t: [4]u32 = [10, 20, 30, 40]
    t[i] = 7
    y[gid] = t[1]
  }
}

window64: (gid: u32, s: u64, n: u64, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? {
    w: []u32 = subslice(x, s, n)
    y[gid] = w[0]
  }
}

narrow32: (gid: u32, i: u32, s: u32, n: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? {
    w: []u32 = subslice(x, s, n)
    y[gid] = w[0] + x[i]
  }
}
`

// kernelHanded is one launch of a kernel of kernelHandedProgram over
// x = [10, 20, 30, 40]: its 64-bit arguments, and what the host does. A
// launch the host traps on has a nonzero fault word on the device; one it
// finishes has the value and a fault word of zero.
type kernelHanded struct {
	kernel string
	args   map[string]int64 // i, s, n
	traps  bool
	value  uint32
}

var kernelHandedRows = []kernelHanded{
	{"at64", map[string]int64{"i": 1}, false, 20},
	{"at64", map[string]int64{"i": 9}, true, 0},
	{"at64", map[string]int64{"i": 1<<32 + 1}, true, 0},
	{"at64", map[string]int64{"i": -1}, true, 0},
	{"ati64", map[string]int64{"i": 2}, false, 30},
	{"ati64", map[string]int64{"i": -1}, true, 0},
	{"ati64", map[string]int64{"i": -(1 << 32) + 1}, true, 0},
	{"local64", map[string]int64{"i": 2}, false, 30},
	{"local64", map[string]int64{"i": 1<<32 + 2}, true, 0},
	{"stored64", map[string]int64{"i": 1}, false, 7},
	{"stored64", map[string]int64{"i": 1<<32 + 1}, true, 0},
	{"window64", map[string]int64{"s": 3, "n": 1}, false, 40},
	{"window64", map[string]int64{"s": 3, "n": 2}, true, 0},
	{"window64", map[string]int64{"s": 0, "n": 1<<32 + 1}, true, 0},
	{"window64", map[string]int64{"s": 1 << 32, "n": 1}, true, 0},
}

// handedCall is the call of the row's kernel on the host, with its
// arguments in the kernel's order.
func (h kernelHanded) handedCall() string {
	spell := func(name, typ string) string {
		value := h.args[name]
		if typ == "u64" {
			return fmt.Sprintf("u64(%d)", uint64(value))
		}
		return fmt.Sprintf("i64(%d)", value)
	}
	switch h.kernel {
	case "at64":
		return "at64(0, " + spell("i", "u64") + ", view(&x), span(&y))"
	case "ati64":
		return "ati64(0, " + spell("i", "i64") + ", view(&x), span(&y))"
	case "local64", "stored64":
		return h.kernel + "(0, " + spell("i", "u64") + ", span(&y))"
	}
	return "window64(0, " + spell("s", "u64") + ", " + spell("n", "u64") + ", view(&x), span(&y))"
}

// TestKernelHandsA64BitIndexToItsCheckThroughTheFit reads the Metal: an
// index, a start and a count of 64 bits go through oak_fit with the fault
// of their place, one of 32 bits is written as it was, and a file whose
// kernels hand on no such value does not carry the function.
func TestKernelHandsA64BitIndexToItsCheckThroughTheFit(t *testing.T) {
	result, err := New().WithSource("handed.oak", kernelHandedProgram+"main: (): i32 = 0\n").EmitMetal().Get()
	if err != nil {
		t.Fatalf("the Metal emitter refuses the kernels: %v", err)
	}
	for kernel, wants := range map[string][]string{
		"at64":     {"$x[oak_check(oak_fit((ulong)$i, 1u, oak_fault), $#x, oak_fault)]"},
		"ati64":    {"$x[oak_check(oak_fit((ulong)$i, 1u, oak_fault), $#x, oak_fault)]"},
		"local64":  {"$t[oak_check(oak_fit((ulong)$i, 1u, oak_fault), 4u, oak_fault)]"},
		"stored64": {"$t[oak_check(oak_fit((ulong)$i, 1u, oak_fault), 4u, oak_fault)] = 7u;"},
		"window64": {"uint $#w = oak_fit((ulong)$n, 4u, oak_fault);", "$x + oak_subslice(oak_fit((ulong)$s, 4u, oak_fault), $#w, $#x, oak_fault);"},
		"narrow32": {"uint $#w = $n;", "$x + oak_subslice($s, $#w, $#x, oak_fault);", "$x[oak_check($i, $#x, oak_fault)]"},
	} {
		body := metalBody(t, result.Source, kernel)
		for _, want := range wants {
			if want = metalText(want); !strings.Contains(body, want) {
				t.Errorf("%s: the Metal does not hold %q:\n%s", kernel, want, body)
			}
		}
	}
	if got := strings.Count(result.Source, "static inline uint oak_fit("); got != 1 {
		t.Errorf("the file defines oak_fit %d times, want once", got)
	}
	narrow, err := New().WithSource("narrow.oak", kernelProgram).EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(narrow.Source, "oak_fit") {
		t.Error("a file whose kernels index with 32 bits carries oak_fit")
	}
}

// TestE2EKernelTrapsOnTheHostWhereItFaultsOnDevice is the host's half of
// the rows: the C realization of each launch traps, or has the value. A
// launch test replays on the device only what the host finished
// (docs/spec/110-testing.md, "Launch targets"), so these rows are held
// here on the host and below on the device, each against the row.
func TestE2EKernelTrapsOnTheHostWhereItFaultsOnDevice(t *testing.T) {
	skipInShort(t)
	for i, h := range kernelHandedRows {
		t.Run(fmt.Sprintf("%s_%d", h.kernel, i), func(t *testing.T) {
			t.Parallel()
			source := kernelHandedProgram + "main: (): i32 {\n  x: [4]u32 = [10, 20, 30, 40]\n  y: [1]u32 = [0]\n  " + h.handedCall() + "\n  i32_bits_u32(y[0])\n}\n"
			_, code, abnormal := buildAndRunFrom(t, fmt.Sprintf("handed_%d", i), New().WithSource("handed.oak", source))
			switch {
			case h.traps && !abnormal:
				t.Errorf("%s: the host ends with %d, want a trap", h.handedCall(), code)
			case !h.traps && (abnormal || uint32(code) != h.value):
				t.Errorf("%s: the host ends with (%d, abnormal=%v), want %d", h.handedCall(), code, abnormal, h.value)
			}
		})
	}
}

// TestE2EKernelFaultsOnDeviceWhereTheHostTraps launches the same rows on
// the device and reads the fault word: nonzero where the host traps, and
// zero with the host's value where it does not. Before the fit, an index
// of 2^32 + 1 read the element at 1, a window of 2^32 + 1 elements was a
// window of one and a window at 2^32 a window at 0, each with the fault
// word at zero.
func TestE2EKernelFaultsOnDeviceWhereTheHostTraps(t *testing.T) {
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	result, err := New().WithSource("handed.oak", kernelHandedProgram+"main: (): i32 = 0\n").EmitMetal().Get()
	if err != nil {
		t.Fatalf("the Metal emitter refuses the kernels: %v", err)
	}
	word := func(v int64) gpu.Arg {
		out := make([]byte, 8)
		binary.LittleEndian.PutUint64(out, uint64(v))
		return out
	}
	x := append(append(append(u32arg(10), u32arg(20)...), u32arg(30)...), u32arg(40)...)
	for _, h := range kernelHandedRows {
		args := map[string]gpu.Arg{"y": u32arg(0)}
		for name, value := range h.args {
			args[name] = word(value)
		}
		if h.kernel == "at64" || h.kernel == "ati64" || h.kernel == "window64" {
			args["x"] = x
		}
		res, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, h.kernel), 1, args)
		if err != nil {
			t.Errorf("%s: %v", h.handedCall(), err)
			continue
		}
		switch {
		case h.traps && res.Fault == 0:
			t.Errorf("%s: the host traps, and the device has no fault and %d", h.handedCall(), binary.LittleEndian.Uint32(res.Spans["y"]))
		case !h.traps && (res.Fault != 0 || binary.LittleEndian.Uint32(res.Spans["y"]) != h.value):
			t.Errorf("%s: the device has fault %d and %d, want no fault and %d", h.handedCall(), res.Fault, binary.LittleEndian.Uint32(res.Spans["y"]), h.value)
		}
	}
}

// kernelStore is the first store into an element of the first kernel of a
// checked program.
func kernelStore(t *testing.T, model *SemanticModel) *ast.IndexAssignmentStatement {
	t.Helper()
	var found *ast.IndexAssignmentStatement
	var visit func(node ast.Node)
	visit = func(node ast.Node) {
		switch n := node.(type) {
		case *ast.BlockStatement:
			for _, s := range n.Statements {
				visit(s)
			}
		case *ast.BlockExpression:
			if n.Block != nil {
				visit(n.Block)
			}
		case *ast.ExpressionStatement:
			visit(n.Expression)
		case *ast.MatchExpression:
			for _, arm := range n.Arms {
				visit(arm.Body)
			}
		case *ast.IndexAssignmentStatement:
			if found == nil {
				found = n
			}
		}
	}
	for _, statement := range model.Tree.Root.Statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && fn.Kernel {
			visit(fn.Body)
		}
	}
	if found == nil {
		t.Fatal("the kernel stores into no element")
	}
	return found
}

// TestKernelExpressionWithoutARecordIsRefused holds the other side of the
// rule: where the checker recorded no type for a conditional, or for an
// index that goes through the check, the emitter takes neither Metal's
// type for it nor the type its position asks for. The checker records one
// for every expression it accepts but a literal that nothing types, so a
// node of a checked kernel is copied here, where its record is not found.
func TestKernelExpressionWithoutARecordIsRefused(t *testing.T) {
	for _, tc := range []struct {
		name, body, want string
		// copy puts a copy of the node the case is about in its place.
		copy func(t *testing.T, store *ast.IndexAssignmentStatement)
	}{
		{"a conditional", "y[gid] = (sel != 0 ? a[gid] | a[gid]) + 1", "has no recorded type, and Metal's type for it is not taken in its place",
			func(t *testing.T, store *ast.IndexAssignmentStatement) {
				sum, isSum := store.Value.(*ast.InfixExpression)
				if !isSum {
					t.Fatalf("the stored value is a %T, want the sum", store.Value)
				}
				conditional, isConditional := sum.Left.(*ast.MatchExpression)
				if !isConditional {
					t.Fatalf("the sum's left operand is a %T, want the conditional", sum.Left)
				}
				again := *conditional
				sum.Left = &again
			}},
		{"an index that goes through the check", "y[gid] = a[i + 1]", "has no recorded type, and its width is not taken from Metal",
			func(t *testing.T, store *ast.IndexAssignmentStatement) {
				read, isRead := store.Value.(*ast.IndexExpression)
				if !isRead {
					t.Fatalf("the stored value is a %T, want the element", store.Value)
				}
				index, isSum := read.Index.(*ast.InfixExpression)
				if !isSum {
					t.Fatalf("the index is a %T, want the sum", read.Index)
				}
				again := *index
				read.Index = &again
			}},
	} {
		source := "k: (gid: u32, sel: u32, i: u64, a: []u32, y: [*]u64): () (kernel) = {\n  gid < len(y) ? { " + tc.body + " }\n}\nmain: (): i32 = 0\n"
		model, err := New().WithSource("k.oak", source).Check().Get()
		if err != nil {
			t.Fatalf("%s: %v", tc.name, err)
		}
		if _, err := metal.Emit(model.Tree.Root, model.TypeChecker); err != nil {
			t.Fatalf("%s: the kernel as it was checked: %v", tc.name, err)
		}
		tc.copy(t, kernelStore(t, model))
		if _, err := metal.Emit(model.Tree.Root, model.TypeChecker); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s without a record: the emitter says %v, want a refusal that names it", tc.name, err)
		}
	}
}
