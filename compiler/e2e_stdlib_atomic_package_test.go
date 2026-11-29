package compiler

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/semir"
)

// The atomic package (docs/spec/89-atomic.md): `atomic.<operation>_<order>`
// is the builtin `atomic_<operation>_<order>`, and the package declares the
// fetch-max and fetch-min compositions. These tests execute every operation
// at every order it has, single-threaded, through the interpreter, the C
// backend, and (on an AArch64 host) the native backend, against a model
// written here: value results, both paths of every compare-exchange with
// the observed value, wraparound of fetch-add and fetch-sub at 8, 32 and 64
// bits, and the no-op paths of fetch-max and fetch-min.

var atomicRMWOrders = []string{"relaxed", "acquire", "release", "acq_rel", "seq_cst"}

var atomicCASOrders = []string{
	"relaxed_relaxed", "acquire_relaxed", "acquire_acquire", "release_relaxed",
	"acq_rel_relaxed", "acq_rel_acquire", "seq_cst_relaxed", "seq_cst_acquire", "seq_cst_seq_cst",
}

// atomicCell models one cell of a width: the value it holds, and the
// running checksum a family function returns (acc = acc * 33 + result,
// wrapping at 32 bits, the result truncated to 32 bits).
type atomicCell struct {
	bits  uint
	value uint64
	acc   uint32
	body  strings.Builder
}

func (c *atomicCell) mask() uint64 {
	if c.bits == 64 {
		return ^uint64(0)
	}
	return uint64(1)<<c.bits - 1
}

func (c *atomicCell) lit(v uint64) string {
	return fmt.Sprintf("u%d(%d)", c.bits, v&c.mask())
}

// observe folds one returned carrier value into the checksum and emits the
// Oak statement that does the same.
func (c *atomicCell) observe(expr string, result uint64) {
	narrowed := expr
	switch c.bits {
	case 8:
		narrowed = "u32(" + expr + ")"
	case 64:
		narrowed = "u32_trunc_u64(" + expr + ")"
	}
	fmt.Fprintf(&c.body, "    acc = acc * u32(33) + %s\n", narrowed)
	c.acc = c.acc*33 + uint32(result&c.mask())
}

func (c *atomicCell) store(order string, v uint64) {
	fmt.Fprintf(&c.body, "    atomic.store_%s(cells[i], %s)\n", order, c.lit(v))
	c.value = v & c.mask()
}

func (c *atomicCell) load(order string) {
	c.observe(fmt.Sprintf("atomic.load_%s(cells[i])", order), c.value)
}

// fetch applies one of the fetch family (add, sub, and, or, xor) or an
// exchange: the prior value is the result.
func (c *atomicCell) fetch(operation, order string, operand uint64) {
	prior := c.value
	switch operation {
	case "fetch_add":
		c.value = (prior + operand) & c.mask()
	case "fetch_sub":
		c.value = (prior - operand) & c.mask()
	case "fetch_and":
		c.value = prior & operand
	case "fetch_or":
		c.value = prior | (operand & c.mask())
	case "fetch_xor":
		c.value = prior ^ (operand & c.mask())
	case "exchange":
		c.value = operand & c.mask()
	}
	c.observe(fmt.Sprintf("atomic.%s_%s(cells[i], %s)", operation, order, c.lit(operand)), prior)
}

// cas is the strong compare-exchange: the observed value is the result, and
// the cell changes exactly when it equals expected.
func (c *atomicCell) cas(orders string, expected, desired uint64) {
	observed := c.value
	if observed == expected&c.mask() {
		c.value = desired & c.mask()
	}
	c.observe(fmt.Sprintf("atomic.compare_exchange_%s(cells[i], %s, %s)", orders, c.lit(expected), c.lit(desired)), observed)
}

// extreme is one of the package's compositions: fetch_max or fetch_min.
func (c *atomicCell) extreme(operation, order string, operand uint64) {
	prior := c.value
	if (operation == "fetch_max" && operand > prior) || (operation == "fetch_min" && operand < prior) {
		c.value = operand
	}
	c.observe(fmt.Sprintf("atomic.%s_u%d_%s(cells, i, %s)", operation, c.bits, order, c.lit(operand)), prior)
}

// function renders the family as an Oak function over a span of cells and
// returns the checksum it must compute.
func (c *atomicCell) function(name string) (source string, want uint32) {
	return fmt.Sprintf("%s: (cells: [*]Atomic[u%d], i: u32): u32 {\n  i < len(cells) ? {\n    acc: u32 = u32(7)\n%s    acc\n  } | { u32(0) }\n}\n\n", name, c.bits, c.body.String()), c.acc
}

type atomicFamily struct {
	name string
	bits uint
	want uint32
}

// atomicPackageProgram builds the whole-matrix program and the checksum
// each family function returns. main yields 0, or the one-based index of
// the first family whose checksum is wrong.
func atomicPackageProgram() (string, []atomicFamily) {
	var src strings.Builder
	var families []atomicFamily
	add := func(name string, c *atomicCell) {
		text, want := c.function(name)
		src.WriteString(text)
		families = append(families, atomicFamily{name: name, bits: c.bits, want: want})
	}
	src.WriteString("package main\n\nimport(\"atomic\")\n\n")

	c := &atomicCell{bits: 32, acc: 7}
	for k, pair := range [][2]string{{"relaxed", "relaxed"}, {"release", "acquire"}, {"seq_cst", "seq_cst"}} {
		c.store(pair[0], uint64(1000+k))
		c.load(pair[1])
	}
	for _, order := range []string{"acquire", "release", "acq_rel", "seq_cst"} {
		fmt.Fprintf(&c.body, "    atomic.fence_%s()\n", order)
		c.load("relaxed")
	}
	add("loads_stores_fences", c)

	// fetch-add and fetch-sub cross the top and the bottom of the carrier.
	for _, bits := range []uint{8, 32, 64} {
		c = &atomicCell{bits: bits, acc: 7}
		c.store("relaxed", c.mask()-3)
		for k, order := range atomicRMWOrders {
			c.fetch("fetch_add", order, uint64(2+k))
		}
		c.load("relaxed")
		c.store("relaxed", 3)
		for k, order := range atomicRMWOrders {
			c.fetch("fetch_sub", order, uint64(2+k))
		}
		c.load("relaxed")
		add(fmt.Sprintf("add_sub_u%d", bits), c)

		c = &atomicCell{bits: bits, acc: 7}
		c.store("relaxed", 0xF0F0F0F0F0F0F0F0)
		for k, order := range atomicRMWOrders {
			c.fetch("fetch_or", order, uint64(1)<<uint(k))
			c.fetch("fetch_and", order, ^(uint64(0x10) << uint(k%3)))
			c.fetch("fetch_xor", order, 0xA5A5A5A5A5A5A5A5>>uint(k))
		}
		c.load("relaxed")
		for k, order := range atomicRMWOrders {
			c.fetch("exchange", order, uint64(40+k))
		}
		c.load("relaxed")
		add(fmt.Sprintf("bits_exchange_u%d", bits), c)

		// Every legal pair: a success (the observed value is expected, the
		// cell becomes desired), then a failure (the observed value is the
		// cell's, which does not change).
		c = &atomicCell{bits: bits, acc: 7}
		c.store("relaxed", 5)
		for k, orders := range atomicCASOrders {
			c.cas(orders, c.value, c.value+uint64(10+k))
			c.cas(orders, c.value+1, 999)
			c.load("relaxed")
		}
		add(fmt.Sprintf("compare_exchange_u%d", bits), c)
	}

	// The package's compositions: raising, equal, and non-raising operands.
	for _, bits := range []uint{32, 64} {
		c = &atomicCell{bits: bits, acc: 7}
		c.store("relaxed", 100)
		for k, order := range []string{"relaxed", "acq_rel", "seq_cst"} {
			c.extreme("fetch_max", order, uint64(90+k))
			c.extreme("fetch_max", order, c.value)
			c.extreme("fetch_max", order, c.mask()-uint64(3-k))
			c.load("relaxed")
			c.extreme("fetch_min", order, c.mask())
			c.extreme("fetch_min", order, c.value)
			c.extreme("fetch_min", order, uint64(50-10*k))
			c.load("relaxed")
		}
		c.extreme("fetch_min", "relaxed", 0)
		c.extreme("fetch_max", "relaxed", 0)
		c.load("relaxed")
		add(fmt.Sprintf("max_min_u%d", bits), c)
	}

	// A named cell and a record field: the namespace reaches every storage
	// path a builtin does, which no function over a span could.
	src.WriteString(`Cursor: type = struct { tail: Atomic[u32], head: Atomic[u32], pad: u32 }

hits: Atomic[u64]

named_and_fields: (cursor: [*]Cursor): u32 {
  len(cursor) > u32(0) ? {
    atomic.store_release(cursor[0].tail, u32(40))
    prior: u32 = atomic.fetch_or_acq_rel(cursor[0].tail, u32(3))
    seen: u32 = atomic.compare_exchange_acq_rel_acquire(cursor[0].head, u32(0), prior)
    prior + seen + atomic.load_acquire(cursor[0].tail) + atomic.load_acquire(cursor[0].head)
  } | { u32(0) }
}

main: (): i32 {
  cells8: [2]Atomic[u8]
  cells32: [2]Atomic[u32]
  cells64: [2]Atomic[u64]
  cursors: [1]Cursor
  code: i32 = 0
`)
	for k, family := range families {
		fmt.Fprintf(&src, "  r%d: u32 = %s(span(&cells%d), u32(1))\n", k, family.name, family.bits)
		fmt.Fprintf(&src, "  code = code == 0 && r%d != u32(%d) ? i32(%d) | code\n", k, family.want, k+1)
	}
	// 40 + 0 + 43 + 40
	fmt.Fprintf(&src, "  fields: u32 = named_and_fields(span(&cursors))\n  code = code == 0 && fields != u32(123) ? i32(%d) | code\n", len(families)+1)
	fmt.Fprintf(&src, "  before: u64 = atomic.fetch_sub_seq_cst(hits, u64(1))\n  after: u64 = atomic.load_seq_cst(hits)\n")
	fmt.Fprintf(&src, "  code = code == 0 && (before != u64(0) || after != u64(18446744073709551615)) ? i32(%d) | code\n  code\n}\n", len(families)+2)
	return src.String(), families
}

func atomicModule(t *testing.T, program string) string {
	t.Helper()
	return writeModule(t, map[string]string{
		"oak.mod":  "module example.com/atomic-test\noak 0.1.0\n",
		"main.oak": program,
	})
}

// interpretPackageMain runs a package's main through the interpreter.
func interpretPackageMain(t *testing.T, comp Compilation) int64 {
	t.Helper()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetArithmeticWidths(model.TypeChecker.ArithmeticType)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if evalErr, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating the program: %s", evalErr.Message)
		}
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if evalErr, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in main: %s", evalErr.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("main returned %s", result.Inspect())
	}
	return integer.Value
}

func describeAtomicFailure(code int, families []atomicFamily) string {
	if code >= 1 && code <= len(families) {
		return "family " + families[code-1].name
	}
	return fmt.Sprintf("check %d after the families", code-len(families))
}

func TestE2EStdlibAtomicPackageEveryOperationAndOrder(t *testing.T) {
	program, families := atomicPackageProgram()
	// The matrix is complete: every builtin the catalogue spells appears in
	// its qualified form.
	for _, family := range []string{"load", "store", "fetch_add", "fetch_sub", "fetch_and", "fetch_or", "fetch_xor", "exchange", "fence"} {
		for _, order := range atomicRMWOrders {
			if _, exists := semir.LookupAtomicBuiltin("atomic_" + family + "_" + order); exists && !strings.Contains(program, "atomic."+family+"_"+order+"(") {
				t.Fatalf("the program does not exercise atomic.%s_%s", family, order)
			}
		}
	}
	for _, orders := range atomicCASOrders {
		if _, exists := semir.LookupAtomicBuiltin("atomic_compare_exchange_" + orders); !exists || !strings.Contains(program, "atomic.compare_exchange_"+orders+"(") {
			t.Fatalf("compare-exchange pair %s is not exercised", orders)
		}
	}

	root := atomicModule(t, program)
	comp := New().WithPackageDir(root)
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, forbidden := range []string{"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED", "OAK_INVALID_ATOMIC"} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("the atomic package emitted forbidden %q", forbidden)
		}
	}

	if got := interpretPackageMain(t, comp); got != 0 {
		t.Fatalf("interpreter: %s disagrees with the model", describeAtomicFailure(int(got), families))
	}
	if code, abnormal := buildPackageAndRun(t, comp); abnormal || code != 0 {
		t.Fatalf("C backend: exit (%d, abnormal=%v): %s disagrees with the model", code, abnormal, describeAtomicFailure(code, families))
	}

	if runtime.GOARCH != "arm64" {
		return
	}
	var infos []string
	native := New().WithPackageDir(root).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	_, code, abnormal := buildAndRunFrom(t, "atomic_native", native)
	joined := strings.Join(infos, "\n")
	if abnormal || code != 0 {
		t.Fatalf("native backend: exit (%d, abnormal=%v): %s disagrees with the model\n%s", code, abnormal, describeAtomicFailure(code, families), joined)
	}
	// Every family over a span of cells is lowered by the native backend,
	// not left to C: the run above executed Oak's own instructions.
	for _, family := range families {
		if !strings.Contains(joined, "asm unit "+family.name+":") {
			t.Errorf("%s must lower natively; diagnostics:\n%s", family.name, joined)
		}
	}
	// The verifier's verdict on each unit, for the record (-v): proven
	// equal to its Oak body, or trusted where the verifier does not decide.
	for _, info := range infos {
		if strings.HasPrefix(info, "native backend: asm unit ") {
			t.Log(info)
		}
	}
	// The fetch family, exchange, and compare-exchange are decided, not
	// trusted: the assembly verifier proves each unit's result and the span
	// memory it writes equal to the Oak body's (docs/spec/89-atomic.md
	// section 8). The compositions and the fences are outside what it
	// decides and are not asserted here.
	for _, family := range families {
		if !strings.HasPrefix(family.name, "add_sub_") && !strings.HasPrefix(family.name, "bits_exchange_") && !strings.HasPrefix(family.name, "compare_exchange_") {
			continue
		}
		proven := false
		for _, info := range infos {
			if strings.HasPrefix(info, "native backend: asm unit "+family.name+": proven equal to its Oak body") && strings.Contains(info, "the span memory it writes (cells)") {
				proven = true
			}
		}
		if !proven {
			t.Errorf("%s: the native lowering is not proven equal to its Oak body", family.name)
		}
	}
}

var qualifiedAtomicBuiltin = regexp.MustCompile(`atomic\.(load|store|fetch_add|fetch_sub|fetch_and|fetch_or|fetch_xor|exchange|compare_exchange|fence)_`)

// The namespace is free by construction: the qualified program and the same
// program spelled with the flat builtins are one program after module
// elaboration, so the C and the native assembly are identical text.
func TestE2EStdlibAtomicNamespaceEmitsTheBuiltins(t *testing.T) {
	qualified, _ := atomicPackageProgram()
	flat := qualifiedAtomicBuiltin.ReplaceAllString(qualified, "atomic_${1}_")
	if flat == qualified || qualifiedAtomicBuiltin.MatchString(flat) {
		t.Fatal("the flat spelling was not derived")
	}
	// One module directory holds both spellings in turn: the emitted C
	// records source positions, and the two texts have the same columns.
	root := atomicModule(t, qualified)
	respell := func(text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(root, "main.oak"), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	qualifiedC, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	var qualifiedNative NativeOutput
	if runtime.GOARCH == "arm64" {
		if qualifiedNative, err = New().WithPackageDir(root).WithNativeBodies().WithNativeAsm().EmitNative(HostObjectFormat()).Get(); err != nil {
			t.Fatal(err)
		}
	}
	respell(flat)
	flatC, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if qualifiedC != flatC {
		at := 0
		for at < len(qualifiedC) && at < len(flatC) && qualifiedC[at] == flatC[at] {
			at++
		}
		from, to := max(at-200, 0), min(at+200, min(len(qualifiedC), len(flatC)))
		t.Fatalf("the qualified and flat spellings emit different C at byte %d:\n--- qualified ---\n%s\n--- flat ---\n%s", at, qualifiedC[from:to], flatC[from:to])
	}
	if runtime.GOARCH != "arm64" {
		return
	}
	flatNative, err := New().WithPackageDir(root).WithNativeBodies().WithNativeAsm().EmitNative(HostObjectFormat()).Get()
	if err != nil {
		t.Fatal(err)
	}
	if qualifiedNative.C != flatNative.C || string(qualifiedNative.Object) != string(flatNative.Object) {
		t.Fatal("the qualified and flat spellings emit different native objects")
	}
}

// A name outside the builtin catalogue is not conjured: an illegal order is
// the module loader's missing member, and a builtin's own diagnostics keep
// their meaning under the qualified spelling.
func TestE2EStdlibAtomicNamespaceRejections(t *testing.T) {
	for _, tc := range []struct{ name, body, want string }{
		{"illegal load order", "atomic.load_release(cell)", "OAK-M0105"},
		{"illegal store order", "atomic.store_acquire(cell, u32(1))\n  u32(0)", "OAK-M0105"},
		{"relaxed fence", "atomic.fence_relaxed()\n  u32(0)", "OAK-M0105"},
		{"release failure order", "atomic.compare_exchange_acq_rel_release(cell, u32(0), u32(1))", "OAK-M0105"},
		{"unknown operation", "atomic.fetch_nand_relaxed(cell, u32(1))", "OAK-M0105"},
		{"a temporary is not a cell", "atomic.load_acquire(u32(1))", "requires a named Atomic[T] cell"},
		{"carrier mismatch", "atomic.fetch_or_relaxed(cell, u64(1))", "value must be u32"},
		{"private member", "atomic.umax32(u32(1), u32(2))", "OAK-M0106"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			program := "package main\n\nimport(\"atomic\")\n\ncell: Atomic[u32]\n\nprobe: (): u32 {\n  " + tc.body + "\n}\n\nmain: (): i32 {\n  i32_bits_u32(probe())\n}\n"
			_, err := New().WithPackageDir(atomicModule(t, program)).EmitC().Get()
			if err == nil {
				t.Fatalf("accepted:\n%s", program)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("diagnostic %q does not mention %q", err.Error(), tc.want)
			}
		})
	}
	// Without the import the qualified spelling does not exist; the flat
	// builtins remain the language's.
	_, err := New().WithPackageDir(atomicModule(t, "package main\n\ncell: Atomic[u32]\n\nmain: (): i32 {\n  i32_bits_u32(atomic.load_acquire(cell))\n}\n")).EmitC().Get()
	if err == nil {
		t.Fatal("atomic.load_acquire resolved without import(\"atomic\")")
	}
	// The namespace follows the import's alias, as members do.
	aliased := "package main\n\nsync := import(\"atomic\")\n\ncell: Atomic[u32]\n\nmain: (): i32 {\n  sync.store_release(cell, u32(41))\n  _ = sync.fetch_add_relaxed(cell, u32(1))\n  i32_bits_u32(sync.load_acquire(cell)) - i32(42)\n}\n"
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(atomicModule(t, aliased))); abnormal || code != 0 {
		t.Fatalf("aliased import: exit (%d, abnormal=%v)", code, abnormal)
	}
}

// atomicThreadedProgram exports the operations a contended cell is driven
// through: a flag set and cleared per thread, a counter raised and lowered,
// and a high-water and a low-water mark.
const atomicThreadedProgram = `package main

import("atomic")

pub setup: (cells: [*]Atomic[u64]): () {
  assert(len(cells) == u32(4))
  atomic.store_seq_cst(cells[0], u64(0))
  atomic.store_seq_cst(cells[1], u64(0))
  atomic.store_seq_cst(cells[2], u64(0))
  atomic.store_seq_cst(cells[3], u64(18446744073709551615))
}

// Thread id owns bit id of cells[0]: it sets, toggles twice, and clears its
// bit n times and finally leaves it set. Every prior value it sees has its
// own bit in the state its own last operation left, whatever the others do.
pub flags: (cells: [*]Atomic[u64], id: u32, n: u32): u32 {
  bit: u64 = u64(1) << u64(id)
  wrong: u32 = 0
  k: u32 = 0
  while k < n {
    a: u64 = atomic.fetch_or_acq_rel(cells[0], bit)
    b: u64 = atomic.fetch_xor_relaxed(cells[0], bit)
    c: u64 = atomic.fetch_xor_seq_cst(cells[0], bit)
    d: u64 = atomic.fetch_and_release(cells[0], ^bit)
    wrong = wrong + ((a & bit) != u64(0) ? u32(1) | u32(0))
    wrong = wrong + ((b & bit) == u64(0) ? u32(1) | u32(0))
    wrong = wrong + ((c & bit) != u64(0) ? u32(1) | u32(0))
    wrong = wrong + ((d & bit) == u64(0) ? u32(1) | u32(0))
    k = k + 1
  }
  _ = atomic.fetch_or_seq_cst(cells[0], bit)
  wrong
}

// Each thread adds 3 and subtracts 2, n times: the counter ends at threads * n.
pub count: (cells: [*]Atomic[u64], n: u32): () {
  k: u32 = 0
  while k < n {
    _ = atomic.fetch_add_relaxed(cells[1], u64(3))
    _ = atomic.fetch_sub_relaxed(cells[1], u64(2))
    k = k + 1
  }
}

// Thread id offers the values id * n + 1 .. id * n + n to the high-water
// mark and the low-water mark, cycling the three orders. A returned prior
// value never exceeds the largest value offered anywhere (and never falls
// below the smallest).
pub marks: (cells: [*]Atomic[u64], id: u32, n: u32): u32 {
  wrong: u32 = 0
  k: u32 = 1
  while k <= n {
    v: u64 = u64(id) * u64(n) + u64(k)
    hi: u64 = k % u32(3) == u32(0) ? atomic.fetch_max_u64_relaxed(cells, u32(2), v) | (k % u32(3) == u32(1) ? atomic.fetch_max_u64_acq_rel(cells, u32(2), v) | atomic.fetch_max_u64_seq_cst(cells, u32(2), v))
    lo: u64 = k % u32(3) == u32(0) ? atomic.fetch_min_u64_relaxed(cells, u32(3), v) | (k % u32(3) == u32(1) ? atomic.fetch_min_u64_acq_rel(cells, u32(3), v) | atomic.fetch_min_u64_seq_cst(cells, u32(3), v))
    wrong = wrong + (atomic.load_acquire(cells[2]) < v ? u32(1) | u32(0))
    wrong = wrong + (atomic.load_acquire(cells[3]) > v ? u32(1) | u32(0))
    wrong = wrong + (hi > u64(8) * u64(n) ? u32(1) | u32(0))
    wrong = wrong + (lo == u64(0) ? u32(1) | u32(0))
    k = k + 1
  }
  wrong
}
`

const atomicThreadedHarness = `
#include <pthread.h>
#include <stdio.h>
#ifndef N
#define N 100000u
#endif
#define P 4
static _Atomic(u64) shared[4];
#define CELLS (oak_span_Atomic_u64){ shared, 4 }
static u32 wrong_flags[P], wrong_marks[P];
static void *worker(void *a) {
  u32 id = (u32)(long)a;
  wrong_flags[id] = oak_flags(CELLS, id, N);
  oak_count(CELLS, N);
  wrong_marks[id] = oak_marks(CELLS, id, N);
  return NULL;
}
int main(void) {
  pthread_t threads[P];
  oak_setup(CELLS);
  for (long i = 0; i < P; i++) if (pthread_create(&threads[i], NULL, worker, (void *)i) != 0) return 20;
  for (int i = 0; i < P; i++) pthread_join(threads[i], NULL);
  for (int i = 0; i < P; i++) {
    if (wrong_flags[i] != 0) { printf("thread %d: %u wrong flag observations\n", i, wrong_flags[i]); return 1; }
    if (wrong_marks[i] != 0) { printf("thread %d: %u wrong mark observations\n", i, wrong_marks[i]); return 2; }
  }
  if (atomic_load(&shared[0]) != (u64)((1u << P) - 1)) { printf("flags %llx\n", (unsigned long long)atomic_load(&shared[0])); return 3; }
  if (atomic_load(&shared[1]) != (u64)P * N) { printf("count %llu\n", (unsigned long long)atomic_load(&shared[1])); return 4; }
  if (atomic_load(&shared[2]) != (u64)P * N) { printf("high-water %llu\n", (unsigned long long)atomic_load(&shared[2])); return 5; }
  if (atomic_load(&shared[3]) != 1) { printf("low-water %llu\n", (unsigned long long)atomic_load(&shared[3])); return 6; }
  printf("atomic ok\n");
  return 0;
}
`

// Four threads drive one cell each way at once: the linearized outcomes —
// every thread's own bit as its own operations left it, an exact counter,
// the exact maximum and minimum of everything offered — hold in the
// machine code the C backend emits at -O2.
func TestE2EStdlibAtomicPackageUnderContention(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	code, err := New().WithPackageDir(atomicModule(t, atomicThreadedProgram)).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	cPath, binPath := filepath.Join(dir, "atomic.c"), filepath.Join(dir, "atomic")
	if err := os.WriteFile(cPath, []byte(code+atomicThreadedHarness), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c11", "-O2", "-pthread", "-Wno-parentheses-equality", "-o", binPath, cPath).CombinedOutput(); err != nil {
		t.Fatalf("cc: %v\n%s", err, out)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 120*time.Second)
	defer cancel()
	out, err := exec.CommandContext(ctx, binPath).CombinedOutput()
	if err != nil || !strings.Contains(string(out), "atomic ok") {
		t.Fatalf("threaded atomic harness: %v\n%s", err, out)
	}
}
