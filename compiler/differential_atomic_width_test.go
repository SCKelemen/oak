package compiler

import (
	"fmt"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// An atomic cell holds values of its carrier, so every atomic operation
// computes in the carrier's width (docs/spec/65-machine-memory.md sections
// 1, 4 and 8): the interpreter and the compiled C must agree on what a cell
// holds and what an operation returns at and across the wrap point of every
// carrier. The interpreter's cell once had no carrier — it was an int64 —
// so a u32 cell holding 16 that was given 2^32 - 8 held 2^32 + 8 there and 8
// in the compiled program, and `oak prove`, which runs the interpreter,
// refuted a theorem the program satisfies and decided one it violates.

// atomicWidthCarrier is one row of the carrier table: the type T of an
// Atomic[T], and its width.
type atomicWidthCarrier struct {
	name string
	bits uint
}

// atomicWidthCarriers are the carriers a program can declare a cell of.
// TestAtomicWidthTableCoversEveryCarrier holds the table to the type
// checker's own list.
var atomicWidthCarriers = []atomicWidthCarrier{
	{"u8", 8}, {"u16", 16}, {"u32", 32}, {"u64", 64},
	{"i8", 8}, {"i16", 16}, {"i32", 32}, {"i64", 64},
}

func (c atomicWidthCarrier) signed() bool { return c.name[0] == 'i' }

// mask keeps the low bits of the carrier: the model of every operation is
// arithmetic on N-bit patterns, which is the same for both signs.
func (c atomicWidthCarrier) mask(pattern uint64) uint64 {
	if c.bits >= 64 {
		return pattern
	}
	return pattern & (uint64(1)<<c.bits - 1)
}

// literal spells the carrier value with the given bit pattern. A signed value
// is written through the `bits` conversion from the unsigned type of its
// width (docs/spec/20-types.md section 11.1), so the minimum needs no
// negative literal.
func (c atomicWidthCarrier) literal(pattern uint64) string {
	pattern = c.mask(pattern)
	if c.signed() {
		return fmt.Sprintf("%s_bits_u%d(u%d(%d))", c.name, c.bits, c.bits, pattern)
	}
	return fmt.Sprintf("%s(%d)", c.name, pattern)
}

// value prints the carrier value with the given bit pattern for a message.
func (c atomicWidthCarrier) value(pattern uint64) string {
	pattern = c.mask(pattern)
	if c.signed() {
		shift := 64 - c.bits
		return fmt.Sprint(int64(pattern<<shift) >> shift)
	}
	return fmt.Sprint(pattern)
}

// atomicBuiltinSurface is every atomic builtin, by operation, found by
// asking the semantic descriptor for each operation at each order rather
// than by repeating its list.
type atomicBuiltinSurface struct {
	loads, stores, fetchAdds, exchanges, compareExchanges, fences []string
	fetchSubs, fetchAnds, fetchOrs, fetchXors                     []string
}

func atomicBuiltins(t *testing.T) atomicBuiltinSurface {
	t.Helper()
	orders := []string{"relaxed", "acquire", "release", "acq_rel", "seq_cst"}
	var surface atomicBuiltinSurface
	add := func(name string) {
		spec, isBuiltin := semir.LookupAtomicBuiltin(name)
		if !isBuiltin {
			return
		}
		switch spec.Kind {
		case semir.AtomicBuiltinLoad:
			surface.loads = append(surface.loads, name)
		case semir.AtomicBuiltinStore:
			surface.stores = append(surface.stores, name)
		case semir.AtomicBuiltinFetchAdd:
			surface.fetchAdds = append(surface.fetchAdds, name)
		case semir.AtomicBuiltinExchange:
			surface.exchanges = append(surface.exchanges, name)
		case semir.AtomicBuiltinCompareExchange:
			surface.compareExchanges = append(surface.compareExchanges, name)
		case semir.AtomicBuiltinFence:
			surface.fences = append(surface.fences, name)
		case semir.AtomicBuiltinFetchSub:
			surface.fetchSubs = append(surface.fetchSubs, name)
		case semir.AtomicBuiltinFetchAnd:
			surface.fetchAnds = append(surface.fetchAnds, name)
		case semir.AtomicBuiltinFetchOr:
			surface.fetchOrs = append(surface.fetchOrs, name)
		case semir.AtomicBuiltinFetchXor:
			surface.fetchXors = append(surface.fetchXors, name)
		default:
			t.Fatalf("%s is an atomic builtin of a kind this table does not cover", name)
		}
	}
	for _, order := range orders {
		for _, operation := range []string{"load", "store", "fetch_add", "exchange", "fence", "fetch_sub", "fetch_and", "fetch_or", "fetch_xor"} {
			add("atomic_" + operation + "_" + order)
		}
		for _, failure := range orders {
			add("atomic_compare_exchange_" + order + "_" + failure)
		}
		// The fetch family is add, sub, and, or and xor (docs/spec/89-atomic.md
		// section 3). Another read-modify-write computes in the carrier
		// width too and belongs in this table.
		for _, operation := range []string{"fetch_nand", "fetch_min", "fetch_max", "add_fetch", "sub_fetch"} {
			if _, isBuiltin := semir.LookupAtomicBuiltin("atomic_" + operation + "_" + order); isBuiltin {
				t.Fatalf("atomic_%s_%s is a builtin: add its operation to atomicWidthProgram", operation, order)
			}
		}
	}
	// docs/spec/65-machine-memory.md sections 3 and 4 and
	// docs/spec/89-atomic.md section 3: 3 loads, 3 stores, 5 fetch-adds, 5
	// exchanges, 9 compare-exchanges, 4 fences, and 5 each of fetch-sub,
	// fetch-and, fetch-or and fetch-xor — the 49 of
	// Oak.MemoryOrderRefinement.catalogue_size.
	counts := []int{
		len(surface.loads), len(surface.stores), len(surface.fetchAdds), len(surface.exchanges), len(surface.compareExchanges), len(surface.fences),
		len(surface.fetchSubs), len(surface.fetchAnds), len(surface.fetchOrs), len(surface.fetchXors),
	}
	if fmt.Sprint(counts) != "[3 3 5 5 9 4 5 5 5 5]" {
		t.Fatalf("the atomic builtin surface is %v by operation, want [3 3 5 5 9 4 5 5 5 5]: %+v", counts, surface)
	}
	return surface
}

// atomicWidthProgram is one carrier's program and the description of each of
// its checks. Every check stores a start value, performs one operation and
// loads the cell, and holds what the operation returned and what the cell
// then holds to the value that N-bit arithmetic gives. main returns how many
// checks passed before the first that did not, which is the number of checks
// when the lane is right.
//
// The cells are every kind of atomic storage and path: a named local cell, a
// named global cell, an element of an array lent as a span, a field of a
// record in an array lent as a span, and an element of a global record's
// array. The operations rotate through every builtin spelling.
func atomicWidthProgram(carrier atomicWidthCarrier, surface atomicBuiltinSurface) (string, []string) {
	T := carrier.name
	half := uint64(1) << (carrier.bits - 1) // the signed minimum's pattern
	top := carrier.mask(^uint64(0))         // the unsigned maximum's pattern, and -1

	var body strings.Builder
	var checks []string
	uses := map[string]int{}
	next := func(names []string) string {
		name := names[uses[names[0]]%len(names)]
		uses[names[0]]++
		return name
	}
	// check emits one check: store start in the cell at place, perform the
	// operation, load the cell, and compare what the operation returned and
	// what the cell holds with the model's values.
	check := func(place, what string, start uint64, operation string, returned, held uint64) {
		k := len(checks) + 1
		fmt.Fprintf(&body, "  %s(%s, %s)\n", next(surface.stores), place, carrier.literal(start))
		fmt.Fprintf(&body, "  r%d: %s = %s\n", k, T, operation)
		fmt.Fprintf(&body, "  h%d: %s = %s(%s)\n", k, T, next(surface.loads), place)
		fmt.Fprintf(&body, "  passed = tally(passed, u32(%d), r%d == %s && h%d == %s)\n", k, k, carrier.literal(returned), k, carrier.literal(held))
		checks = append(checks, fmt.Sprintf("%s on %s holding %s: want %s returned and %s held", what, place, carrier.value(start), carrier.value(returned), carrier.value(held)))
	}

	for _, place := range []string{"local_cell", "global_cell", "cells[1]", "recs[1].hits", "global_rec.lanes[1]"} {
		// Fetch-add at and across each wrap point: the unsigned maximum
		// (which is -1), the signed maximum, the signed minimum, zero.
		for _, c := range []struct{ start, delta uint64 }{
			{top - 1, 1},    // up to the unsigned maximum; -2 + 1
			{top, 1},        // across it to zero; -1 + 1
			{half - 2, 1},   // up to the signed maximum
			{half - 1, 1},   // across it to the signed minimum
			{half + 1, top}, // down to the signed minimum: + -1
			{half, top},     // across it to the signed maximum
			{0, top},        // zero + -1; zero + the unsigned maximum
			{16, top - 7},   // the reported case: 16 + (2^N - 8) is 8
			{half, half},    // the signed minimum twice; 2^(N-1) twice
			{top, top},      // -1 + -1; the unsigned maximum twice
		} {
			name := next(surface.fetchAdds)
			check(place, fmt.Sprintf("%s adding %s", name, carrier.value(c.delta)), c.start,
				fmt.Sprintf("%s(%s, %s)", name, place, carrier.literal(c.delta)), c.start, c.start+c.delta)
		}
		// Fetch-sub at and across the same wrap points, from the other
		// side.
		for _, c := range []struct{ start, delta uint64 }{
			{0, 1},          // across zero to the unsigned maximum; 0 - 1
			{half, 1},       // across the signed minimum to the signed maximum
			{half - 1, top}, // across the signed maximum: - -1
			{top, top},      // the unsigned maximum less itself; -1 - -1
			{8, top - 7},    // 8 - (2^N - 8) is 16
			{half, half},    // the signed minimum less itself
		} {
			name := next(surface.fetchSubs)
			check(place, fmt.Sprintf("%s subtracting %s", name, carrier.value(c.delta)), c.start,
				fmt.Sprintf("%s(%s, %s)", name, place, carrier.literal(c.delta)), c.start, c.start-c.delta)
		}
		// The bitwise fetches over the sign bit and the bits beside it: a
		// lane that widened the cell or the operand by the wrong sign, or
		// kept bits above the carrier, differs here.
		alternating := carrier.mask(0x5555555555555555)
		for _, c := range []struct{ start, operand uint64 }{
			{top, half}, {half | 1, top - 1}, {alternating, half | alternating>>1},
		} {
			name := next(surface.fetchAnds)
			check(place, fmt.Sprintf("%s with %s", name, carrier.value(c.operand)), c.start,
				fmt.Sprintf("%s(%s, %s)", name, place, carrier.literal(c.operand)), c.start, c.start&c.operand)
			name = next(surface.fetchOrs)
			check(place, fmt.Sprintf("%s with %s", name, carrier.value(c.operand)), c.start,
				fmt.Sprintf("%s(%s, %s)", name, place, carrier.literal(c.operand)), c.start, c.start|c.operand)
			name = next(surface.fetchXors)
			check(place, fmt.Sprintf("%s with %s", name, carrier.value(c.operand)), c.start,
				fmt.Sprintf("%s(%s, %s)", name, place, carrier.literal(c.operand)), c.start, c.start^c.operand)
		}
		for _, c := range []struct{ start, value uint64 }{
			{0, top}, {top, half}, {half, half - 1}, {half - 1, 0}, {1, top - 1},
		} {
			name := next(surface.exchanges)
			check(place, fmt.Sprintf("%s writing %s", name, carrier.value(c.value)), c.start,
				fmt.Sprintf("%s(%s, %s)", name, place, carrier.literal(c.value)), c.start, c.value)
		}
		// A compare-exchange that expects what the cell holds writes the
		// desired value; one that does not leaves the cell alone. Both
		// return the value observed.
		for _, c := range []struct{ start, expected, desired uint64 }{
			{top, top, 0}, {0, 0, half}, {half, half, half - 1}, {half - 1, half - 1, top}, {1, 1, top - 1},
			{top, top - 1, 0}, {0, top, 1}, {half, half - 1, top}, {half - 1, half, 0},
		} {
			name := next(surface.compareExchanges)
			held := c.start
			if c.expected == c.start {
				held = c.desired
			}
			check(place, fmt.Sprintf("%s expecting %s, desiring %s", name, carrier.value(c.expected), carrier.value(c.desired)), c.start,
				fmt.Sprintf("%s(%s, %s, %s)", name, place, carrier.literal(c.expected), carrier.literal(c.desired)), c.start, held)
		}
	}

	// The reported shape: the delta is itself a wrapped value of the
	// carrier, the operations are in functions that borrow the storage as a
	// span, and the loaded value is used before anything narrows it.
	for _, c := range []struct{ storage, drop, units string }{
		{"reported_cells", "drop", "units"},
		{"reported_recs", "drop_field", "units_field"},
	} {
		k := len(checks) + 1
		place := c.storage + "[0]"
		if c.storage == "reported_recs" {
			place += ".hits"
		}
		fmt.Fprintf(&body, "  %s(%s, %s)\n", next(surface.stores), place, carrier.literal(16))
		fmt.Fprintf(&body, "  r%d: %s = %s(span(&%s))\n", k, T, c.drop, c.storage)
		fmt.Fprintf(&body, "  h%d: %s = %s(span(&%s))\n", k, T, c.units, c.storage)
		fmt.Fprintf(&body, "  passed = tally(passed, u32(%d), r%d == %s && h%d == %s)\n", k, k, carrier.literal(16), k, carrier.literal(1))
		checks = append(checks, fmt.Sprintf("%s(span(&%s)) on a cell holding 16, then %s: want 16 returned and one unit of 8 left", c.drop, c.storage, c.units))
	}

	// The fetch family in functions that borrow the storage as a span: the
	// shape the native lane lowers (docs/spec/65-machine-memory.md section
	// 7a), so its exclusive loops are held to the same N-bit arithmetic.
	alternating := carrier.mask(0x5555555555555555)
	var borrowed strings.Builder
	for _, family := range []struct {
		operation string
		model     func(start, operand uint64) uint64
		cases     [][2]uint64
	}{
		{"add", func(a, b uint64) uint64 { return a + b }, [][2]uint64{{top, 1}, {half - 1, 1}}},
		{"sub", func(a, b uint64) uint64 { return a - b }, [][2]uint64{{0, 1}, {half, 1}}},
		{"and", func(a, b uint64) uint64 { return a & b }, [][2]uint64{{top, half}, {alternating, half | alternating>>1}}},
		{"or", func(a, b uint64) uint64 { return a | b }, [][2]uint64{{half - 1, half}, {alternating, alternating >> 1}}},
		{"xor", func(a, b uint64) uint64 { return a ^ b }, [][2]uint64{{top, half}, {half, top}}},
	} {
		for _, form := range []struct{ suffix, param, cell, storage, place, order string }{
			{"", "cells: [*]Atomic[" + T + "]", "cells[0]", "reported_cells", "reported_cells[0]", "relaxed"},
			{"_field", "recs: [*]Rec", "recs[0].hits", "reported_recs", "reported_recs[0].hits", "seq_cst"},
		} {
			fn := "borrowed_" + family.operation + form.suffix
			fmt.Fprintf(&borrowed, "%s: (%s, operand: %s): %s {\n  atomic_fetch_%s_%s(%s, operand)\n}\n\n", fn, form.param, T, T, family.operation, form.order, form.cell)
			// Rec holds an array of cells, which keeps a [*]Rec parameter
			// out of the native subset: its functions stay with C.
			borrowedFunctions[fn] = form.suffix == ""
			for _, c := range family.cases {
				check(form.place, fmt.Sprintf("%s with %s", fn, carrier.value(c[1])), c[0],
					fmt.Sprintf("%s(span(&%s), %s)", fn, form.storage, carrier.literal(c[1])), c[0], family.model(c[0], c[1]))
			}
		}
	}

	var fences strings.Builder
	for _, fence := range surface.fences {
		fmt.Fprintf(&fences, "  %s()\n", fence)
	}
	// The report counted units with a shift; `>>` takes unsigned operands
	// only, so a signed carrier divides.
	units := ">> " + T + "(3)"
	if carrier.signed() {
		units = "/ EIGHT"
	}
	program := fmt.Sprintf(`
EIGHT: %[1]s = 8

Rec: type = struct {
  pad: u32
  hits: Atomic[%[1]s]
  lanes: [2]Atomic[%[1]s]
}

global_cell: Atomic[%[1]s]
global_rec: Rec

tally: (passed: u32, k: u32, ok: Bool): u32 = (passed + u32(1) == k && ok) ? k | passed

drop: (cells: [*]Atomic[%[1]s]): %[1]s {
  atomic_fetch_add_relaxed(cells[0], %[1]s(0) - EIGHT)
}

units: (cells: [*]Atomic[%[1]s]): %[1]s {
  atomic_load_relaxed(cells[0]) %[4]s
}

drop_field: (recs: [*]Rec): %[1]s {
  atomic_fetch_add_relaxed(recs[0].hits, %[1]s(0) - EIGHT)
}

units_field: (recs: [*]Rec): %[1]s {
  atomic_load_relaxed(recs[0].hits) %[4]s
}

%[5]smain: (): i32 {
  local_cell: Atomic[%[1]s]
  lent_cells: [2]Atomic[%[1]s]
  cells: [*]Atomic[%[1]s] = span(&lent_cells)
  lent_recs: [2]Rec
  recs: [*]Rec = span(&lent_recs)
  reported_cells: [1]Atomic[%[1]s]
  reported_recs: [1]Rec
  passed: u32 = 0
%[2]s%[3]s  i32_bits_u32(passed)
}
`, T, fences.String(), body.String(), units, borrowed.String())
	return program, checks
}

// borrowedFunctions are the span-borrowing fetch functions of
// atomicWidthProgram; true marks one the native lane must lower itself.
var borrowedFunctions = map[string]bool{}

// Every carrier, every atomic builtin, every kind of atomic storage: the
// compiled C, the interpreter, and on an AArch64 host the native lane (which
// lowers the span-borrowing functions) pass every check of the carrier's
// program.
func TestDifferentialAtomicCarrierWidth(t *testing.T) {
	surface := atomicBuiltins(t)
	for _, carrier := range atomicWidthCarriers {
		t.Run(carrier.name, func(t *testing.T) {
			src, checks := atomicWidthProgram(carrier, surface)
			if len(checks) > 255 {
				t.Fatalf("%d checks do not fit the exit status", len(checks))
			}
			report := func(lane string, passed int64) {
				t.Helper()
				if passed == int64(len(checks)) {
					return
				}
				if passed < 0 || passed > int64(len(checks)) {
					t.Errorf("%s: main returned %d, want %d (every check passed)", lane, passed, len(checks))
					return
				}
				t.Errorf("%s: check %d of %d failed: %s", lane, passed+1, len(checks), checks[passed])
			}
			_, compiled, abnormal := buildAndRunOutput(t, "atomic_width_"+carrier.name, src)
			if abnormal {
				t.Fatalf("the compiled program trapped")
			}
			report("compiled C", int64(compiled))
			report("interpreter", interpretChecked(t, src))
			if runtime.GOARCH != "arm64" {
				return
			}
			var infos []string
			comp := New().WithSource("atomic_width.oak", src).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					infos = append(infos, d.Message)
				}
			})
			_, native, abnormal := buildAndRunFrom(t, "atomic_width_native_"+carrier.name, comp)
			joined := strings.Join(infos, "\n")
			if abnormal {
				t.Fatalf("the natively lowered program trapped\n%s", joined)
			}
			report("native", int64(native))
			for fn, native := range borrowedFunctions {
				if native && !strings.Contains(joined, "asm unit "+fn+":") {
					t.Errorf("%s must lower natively; diagnostics:\n%s", fn, joined)
				}
			}
		})
	}
}

// The carrier table is held to the type checker's own list
// (typechecker.IsAtomicCarrier), so a carrier added there fails here until
// the table runs it. The checker folds the surface aliases onto their
// carriers and so also admits `Atomic[byte]` and `Atomic[rune]` (and a
// refinement of a carrier, as its base); no lane runs a cell declared that
// way yet — the C backend and the interpreter both read the carrier by its
// own spelling (semir.AtomicCarrierAllowed) — so those spellings have no
// compiled result to hold the interpreter to and are not rows of the table.
// They become rows when a lane reads them.
func TestAtomicWidthTableCoversEveryCarrier(t *testing.T) {
	inTable := map[string]bool{}
	for _, carrier := range atomicWidthCarriers {
		inTable[carrier.name] = true
		if !typechecker.IsAtomicCarrier(&typechecker.PrimitiveType{Name: carrier.name}) {
			t.Errorf("the type checker does not admit Atomic[%s], a row of the carrier table", carrier.name)
		}
		if bits := typechecker.PrimitiveBits(carrier.name); uint(bits) != carrier.bits {
			t.Errorf("%s is %d bits wide, the carrier table says %d", carrier.name, bits, carrier.bits)
		}
	}
	aliases := map[string]bool{"byte": true, "rune": true}
	for _, name := range []string{
		"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128",
		"int", "uint", "ptr", "uptr", "byte", "rune",
		"f16", "bf16", "f32", "f64", "f8e4m3", "f8e5m2",
	} {
		if typechecker.IsAtomicCarrier(&typechecker.PrimitiveType{Name: name}) && !inTable[name] && !aliases[name] {
			t.Errorf("the type checker admits Atomic[%s], which the carrier table does not run", name)
		}
		if semir.AtomicCarrierAllowed(name) != inTable[name] {
			t.Errorf("the lanes read Atomic[%s] as a cell: %v; a row of the carrier table: %v", name, semir.AtomicCarrierAllowed(name), inTable[name])
		}
	}
}

// A ticket claim on a ring is a fetch-add on its position counter
// (stdlib/rings.oak, mpsc_claim), and positions are u32 values that wrap:
// three tickets claimed from position 2^32 - 1 are the positions 2^32 - 1,
// 0 and 1. The interpreter's counter is a u32 cell, so it hands out the
// positions the compiled ring hands out, and items published at them leave
// the ring in claim order across the wrap. Without a carrier the second
// ticket was 2^32, a position the ring never publishes at.
const ringTicketWrapProgram = `package main

import("rings")

unwrap_or[T]: (item: Option[T], fallback: T): T = item ?
  | .Some(value) => value
  | .None => fallback

main: (): i32 {
  state: [1]rings.MpscCursor
  cells: [4]rings.SeqCell
  data: [4]u32
  cursor: [*]rings.MpscCursor = span(&state)
  seqs: [*]rings.SeqCell = span(&cells)
  storage: [*]u32 = span(&data)
  rings.mpsc_init(cursor, seqs)
  // Place the ring at position 2^32 - 1: every slot enqueue-ready for its
  // position in [base, base + 4), the state that many pushes and pops leave.
  base: u32 = 4294967295
  k: u32 = 0
  while k < u32(4) {
    atomic_store_relaxed(seqs[(base + k) & u32(3)].seq, base + k)
    k = k + u32(1)
  }
  atomic_store_relaxed(cursor[0].tail, base)
  cursor[0].head = base
  first: u32 = rings.mpsc_claim(cursor)
  second: u32 = rings.mpsc_claim(cursor)
  third: u32 = rings.mpsc_claim(cursor)
  assert(first == base && second == u32(0) && third == u32(1))
  assert(atomic_load_relaxed(cursor[0].tail) == u32(2))
  assert(rings.mpsc_publish[u32](seqs, storage, third, u32(12)))
  assert(rings.mpsc_publish[u32](seqs, storage, second, u32(20)))
  assert(rings.mpsc_publish[u32](seqs, storage, first, u32(10)))
  a: u32 = unwrap_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(0))
  b: u32 = unwrap_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(0))
  c: u32 = unwrap_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(0))
  assert(a == u32(10) && b == u32(20) && c == u32(12))
  assert(unwrap_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(7)) == u32(7))
  i32_bits_u32(a + b + c)
}
`

func TestDifferentialRingTicketClaimsWrap(t *testing.T) {
	root := ringsModule(t, ringTicketWrapProgram)
	if exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || exit != 42 {
		t.Errorf("compiled: exit %d abnormal %v, want 42", exit, abnormal)
	}
	if got := interpretModule(t, root); got != 42 {
		t.Errorf("interpreter: %d, want 42", got)
	}
}

// Atomic storage of no elements is declared and left alone in both
// realizations: an array of no records that hold cells, of no cells, of no
// arrays of cells and of no instances of a generic record, beside an array
// that has elements. The interpreter once indexed the first element of an
// array of records unconditionally and stopped with an index out of range
// (`recs: [0]Rec`). A record with a zero-length array field and an array
// whose inner dimension is zero are not here: the C compiler rejects the C
// emitted for them, so there is no compiled result to compare with.
func TestDifferentialZeroLengthAtomicStorage(t *testing.T) {
	src := `
Rec: type = struct {
  pad: u32
  hits: Atomic[u8]
}

Box[T]: type = struct {
  item: T
  hits: Atomic[u8]
}

main: (): i32 {
  recs: [0]Rec
  cells: [0]Atomic[u8]
  grid: [0][2]Atomic[u8]
  boxes: [0]Box[u32]
  kept: [2]Rec
  atomic_store_relaxed(kept[1].hits, u8(38))
  empty: Bool = len(span(&recs)) == u32(0) && len(span(&cells)) == u32(0) && len(span(&grid)) == u32(0) && len(span(&boxes)) == u32(0)
  empty ? i32(atomic_load_relaxed(kept[1].hits)) + i32_bits_u32(len(span(&kept))) + 2 | 7
}
`
	if code, abnormal := buildAndRun(t, "zero_length_atomic_storage", src); abnormal || code != 42 {
		t.Errorf("compiled: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if got := interpretChecked(t, src); got != 42 {
		t.Errorf("interpreter: %d, want 42", got)
	}
}
