package borrowchecker

import (
	"fmt"
	"maps"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/semir"
)

// An atomic operation accesses the cell its first operand names and no
// other storage (docs/spec/65-machine-memory.md section 1). Reached through
// a span the caller lent, the cell is the caller's loan and no global
// access of the callee. Named through a global owner, it is an access of
// that owner and is held to the loans the callers keep
// (docs/spec/50-borrowing.md section 2).

// checkAtomicFixture borrow-checks a fixture that must parse and typecheck.
func checkAtomicFixture(t *testing.T, source string) *BorrowChecker {
	t.Helper()
	bc, program, tc := setupBorrowCheckerForTest(source)
	if program == nil {
		t.Fatalf("fixture must parse:\n%s", source)
	}
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("fixture must typecheck: %v\n%s", errs, source)
	}
	bc.CheckProgram(program, tc.Env())
	return bc
}

// expectBorrowCode requires a clean check when want is empty. Otherwise it
// requires at least one diagnostic and that every diagnostic carries want.
func expectBorrowCode(t *testing.T, bc *BorrowChecker, want diagnostic.Code) {
	t.Helper()
	diagnostics := bc.Diagnostics()
	if want == "" {
		if len(diagnostics) != 0 {
			t.Fatalf("want the program accepted, got:\n%s", diagText(bc))
		}
		return
	}
	if len(diagnostics) == 0 {
		t.Fatalf("want %s, but the program was accepted", want)
	}
	for _, d := range diagnostics {
		if d.Code != string(want) {
			t.Fatalf("want only %s, got:\n%s", want, diagText(bc))
		}
	}
}

func TestAtomicGlobalEffects(t *testing.T) {
	const (
		cells = "cells: [4]Atomic[u32]\n"
		bump  = "bump: (c: [*]Atomic[u32]): u32 { atomic_fetch_add_relaxed(c[0], u32(1)) }\n"
		// A record whose cell and plain array are one owner: a view can
		// cover the array, never the cell.
		slot = "Slot: type = struct { seq: Atomic[u32], pad: [4]u8 }\nslot: Slot\n"
	)
	for _, fixture := range []struct {
		name   string
		source string
		want   diagnostic.Code
	}{
		// The caller holds a writable span of a global owner and the callee
		// names that owner: rejected, whatever the operation.
		{"callee names the global under the caller's span", cells + `poke: (): u32 { atomic_fetch_add_relaxed(cells[0], u32(1)) }
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  poke()
}`, CodeOwnerUsedDuringSpan},
		{"callee loads the named global under the caller's span", cells + `peek: (): u32 { atomic_load_acquire(cells[0]) }
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  peek()
}`, CodeOwnerUsedDuringSpan},
		{"one more call level", cells + `poke: (): u32 { atomic_fetch_add_relaxed(cells[0], u32(1)) }
relay: (): u32 { poke() }
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  relay()
}`, CodeOwnerUsedDuringSpan},
		{"operation in a loop", cells + `fill: (n: u32): () {
  i: u32 = 0
  while i < n {
    atomic_store_relaxed(cells[i], i)
    i = i + 1
  }
}
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  fill(u32(4))
  u32(0)
}`, CodeOwnerUsedDuringSpan},
		{"operation in a branch", cells + `flip: (on: Bool): () {
  on ? { atomic_store_relaxed(cells[0], u32(1)) } | { atomic_store_relaxed(cells[1], u32(0)) }
}
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  flip(true)
  u32(0)
}`, CodeOwnerUsedDuringSpan},
		{"operation in an unsafe block", cells + `poke: (): () {
  unsafe {
    atomic_store_seq_cst(cells[0], u32(1))
  }
}
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  poke()
  u32(0)
}`, CodeOwnerUsedDuringSpan},
		{"recursion cycle", cells + `ping: (n: u32): u32 { n == u32(0) ? { atomic_load_relaxed(cells[0]) } | { pong(n - u32(1)) } }
pong: (n: u32): u32 { n == u32(0) ? { u32(0) } | { ping(n - u32(1)) } }
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  pong(u32(3))
}`, CodeOwnerUsedDuringSpan},
		{"callee uses the lent span and names the global", cells + `both: (c: [*]Atomic[u32]): u32 { atomic_load_relaxed(c[0]) + atomic_load_relaxed(cells[0]) }
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  both(c)
}`, CodeOwnerUsedDuringSpan},
		{"index operand reads the global through a call", cells + `pick: (): u32 { atomic_load_relaxed(cells[0]) & u32(1) }
via: (c: [*]Atomic[u32]): u32 { atomic_fetch_add_relaxed(c[pick()], u32(1)) }
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  via(c)
}`, CodeOwnerUsedDuringSpan},
		{"value operand reads the global through a call", cells + `pick: (): u32 { atomic_load_relaxed(cells[0]) & u32(1) }
via: (c: [*]Atomic[u32]): u32 { atomic_fetch_add_relaxed(c[0], pick()) }
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  via(c)
}`, CodeOwnerUsedDuringSpan},
		{"cell field of a global record under a span of its array", `Queue: type = struct { head: Atomic[u32], slots: [4]Atomic[u32] }
q: Queue
advance: (): u32 { atomic_fetch_add_relaxed(q.head, u32(1)) }
f: (): u32 {
  s: [*]Atomic[u32] = span(&q.slots)
  advance()
}`, CodeOwnerUsedDuringSpan},
		{"cell in a record of a global array under a span of the array", `Node: type = struct { next: Atomic[u32], value: u32 }
nodes: [4]Node
relink: (i: u32): u32 { atomic_exchange_acq_rel(nodes[i & u32(3)].next, u32(0)) }
f: (): u32 {
  ns: [*]Node = span(&nodes)
  relink(u32(1))
}`, CodeOwnerUsedDuringSpan},
		{"same function names the owner under its own span", cells + `f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  atomic_store_relaxed(cells[0], u32(1))
  u32(0)
}`, CodeOwnerUsedDuringSpan},
		// A callee the checker cannot see into keeps the conservative
		// summary: only the atomic builtins became precise.
		{"indirect call stays conservative", cells + bump + `f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  g: ([*]Atomic[u32]) -> u32 = bump
  g(c)
}`, CodeOwnerUsedDuringSpan},

		// The caller holds a read-only view of a global owner: a storing
		// operation on that owner is a write of it.
		{"callee stores to the named owner under a view", slot + `stamp: (): () { atomic_store_relaxed(slot.seq, u32(1)) }
f: (): u8 {
  v: []u8 = view(&slot.pad)
  stamp()
  v[0]
}`, CodeOwnerWrittenDuringView},
		{"same function stores to the named owner under a view", slot + `f: (): u8 {
  v: []u8 = view(&slot.pad)
  atomic_store_relaxed(slot.seq, u32(1))
  v[0]
}`, CodeOwnerWrittenDuringView},
		// The type checker resolves the builtin before a program function of
		// the same name, so that function's summary does not stand in for it.
		{"program function spelled like the builtin does not hide the store", slot + `atomic_store_relaxed: (x: u32, y: u32): () { }
stamp: (): () { atomic_store_relaxed(slot.seq, u32(1)) }
f: (): u8 {
  v: []u8 = view(&slot.pad)
  stamp()
  v[0]
}`, CodeOwnerWrittenDuringView},

		// The cell is reached through the span the caller lent.
		{"span of global cells lent to the callee", cells + bump + `f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  bump(c)
}`, ""},
		{"lent span, one more call level", cells + bump + `twice: (c: [*]Atomic[u32]): u32 {
  first: u32 = bump(c)
  bump(c) + first
}
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  twice(c)
}`, ""},
		{"lent span, operation in a loop and a branch", cells + `fill: (c: [*]Atomic[u32], n: u32): () {
  i: u32 = 0
  while i < n {
    i & u32(1) == u32(0) ? { atomic_store_relaxed(c[i], i + u32(10)) } | { atomic_store_seq_cst(c[i], i) }
    i = i + 1
  }
}
f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  fill(c, len(c))
  u32(0)
}`, ""},
		{"lent span, compare-exchange", cells + `claim: (c: [*]Atomic[u32], seen: u32): Bool {
  atomic_compare_exchange_acq_rel_relaxed(c[0], seen, seen + u32(1)) == seen
}
f: (): Bool {
  c: [*]Atomic[u32] = span(&cells)
  claim(c, u32(0))
}`, ""},
		{"cell in a record of a global array", `Node: type = struct { next: Atomic[u32], value: u32 }
nodes: [4]Node
link: (ns: [*]Node, i: u32, to: u32): u32 {
  ns[i].value = to
  atomic_exchange_acq_rel(ns[i].next, to)
}
f: (): u32 {
  ns: [*]Node = span(&nodes)
  link(ns, u32(1), u32(2))
}`, ""},
		{"cell array field of a global record", `Queue: type = struct { head: Atomic[u32], slots: [4]Atomic[u32] }
q: Queue
put: (s: [*]Atomic[u32], i: u32, v: u32): () { atomic_store_release(s[i], v) }
f: (): u32 {
  s: [*]Atomic[u32] = span(&q.slots)
  put(s, u32(2), u32(42))
  u32(0)
}`, ""},
		{"same function reaches the cell through its span", cells + `f: (): u32 {
  c: [*]Atomic[u32] = span(&cells)
  atomic_store_relaxed(c[0], u32(41))
  atomic_fetch_add_relaxed(c[0], u32(1))
}`, ""},

		// The operation names storage the caller's loan does not cover.
		{"global scalar cell beside a lent global array", `counter: Atomic[u32]
data: [4]u32
tick: (): u32 { atomic_fetch_add_relaxed(counter, u32(1)) }
f: (): u32 {
  s: [*]u32 = span(&data)
  s[0] = tick()
  s[0]
}`, ""},
		{"cells of another global owner", `flags: [2]Atomic[u32]
data: [4]u32
raise: (i: u32): () { atomic_store_release(flags[i & u32(1)], u32(1)) }
f: (): u32 {
  s: [*]u32 = span(&data)
  raise(u32(1))
  s[0]
}`, ""},
		{"fence beside a lent global array", `data: [4]u32
publish: (): () { atomic_fence_seq_cst() }
f: (): u32 {
  s: [*]u32 = span(&data)
  publish()
  s[0]
}`, ""},

		// A load reads: it coexists with read-only views of its owner.
		{"callee loads the named owner under a view", slot + `seen: (): u32 { atomic_load_acquire(slot.seq) }
f: (): u32 {
  v: []u8 = view(&slot.pad)
  seen() + u32(v[0])
}`, ""},
		{"same function loads the named owner under a view", slot + `f: (): u32 {
  v: []u8 = view(&slot.pad)
  atomic_load_acquire(slot.seq) + u32(v[0])
}`, ""},
	} {
		t.Run(fixture.name, func(t *testing.T) {
			expectBorrowCode(t, checkAtomicFixture(t, fixture.source), fixture.want)
		})
	}
}

// The summary depends on the walk reaching the operation wherever an
// expression may stand.
func TestAtomicNamedOwnerInEveryPosition(t *testing.T) {
	const (
		decl = `cells: [4]Atomic[u32]
plain: [4]u32
Pair: type = struct { a: u32, b: u32 }
twice: (x: u32): u32 { x + x }
`
		load = "atomic_load_relaxed(cells[0])"
	)
	for name, body := range map[string]string{
		"declaration":     "x: u32 = " + load + "\nx",
		"assignment":      "x: u32 = 0\nx = " + load + "\nx",
		"loop condition":  "n: u32 = 0\nwhile " + load + " > n { n = n + 1 }\nn",
		"scrutinee":       load + " == u32(0) ? { u32(1) } | { u32(2) }",
		"match arm":       "plain[0] == u32(0) ? { u32(1) } | { " + load + " }",
		"call argument":   "twice(" + load + ")",
		"infix operand":   "u32(1) + " + load,
		"prefix operand":  "!(" + load + " == u32(0)) ? { u32(1) } | { u32(2) }",
		"element index":   "plain[" + load + " & u32(3)]",
		"store index":     "plain[" + load + " & u32(3)] = u32(1)\nu32(0)",
		"store value":     "plain[0] = " + load + "\nu32(0)",
		"record field":    "p: Pair = Pair { a: " + load + ", b: u32(0) }\np.a",
		"array element":   "xs: [2]u32 = [2]u32{ " + load + ", u32(0) }\nxs[0]",
		"cell index":      "atomic_load_relaxed(cells[" + load + " & u32(3)])",
		"stored operand":  "atomic_exchange_relaxed(cells[1], " + load + ")",
		"nested function": "inner: (): u32 { " + load + " }\ninner()",
	} {
		t.Run(name, func(t *testing.T) {
			source := decl + "named: (): u32 {\n" + body + "\n}\nf: (): u32 {\nc: [*]Atomic[u32] = span(&cells)\nnamed()\n}"
			expectBorrowCode(t, checkAtomicFixture(t, source), CodeOwnerUsedDuringSpan)
		})
	}
}

// The classification fails closed: anything that is not exactly an atomic
// builtin applied to a storage path stays an unknown callee.
func TestAtomicCellAccessClassification(t *testing.T) {
	name := func(value string) *ast.Identifier { return &ast.Identifier{Value: value} }
	call := func(callee string, arguments ...ast.Expression) *ast.InvocationExpression {
		return &ast.InvocationExpression{Function: name(callee), Arguments: arguments}
	}
	element := &ast.IndexExpression{Left: name("cells"), Index: &ast.IntegerLiteral{Value: 0}}
	field := &ast.IndexExpression{Left: element, Index: name("next"), Dot: true}
	value := &ast.IntegerLiteral{Value: 1}
	method := call("atomic_load_relaxed", element)
	method.ResolvedMethod = "Cell::atomic_load_relaxed"
	member := &ast.InvocationExpression{
		Function:  &ast.IndexExpression{Left: name("lib"), Index: name("atomic_load_relaxed"), Dot: true},
		Arguments: []ast.Expression{element},
	}
	for _, c := range []struct {
		name   string
		call   *ast.InvocationExpression
		root   string
		write  bool
		atomic bool
	}{
		{"load of a named cell", call("atomic_load_seq_cst", name("counter")), "counter", false, true},
		{"load of an element", call("atomic_load_relaxed", element), "cells", false, true},
		{"store to an element", call("atomic_store_release", element, value), "cells", true, true},
		{"fetch-add on a field", call("atomic_fetch_add_acq_rel", field, value), "cells", true, true},
		{"exchange on a field", call("atomic_exchange_relaxed", field, value), "cells", true, true},
		{"fetch-sub on an element", call("atomic_fetch_sub_relaxed", element, value), "cells", true, true},
		{"fetch-and on a field", call("atomic_fetch_and_acquire", field, value), "cells", true, true},
		{"fetch-or on a named cell", call("atomic_fetch_or_release", name("counter"), value), "counter", true, true},
		{"fetch-xor on a field", call("atomic_fetch_xor_seq_cst", field, value), "cells", true, true},
		{"compare-exchange on an element", call("atomic_compare_exchange_seq_cst_relaxed", element, value, value), "cells", true, true},
		{"fence", call("atomic_fence_acquire"), "", false, true},
		{"missing operand", call("atomic_store_relaxed", element), "", false, false},
		{"extra operand", call("atomic_load_relaxed", element, value), "", false, false},
		{"fence with an operand", call("atomic_fence_acquire", element), "", false, false},
		{"operand that is no storage path", call("atomic_load_relaxed", call("pick")), "", false, false},
		{"path through a call", call("atomic_load_relaxed", &ast.IndexExpression{Left: call("pick"), Index: value}), "", false, false},
		{"illegal order", call("atomic_load_release", element), "", false, false},
		{"another builtin", call("len", element), "", false, false},
		{"program function", call("bump", element), "", false, false},
		{"resolved method", method, "", false, false},
		{"library member", member, "", false, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			root, write, atomic := atomicCellAccess(c.call)
			if root != c.root || write != c.write || atomic != c.atomic {
				t.Fatalf("got root %q write %v atomic %v, want root %q write %v atomic %v", root, write, atomic, c.root, c.write, c.atomic)
			}
		})
	}
}

// atomicBuiltinCalls spells one call of every atomic builtin, on cell where
// the builtin takes one. The names are found by offering each operation at
// each order to the source surface (semir.LookupAtomicBuiltin), so the test
// follows the table whose classification it guards.
func atomicBuiltinCalls(t *testing.T, cell string) map[string]string {
	t.Helper()
	orders := []string{"relaxed", "acquire", "release", "acq_rel", "seq_cst"}
	var candidates []string
	for _, order := range orders {
		for _, operation := range []string{"load", "store", "fetch_add", "exchange", "fence", "fetch_sub", "fetch_and", "fetch_or", "fetch_xor"} {
			candidates = append(candidates, "atomic_"+operation+"_"+order)
		}
		for _, failure := range orders {
			candidates = append(candidates, "atomic_compare_exchange_"+order+"_"+failure)
		}
	}
	calls := make(map[string]string)
	kinds := make(map[semir.AtomicBuiltinKind]int)
	for _, name := range candidates {
		spec, legal := semir.LookupAtomicBuiltin(name)
		if !legal {
			continue
		}
		kinds[spec.Kind]++
		switch spec.Kind {
		case semir.AtomicBuiltinLoad:
			calls[name] = fmt.Sprintf("%s(%s)", name, cell)
		case semir.AtomicBuiltinStore, semir.AtomicBuiltinFetchAdd, semir.AtomicBuiltinExchange,
			semir.AtomicBuiltinFetchSub, semir.AtomicBuiltinFetchAnd, semir.AtomicBuiltinFetchOr, semir.AtomicBuiltinFetchXor:
			calls[name] = fmt.Sprintf("%s(%s, u32(1))", name, cell)
		case semir.AtomicBuiltinCompareExchange:
			calls[name] = fmt.Sprintf("%s(%s, u32(0), u32(1))", name, cell)
		case semir.AtomicBuiltinFence:
			calls[name] = name + "()"
		default:
			t.Fatalf("%s has a kind this test does not spell: %d", name, spec.Kind)
		}
	}
	// The legal operation and order pairs of docs/spec/65-machine-memory.md
	// sections 2 and 3 and of the fetch family (docs/spec/89-atomic.md
	// section 3).
	want := map[semir.AtomicBuiltinKind]int{
		semir.AtomicBuiltinLoad:            3,
		semir.AtomicBuiltinStore:           3,
		semir.AtomicBuiltinFetchAdd:        5,
		semir.AtomicBuiltinExchange:        5,
		semir.AtomicBuiltinCompareExchange: 9,
		semir.AtomicBuiltinFence:           4,
		semir.AtomicBuiltinFetchSub:        5,
		semir.AtomicBuiltinFetchAnd:        5,
		semir.AtomicBuiltinFetchOr:         5,
		semir.AtomicBuiltinFetchXor:        5,
	}
	if !maps.Equal(kinds, want) {
		t.Fatalf("atomic builtins by kind: got %v, want %v", kinds, want)
	}
	return calls
}

// Every atomic builtin, where the cell is named through a global owner and
// where it is reached through a lent span, in a callee and in the function
// that holds the loan. A fence names no cell; a load reads its owner; every
// other operation may store to it.
func TestAtomicBuiltinsAccessTheNamedCell(t *testing.T) {
	const decl = "Slot: type = struct { seq: Atomic[u32], pad: [4]u8 }\nslot: Slot\nslots: [2]Slot\n"
	named := atomicBuiltinCalls(t, "slot.seq")
	lent := atomicBuiltinCalls(t, "ss[1].seq")
	for name, call := range named {
		spec, _ := semir.LookupAtomicBuiltin(name)
		result, bind := "()", ""
		if spec.ReturnsValue() {
			result, bind = "u32", "x: u32 = "
		}
		underSpan, underView := CodeOwnerUsedDuringSpan, CodeOwnerWrittenDuringView
		switch spec.Kind {
		case semir.AtomicBuiltinFence:
			underSpan, underView = "", ""
		case semir.AtomicBuiltinLoad:
			underView = ""
		}
		callees := decl +
			fmt.Sprintf("named: (): %s { %s }\n", result, call) +
			fmt.Sprintf("through: (ss: [*]Slot): %s { %s }\n", result, lent[name])
		for _, fixture := range []struct {
			name string
			body string
			want diagnostic.Code
		}{
			{"callee names the owner under a span", "s: [*]u8 = span(&slot.pad)\n" + bind + "named()\ns[0]", underSpan},
			{"callee names the owner under a view", "v: []u8 = view(&slot.pad)\n" + bind + "named()\nv[0]", underView},
			{"callee reaches the cell through the lent span", "ss: [*]Slot = span(&slots)\n" + bind + "through(ss)\nss[0].pad[0]", ""},
			{"same function names the owner under a span", "s: [*]u8 = span(&slot.pad)\n" + bind + call + "\ns[0]", underSpan},
			{"same function names the owner under a view", "v: []u8 = view(&slot.pad)\n" + bind + call + "\nv[0]", underView},
			{"same function reaches the cell through its span", "ss: [*]Slot = span(&slots)\n" + bind + lent[name] + "\nss[0].pad[0]", ""},
		} {
			t.Run(name+"/"+fixture.name, func(t *testing.T) {
				expectBorrowCode(t, checkAtomicFixture(t, callees+"f: (): u8 {\n"+fixture.body+"\n}"), fixture.want)
			})
		}
	}
}

// The summaries themselves: a function is charged with the owner its atomic
// operation names, at the strength of the operation, and with nothing for a
// cell it reaches through a parameter, a global scalar cell, or a fence.
func TestAtomicGlobalAccessSummaries(t *testing.T) {
	bc := checkAtomicFixture(t, `Slot: type = struct { seq: Atomic[u32], pad: [4]u8 }
slot: Slot
cells: [2]Atomic[u32]
counter: Atomic[u32]
through: (c: [*]Atomic[u32]): u32 { atomic_fetch_add_relaxed(c[0], u32(1)) }
peek: (): u32 { atomic_load_acquire(cells[0]) }
poke: (): () { atomic_store_release(cells[1], u32(1)) }
claim: (): u32 { atomic_compare_exchange_seq_cst_seq_cst(cells[0], u32(0), u32(1)) }
swap: (): u32 { atomic_exchange_relaxed(slot.seq, u32(1)) }
tick: (): u32 { atomic_fetch_add_relaxed(counter, u32(1)) }
barrier: (): () { atomic_fence_seq_cst() }
relay: (c: [*]Atomic[u32]): u32 { through(c) + peek() }
chain: (c: [*]Atomic[u32]): u32 {
  poke()
  relay(c) + swap()
}
`)
	for name, want := range map[string]map[string]bool{
		"through": {},
		"peek":    {"cells": false},
		"poke":    {"cells": true},
		"claim":   {"cells": true},
		"swap":    {"slot": true},
		"tick":    {},
		"barrier": {},
		"relay":   {"cells": false},
		"chain":   {"cells": true, "slot": true},
	} {
		got, summarized := bc.globalAccesses[name]
		if !summarized {
			t.Fatalf("%s has no summary", name)
		}
		if !maps.Equal(got, want) {
			t.Errorf("%s: got %v, want %v (false reads, true writes)", name, got, want)
		}
	}
	if len(bc.Diagnostics()) != 0 {
		t.Fatalf("no loan is live in the fixture, got:\n%s", diagText(bc))
	}
}
