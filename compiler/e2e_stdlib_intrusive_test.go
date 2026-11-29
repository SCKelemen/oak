package compiler

import (
	"fmt"
	"math/rand"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The intrusive package (stdlib/intrusive*.oak; stdlib/README.md,
// "Intrusive containers"). Every test here drives the compiled package with
// an operation trace generated in Go, has the Oak program run the
// container's validate function after every operation and print the
// container's state, and compares that output with an independent model
// written in this file (slices, sorted slices, maps). The Oak driver only
// interprets the trace; it holds no expectations of its own beyond the
// validate assertions and the unchanged-on-failure frame it measures.

const intrusiveNil = uint64(4294967295)

// Result codes the drivers print: a value below 2^32 is Ok(value), and
// 2^32 + n is the n-th Error constructor.
const (
	intrusiveErrOutOfBounds   = uint64(1)<<32 + 1
	intrusiveErrAlreadyLinked = uint64(1)<<32 + 2
	intrusiveErrNotLinked     = uint64(1)<<32 + 3
	intrusiveErrEmpty         = uint64(1)<<32 + 4
	intrusiveErrDuplicate     = uint64(1)<<32 + 5
	intrusiveErrFull          = uint64(1)<<32 + 6
)

const intrusiveTestPrelude = `package main

import("intrusive")

putchar: (ch: c.Int): c.Int = c.extern("putchar")

put: (v: u64): () {
  digits: [20]u8
  n: u32 = 0
  x: u64 = v
  x == u64(0) ? {
    digits[0] = u8(48)
    n = u32(1)
  }
  while x > u64(0) {
    digits[n] = u8_trunc_u32(u32_trunc_u64(u64(48) + x % u64(10)))
    x = x / u64(10)
    n = n + u32(1)
  }
  while n > u32(0) {
    n = n - u32(1)
    _ = putchar(c.Int(i32_bits_u32(u32(digits[n]))))
  }
  _ = putchar(c.Int(32))
}

nl: (): () {
  _ = putchar(c.Int(10))
}

err_code: (e: intrusive.Error): u64 = e ?
  | .OutOfBounds => u64(1)
  | .AlreadyLinked => u64(2)
  | .NotLinked => u64(3)
  | .Empty => u64(4)
  | .Duplicate => u64(5)
  | .Full => u64(6)

res: (r: Result[u32, intrusive.Error]): u64 = r ?
  | .Ok(v) => u64(v)
  | .Err(e) => u64(4294967296) + err_code(e)
`

// intrusiveArray renders a top-level constant array.
func intrusiveArray(name, typ string, values []uint64) string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s: [%d]%s = [%d]%s{", name, len(values), typ, len(values), typ)
	for i, v := range values {
		if i > 0 {
			b.WriteString(", ")
		}
		if i%16 == 0 {
			b.WriteString("\n  ")
		}
		b.WriteString(strconv.FormatUint(v, 10))
	}
	b.WriteString("\n}\n")
	return b.String()
}

// intrusiveRun compiles the program as a module importing the package,
// runs it, and returns its output as rows of numbers.
func intrusiveRun(t *testing.T, name, source string) [][]uint64 {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": source,
	})
	stdout, code, abnormal := buildAndRunFrom(t, name, New().WithPackageDir(root), "-O2")
	if abnormal || code != 0 {
		tail := stdout
		if len(tail) > 600 {
			tail = tail[len(tail)-600:]
		}
		t.Fatalf("%s exited (%d, abnormal=%v); output tail:\n%s", name, code, abnormal, tail)
	}
	var rows [][]uint64
	for _, line := range strings.Split(strings.TrimRight(stdout, "\n"), "\n") {
		var row []uint64
		for _, field := range strings.Fields(line) {
			v, err := strconv.ParseUint(field, 10, 64)
			if err != nil {
				t.Fatalf("%s printed %q", name, field)
			}
			row = append(row, v)
		}
		rows = append(rows, row)
	}
	return rows
}

// intrusiveInterpret runs a module's main through the interpreter and
// returns its result.
func intrusiveInterpret(t *testing.T, name, source string) int64 {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": source,
	})
	model, err := New().WithPackageDir(root).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if evalErr, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating %s: %s", name, evalErr.Message)
		}
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	if evalErr, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in %s main: %s", name, evalErr.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("interpreter returned %s", result.Inspect())
	}
	return integer.Value
}

// rowReader walks one printed row.
type rowReader struct {
	t    *testing.T
	row  []uint64
	at   int
	step int
}

func (r *rowReader) next() uint64 {
	r.t.Helper()
	if r.at >= len(r.row) {
		r.t.Fatalf("step %d: row too short: %v", r.step, r.row)
	}
	v := r.row[r.at]
	r.at++
	return v
}

func (r *rowReader) seq() []int {
	r.t.Helper()
	n := int(r.next())
	out := make([]int, n)
	for i := range out {
		out[i] = int(r.next())
	}
	return out
}

func (r *rowReader) end() {
	r.t.Helper()
	if r.at != len(r.row) {
		r.t.Fatalf("step %d: %d trailing values in row %v", r.step, len(r.row)-r.at, r.row)
	}
}

// ---------------------------------------------------------------------------
// Doubly linked lists.
// ---------------------------------------------------------------------------

const intrusiveListDriver = `
main: (): i32 {
  hooks: [NH]intrusive.Link
  snap: [NH]intrusive.Link
  links: [*]intrusive.Link = span(&hooks)
  intrusive.links_init(links)
  k: u32 = 0
  while k < u32(NOPS) {
    op: u32 = OPS[k]
    a: u32 = ARGA[k]
    b: u32 = ARGB[k]
    d: u32 = ARGC[k]
    j: u32 = 0
    while j < u32(NH) {
      snap[j] = links[j]
      j = j + u32(1)
    }
    r: u64 = 0
    op == u32(0) ? { intrusive.list_push_front(links, a, b) }
    op == u32(1) ? { intrusive.list_push_back(links, a, b) }
    op == u32(2) ? { intrusive.list_insert_before(links, a, b) }
    op == u32(3) ? { intrusive.list_insert_after(links, a, b) }
    op == u32(4) ? { intrusive.list_unlink(links, a) }
    op == u32(5) ? { r = u64(intrusive.list_pop_front(links, a)) }
    op == u32(6) ? { r = u64(intrusive.list_pop_back(links, a)) }
    op == u32(7) ? { intrusive.list_splice(links, a, b) }
    op == u32(8) ? { intrusive.list_splice_range(links, a, b, d) }
    op == u32(9) ? { intrusive.list_reverse(links, a) }
    op == u32(10) ? {
      intrusive.list_sort(links, view(&KEYS), a)
      assert(intrusive.list_is_sorted(links, view(&KEYS), a))
    }
    op == u32(11) ? {
      intrusive.list_sort(links, view(&KEYS), a)
      intrusive.list_sort(links, view(&KEYS), b)
      intrusive.list_merge(links, view(&KEYS), a, b)
      assert(intrusive.list_is_sorted(links, view(&KEYS), a))
    }
    op == u32(12) ? { r = res(intrusive.list_try_push_front(links, a, b)) }
    op == u32(13) ? { r = res(intrusive.list_try_push_back(links, a, b)) }
    op == u32(14) ? { r = res(intrusive.list_try_insert_before(links, a, b)) }
    op == u32(15) ? { r = res(intrusive.list_try_insert_after(links, a, b)) }
    op == u32(16) ? { r = res(intrusive.list_try_erase(links, a)) }
    op == u32(17) ? { r = res(intrusive.list_try_pop_front(links, a)) }
    op == u32(18) ? { r = res(intrusive.list_try_pop_back(links, a)) }
    op == u32(19) ? {
      intrusive.list_erase(links, a)
      intrusive.list_init(links, a)
    }
    changed: u64 = 0
    j = u32(0)
    while j < u32(NH) {
      links[j].next != snap[j].next || links[j].prev != snap[j].prev ? { changed = u64(1) }
      j = j + u32(1)
    }
    put(r)
    put(changed)
    s: u32 = u32(NE)
    while s < u32(NH) {
      assert(intrusive.list_validate(links, s))
      put(u64(intrusive.list_size(links, s)))
      i: u32 = intrusive.list_next(links, s)
      while i != s {
        put(u64(i))
        i = intrusive.list_next(links, i)
      }
      put(u64(intrusive.list_size(links, s)))
      i = intrusive.list_prev(links, s)
      while i != s {
        put(u64(i))
        i = intrusive.list_prev(links, i)
      }
      put(u64(intrusive.list_front(links, s)))
      put(u64(intrusive.list_back(links, s)))
      put(intrusive.list_is_empty(links, s) ? u64(1) | u64(0))
      s = s + u32(1)
    }
    mask: u64 = 0
    j = u32(0)
    while j < u32(NE) {
      intrusive.list_is_linked(links, j) ? { mask = mask | (u64(1) << u64(j)) }
      j = j + u32(1)
    }
    put(mask)
    nl()
    k = k + u32(1)
  }
  0
}
`

// listModel is the sequence model of the lists sharing one hook array:
// elements 0..ne-1, sentinels ne..ne+nl-1.
type listModel struct {
	ne, nl int
	lists  [][]int
	where  []int // list of each element, or -1
	keys   []uint64
}

func newListModel(ne, nl int, rng *rand.Rand) *listModel {
	m := &listModel{ne: ne, nl: nl, lists: make([][]int, nl), where: make([]int, ne), keys: make([]uint64, ne+nl)}
	for i := range m.where {
		m.where[i] = -1
	}
	for i := range m.keys {
		m.keys[i] = uint64(rng.Intn(7))
	}
	return m
}

func (m *listModel) unlinked(rng *rand.Rand) (int, bool) {
	var free []int
	for i, w := range m.where {
		if w < 0 {
			free = append(free, i)
		}
	}
	if len(free) == 0 {
		return 0, false
	}
	return free[rng.Intn(len(free))], true
}

func (m *listModel) linked(rng *rand.Rand) (int, bool) {
	var used []int
	for i, w := range m.where {
		if w >= 0 {
			used = append(used, i)
		}
	}
	if len(used) == 0 {
		return 0, false
	}
	return used[rng.Intn(len(used))], true
}

// position picks a hook an element can be inserted next to: a sentinel or
// a linked element, optionally avoiding one list.
func (m *listModel) position(rng *rand.Rand, avoid int) int {
	for {
		if rng.Intn(3) == 0 {
			l := rng.Intn(m.nl)
			if l != avoid {
				return m.ne + l
			}
			continue
		}
		i, ok := m.linked(rng)
		if !ok || m.where[i] == avoid {
			l := rng.Intn(m.nl)
			if l != avoid {
				return m.ne + l
			}
			continue
		}
		return i
	}
}

// locate returns the list and offset a position names: for a sentinel the
// offset is len(list) (insert-before semantics: the end).
func (m *listModel) locate(pos int) (int, int) {
	if pos >= m.ne {
		l := pos - m.ne
		return l, len(m.lists[l])
	}
	l := m.where[pos]
	return l, slices.Index(m.lists[l], pos)
}

func (m *listModel) insertBefore(pos, i int) {
	l, at := m.locate(pos)
	m.lists[l] = slices.Insert(m.lists[l], at, i)
	m.where[i] = l
}

func (m *listModel) insertAfter(pos, i int) {
	if pos >= m.ne {
		l := pos - m.ne
		m.lists[l] = slices.Insert(m.lists[l], 0, i)
		m.where[i] = l
		return
	}
	l, at := m.locate(pos)
	m.lists[l] = slices.Insert(m.lists[l], at+1, i)
	m.where[i] = l
}

func (m *listModel) remove(i int) {
	l := m.where[i]
	if l < 0 {
		return
	}
	at := slices.Index(m.lists[l], i)
	m.lists[l] = slices.Delete(m.lists[l], at, at+1)
	m.where[i] = -1
}

func (m *listModel) sortList(l int) {
	slices.SortStableFunc(m.lists[l], func(a, b int) int {
		switch {
		case m.keys[a] < m.keys[b]:
			return -1
		case m.keys[a] > m.keys[b]:
			return 1
		}
		return 0
	})
}

func TestE2EStdlibIntrusiveListTrace(t *testing.T) {
	skipInShort(t)
	const ne, nl, nops = 28, 3, 6000
	nh := ne + nl
	rng := rand.New(rand.NewSource(20261129))
	m := newListModel(ne, nl, rng)
	type expectation struct {
		op         int
		result     uint64
		checkRes   bool
		unchanged  bool
		lists      [][]int
		linkedMask uint64
	}
	var ops, argA, argB, argC []uint64
	var want []expectation
	emit := func(op int, a, b, c int, result uint64, checkRes, unchanged bool) {
		ops = append(ops, uint64(op))
		argA = append(argA, uint64(a))
		argB = append(argB, uint64(b))
		argC = append(argC, uint64(c))
		e := expectation{op: op, result: result, checkRes: checkRes, unchanged: unchanged}
		for _, l := range m.lists {
			e.lists = append(e.lists, slices.Clone(l))
		}
		for i, w := range m.where {
			if w >= 0 {
				e.linkedMask |= 1 << uint(i)
			}
		}
		want = append(want, e)
	}
	// tryIndex draws a hook index for a safe-mode call: mostly in range.
	tryIndex := func() int {
		if rng.Intn(8) == 0 {
			return nh + rng.Intn(5)
		}
		return rng.Intn(nh)
	}
	sentinelEmpty := func(i int) bool { return i >= ne && i < nh && len(m.lists[i-ne]) == 0 }
	isLinked := func(i int) bool {
		if i < ne {
			return m.where[i] >= 0
		}
		return len(m.lists[i-ne]) > 0
	}
	for len(ops) < nops {
		op := rng.Intn(20)
		switch op {
		case 0, 1:
			i, ok := m.unlinked(rng)
			if !ok {
				continue
			}
			l := rng.Intn(nl)
			if op == 0 {
				m.insertAfter(ne+l, i)
			} else {
				m.insertBefore(ne+l, i)
			}
			emit(op, ne+l, i, 0, 0, false, false)
		case 2, 3:
			i, ok := m.unlinked(rng)
			if !ok {
				continue
			}
			pos := m.position(rng, -1)
			if op == 2 {
				m.insertBefore(pos, i)
			} else {
				m.insertAfter(pos, i)
			}
			emit(op, pos, i, 0, 0, false, false)
		case 4:
			// list_unlink is total on initialized element hooks.
			i := rng.Intn(ne)
			was := m.where[i] >= 0
			m.remove(i)
			emit(op, i, 0, 0, 0, false, !was)
		case 5, 6:
			l := rng.Intn(nl)
			if len(m.lists[l]) == 0 {
				emit(op, ne+l, 0, 0, intrusiveNil, true, true)
				continue
			}
			i := m.lists[l][0]
			if op == 6 {
				i = m.lists[l][len(m.lists[l])-1]
			}
			m.remove(i)
			emit(op, ne+l, 0, 0, uint64(i), true, false)
		case 7:
			src := rng.Intn(nl)
			pos := m.position(rng, src)
			moved := slices.Clone(m.lists[src])
			m.lists[src] = nil
			l, at := m.locate(pos)
			m.lists[l] = slices.Insert(m.lists[l], at, moved...)
			for _, i := range moved {
				m.where[i] = l
			}
			emit(op, pos, ne+src, 0, 0, false, len(moved) == 0)
		case 8:
			src := rng.Intn(nl)
			if len(m.lists[src]) == 0 {
				continue
			}
			lo := rng.Intn(len(m.lists[src]))
			hi := lo + rng.Intn(len(m.lists[src])-lo)
			run := slices.Clone(m.lists[src][lo : hi+1])
			first, last := run[0], run[len(run)-1]
			pos := m.position(rng, -1)
			if slices.Contains(run, pos) {
				continue
			}
			m.lists[src] = slices.Delete(m.lists[src], lo, hi+1)
			l, at := m.locate(pos)
			m.lists[l] = slices.Insert(m.lists[l], at, run...)
			for _, i := range run {
				m.where[i] = l
			}
			emit(op, pos, first, last, 0, false, false)
		case 9:
			l := rng.Intn(nl)
			slices.Reverse(m.lists[l])
			emit(op, ne+l, 0, 0, 0, false, false)
		case 10:
			l := rng.Intn(nl)
			m.sortList(l)
			emit(op, ne+l, 0, 0, 0, false, false)
		case 11:
			dst := rng.Intn(nl)
			src := (dst + 1 + rng.Intn(nl-1)) % nl
			// Go's stable sort of dst ++ src is the stable merge that
			// takes from dst on ties.
			m.sortList(dst)
			m.sortList(src)
			for _, i := range m.lists[src] {
				m.where[i] = dst
			}
			m.lists[dst] = append(m.lists[dst], m.lists[src]...)
			m.lists[src] = nil
			m.sortList(dst)
			emit(op, ne+dst, ne+src, 0, 0, false, false)
		case 12, 13, 14, 15:
			pos, i := tryIndex(), tryIndex()
			if pos < ne && m.where[pos] < 0 {
				// Inserting next to an unlinked element is not detectable
				// misuse; safe mode documents the position precondition.
				continue
			}
			if sentinelEmpty(i) && i != pos {
				continue // an empty sentinel is indistinguishable from an unlinked hook
			}
			switch {
			case pos >= nh || i >= nh:
				emit(op, pos, i, 0, intrusiveErrOutOfBounds, true, true)
			case i == pos || isLinked(i):
				emit(op, pos, i, 0, intrusiveErrAlreadyLinked, true, true)
			default:
				if op == 12 || op == 15 {
					m.insertAfter(pos, i)
				} else {
					m.insertBefore(pos, i)
				}
				emit(op, pos, i, 0, uint64(i), true, false)
			}
		case 16:
			i := tryIndex()
			switch {
			case i >= nh:
				emit(op, i, 0, 0, intrusiveErrOutOfBounds, true, true)
			case !isLinked(i):
				emit(op, i, 0, 0, intrusiveErrNotLinked, true, true)
			case i >= ne:
				continue // erasing a non-empty sentinel is the caller's error
			default:
				m.remove(i)
				emit(op, i, 0, 0, uint64(i), true, false)
			}
		case 17, 18:
			s := ne + rng.Intn(nl)
			if rng.Intn(10) == 0 {
				s = nh + rng.Intn(3)
			}
			switch {
			case s >= nh:
				emit(op, s, 0, 0, intrusiveErrOutOfBounds, true, true)
			case len(m.lists[s-ne]) == 0:
				emit(op, s, 0, 0, intrusiveErrEmpty, true, true)
			default:
				l := m.lists[s-ne]
				i := l[0]
				if op == 18 {
					i = l[len(l)-1]
				}
				m.remove(i)
				emit(op, s, 0, 0, uint64(i), true, false)
			}
		case 19:
			i, ok := m.linked(rng)
			if !ok {
				continue
			}
			m.remove(i)
			emit(op, i, 0, 0, 0, false, false)
		}
	}

	source := intrusiveTestPrelude +
		intrusiveArray("OPS", "u32", ops) + intrusiveArray("ARGA", "u32", argA) +
		intrusiveArray("ARGB", "u32", argB) + intrusiveArray("ARGC", "u32", argC) +
		intrusiveArray("KEYS", "u64", m.keys) +
		strings.NewReplacer("NOPS", strconv.Itoa(nops), "NH", strconv.Itoa(nh), "NE", strconv.Itoa(ne)).Replace(intrusiveListDriver)
	rows := intrusiveRun(t, "intrusive_list_trace", source)
	if len(rows) != nops {
		t.Fatalf("printed %d rows, want %d", len(rows), nops)
	}
	for step, row := range rows {
		e := want[step]
		r := &rowReader{t: t, row: row, step: step}
		result, changed := r.next(), r.next()
		if e.checkRes && result != e.result {
			t.Fatalf("step %d op %d: result %d, want %d", step, e.op, result, e.result)
		}
		if e.unchanged && changed != 0 {
			t.Fatalf("step %d op %d: hooks changed on a call that must leave them unchanged", step, e.op)
		}
		for l := 0; l < nl; l++ {
			forward := r.seq()
			backward := r.seq()
			front, back, empty := r.next(), r.next(), r.next()
			if !slices.Equal(forward, e.lists[l]) {
				t.Fatalf("step %d op %d: list %d is %v, want %v", step, e.op, l, forward, e.lists[l])
			}
			slices.Reverse(backward)
			if !slices.Equal(backward, e.lists[l]) {
				t.Fatalf("step %d op %d: list %d backward is %v, want %v", step, e.op, l, backward, e.lists[l])
			}
			wantFront, wantBack, wantEmpty := intrusiveNil, intrusiveNil, uint64(1)
			if len(e.lists[l]) > 0 {
				wantFront, wantBack, wantEmpty = uint64(e.lists[l][0]), uint64(e.lists[l][len(e.lists[l])-1]), 0
			}
			if front != wantFront || back != wantBack || empty != wantEmpty {
				t.Fatalf("step %d op %d: list %d ends (%d, %d, empty=%d), want (%d, %d, empty=%d)", step, e.op, l, front, back, empty, wantFront, wantBack, wantEmpty)
			}
		}
		if mask := r.next(); mask != e.linkedMask {
			t.Fatalf("step %d op %d: linked mask %b, want %b", step, e.op, mask, e.linkedMask)
		}
		r.end()
	}
}
