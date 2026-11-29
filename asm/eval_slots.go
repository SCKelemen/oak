package asm

// A termEvaluator evaluates a theorem's terms over many inputs without
// allocating per input (docs/notes/formal-methods-performance-2026-09.md,
// item 3): it numbers every subterm of its roots once, and remembers
// values in slices indexed by that number, a generation stamp saying
// which evaluation a value belongs to. The map memo it replaces cost one
// allocation and a rehash per witness input.
type termEvaluator struct {
	terms []*term
	value []uint64
	stamp []uint32
	gen   uint32
}

func newTermEvaluator(roots ...*term) *termEvaluator {
	ev := &termEvaluator{}
	for _, root := range roots {
		ev.number(root)
	}
	ev.value = make([]uint64, len(ev.terms)+1)
	ev.stamp = make([]uint32, len(ev.terms)+1)
	return ev
}

// fork reuses an evaluator's immutable term numbering while giving one
// concurrent evaluation attempt private memo values and generation stamps.
// The source evaluator must be fully constructed before any forks start.
func (ev *termEvaluator) fork() *termEvaluator {
	return &termEvaluator{
		terms: ev.terms,
		value: make([]uint64, len(ev.terms)+1),
		stamp: make([]uint32, len(ev.terms)+1),
	}
}

// numbered reports whether t already carries this evaluator's id.
func (ev *termEvaluator) numbered(t *term) bool {
	return t.id > 0 && int(t.id) <= len(ev.terms) && ev.terms[t.id-1] == t
}

func (ev *termEvaluator) number(t *term) {
	// Constants are not numbered: they cost nothing to evaluate, and a
	// constant term may be shared between theorems (trapPath), which
	// theorems decided in parallel must not write to.
	if t == nil || t.kind == termConst || ev.numbered(t) {
		return
	}
	ev.terms = append(ev.terms, t)
	t.id = int32(len(ev.terms))
	ev.number(t.left)
	ev.number(t.right)
	ev.number(t.cond)
	for _, arg := range t.args {
		ev.number(arg)
	}
}

// begin starts one evaluation generation so multiple roots evaluated under
// the same environment share memoized subterm values.
func (ev *termEvaluator) begin() {
	ev.gen++
	if ev.gen == 0 {
		// The stamps wrapped: clear them so no stale value reads as current.
		for i := range ev.stamp {
			ev.stamp[i] = 0
		}
		ev.gen = 1
	}
}

// evaluate is one evaluation of a root over env.
func (ev *termEvaluator) evaluate(t *term, env map[string]uint64) uint64 {
	ev.begin()
	return ev.eval(t, env)
}

func (ev *termEvaluator) eval(t *term, env map[string]uint64) uint64 {
	if t.kind == termConst {
		return t.value & mask(t.width)
	}
	if !ev.numbered(t) {
		// A term outside the numbered roots: evaluated without the memo.
		return ev.evalDirect(t, env)
	}
	id := t.id
	if ev.stamp[id] == ev.gen {
		return ev.value[id]
	}
	value := ev.evalDirect(t, env)
	ev.stamp[id] = ev.gen
	ev.value[id] = value
	return value
}

func (ev *termEvaluator) evalDirect(t *term, env map[string]uint64) uint64 {
	m := mask(t.width)
	switch t.kind {
	case termConst:
		return t.value & m
	case termParam:
		if value, bound := env[t.name]; bound {
			return value & m
		}
		if span, k, isElement := elementParam(t.name); isElement {
			return elementValue(span, k, t.declaredWidth()) & m
		}
		return 0
	case termSelect:
		k := ev.eval(t.left, env) & mask(32)
		if value, chosen := env[spanElemName(t.name, int64(k))]; chosen {
			return value & m
		}
		return elementValue(t.name, k, t.width) & m
	case termCmp:
		if conditionHolds(t.op, ev.eval(t.left, env), ev.eval(t.right, env), t.left.width) {
			return 1
		}
		return 0
	case termIte:
		if ev.eval(t.cond, env) != 0 {
			return ev.eval(t.left, env) & m
		}
		return ev.eval(t.right, env) & m
	case termBinary:
		l := ev.eval(t.left, env) & m
		r := ev.eval(t.right, env) & m
		return evalBinary(t.op, l, r, t.width)
	case termApply:
		h := applicationValueStart(t.name, t.width, len(t.args))
		for _, arg := range t.args {
			h = applicationValueWord(h, uint64(arg.width))
			h = applicationValueWord(h, ev.eval(arg, env)&mask(arg.width))
		}
		return h & m
	default:
		return t.evalUncached(env, ev)
	}
}
