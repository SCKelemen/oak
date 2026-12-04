package asm

import "testing"

// A conditional inside the first arm of another with the same second arm
// is built as one conditional (iteTerm): `c ? (g ? a : d) : d` is
// `(c and g) ? a : d`. The value is the same on every assignment, for a
// condition of one bit and for a wider one that is read as nonzero.
func TestConditionalWithASharedSecondArmIsOneConditional(t *testing.T) {
	for _, width := range []int{1, 2} {
		c, g := paramTerm("c", width), paramTerm("g", width)
		a, d := paramTerm("a", 2), paramTerm("d", 2)
		built := iteTerm(c, iteTerm(g, a, d), d)
		if built.kind != termIte || built.right != d || built.left != a {
			t.Fatalf("width %d: built %s, want one conditional over a and d", width, built)
		}
		// The reference holds d twice, as the constructor built it before.
		nonzero := func(x *term) *term {
			if x.width == 1 {
				return x
			}
			return cmpTerm("ne", x, constTerm(0, x.width))
		}
		inner := &term{kind: termIte, width: 2, cond: nonzero(g), left: a, right: d}
		reference := &term{kind: termIte, width: 2, cond: nonzero(c), left: inner, right: d}
		ev := newTermEvaluator(built, reference)
		env := map[string]uint64{}
		for cv := range uint64(1) << width {
			for gv := range uint64(1) << width {
				for av := range uint64(4) {
					for dv := range uint64(4) {
						env["c"], env["g"], env["a"], env["d"] = cv, gv, av, dv
						ev.begin()
						if got, want := ev.eval(built, env), ev.eval(reference, env); got != want {
							t.Fatalf("width %d: c=%d g=%d a=%d d=%d: built gives %d, the nested conditionals %d", width, cv, gv, av, dv, got, want)
						}
					}
				}
			}
		}
	}
}

// The flag of a joined return is such a chain, one link for each
// conditional with a return: `has > i ? (x == i ? 1 : done) : done`. Read
// as a tree it grows by a constant with each link, where the nested
// conditionals doubled (docs/spec/94-assembler.md, "The flag of a joined
// return").
func TestJoinedReturnFlagGrowsLinearly(t *testing.T) {
	has, x := paramTerm("has", 32), paramTerm("x", 32)
	done := constTerm(0, 1)
	var sizes []int
	for i := range 40 {
		k := constTerm(uint64(i), 32)
		done = iteTerm(cmpTerm("hi", has, k), iteTerm(cmpTerm("eq", x, k), constTerm(1, 1), done), done)
		sizes = append(sizes, termSize(done, map[*term]int{}))
	}
	step := sizes[1] - sizes[0]
	for i := 2; i < len(sizes); i++ {
		if sizes[i]-sizes[i-1] != step {
			t.Fatalf("link %d adds %d nodes to the tree, the second added %d: sizes %v", i, sizes[i]-sizes[i-1], step, sizes)
		}
	}
	if step <= 0 || step > 16 {
		t.Fatalf("a link adds %d nodes to the tree; want a small constant", step)
	}
}
