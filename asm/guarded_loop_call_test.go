package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

func TestGuardedLoopCall(t *testing.T) {
	const decl = "probe: (v: []u32, n: u32, take: Bool) -> Bool"
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	const code = `  bind x0, w1 = v
  bind w2 = n
  bind w3 = take
  clobber x19, x29, x30
  frame 32
  sub sp, sp, #32
  stp x29, x30, [sp]
  str x19, [sp, #16]
  mov w19, w3
  cbz w19, done
  bl scan
done:
  mov w0, w19
  ldr x19, [sp, #16]
  ldp x29, x30, [sp]
  add sp, sp, #32
  ret`
	const checkedRead = `scan: (v: []u32, n: u32) -> Bool {
  i: u32 = u32(0)
  while i < n { assert(v[i] != u32(42)); i = i + u32(1) }
  true
}`
	const rootGuard = `scan: (v: []u32, n: u32) -> Bool {
  assert(n != u32(1234))
  i: u32 = u32(0)
  while i < len(v) { i = i + u32(1) }
  true
}`
	const iterationGuard = `scan: (v: []u32, n: u32) -> Bool {
  i: u32 = u32(0)
  while i < len(v) { assert(i != u32(1234) || n != u32(1)); i = i + u32(1) }
  true
}`
	const headerScan = `scan: (v: []u32, n: u32) -> Bool {
  i: u32 = u32(0)
  while keep(v, i, n) { i = i + u32(1) }
  true
}`
	keep, err := parseSignatureWithBody(`keep: (v: []u32, i: u32, n: u32) -> Bool {
  assert(i != u32(1234) || n != u32(1))
  i < len(v)
}`)
	if err != nil {
		t.Fatal(err)
	}
	orCode := strings.Replace(code, "cbz w19, done", "cbnz w19, done", 1)
	orCode = strings.Replace(orCode, "mov w0, w19", "mov w0, #1", 1)
	const opaque = `scan: (n: u32) -> Bool {
  assert(n != u32(1234))
  i: u32 = u32(0)
  while i < n { i = i + u32(1) }
  true
}`
	const opaqueSource = "take ? { ignored: Bool = scan(n); true } | false"
	opaqueCode := strings.Replace(code, "  bl scan", "  mov w0, w2\n  bl scan", 1)
	for _, tc := range []struct {
		name, source, body, code string
		want                     VerdictKind
	}{
		{"matching opaque partial call", opaqueSource, opaque, opaqueCode, VerdictProven},
		{"eager opaque partial call", opaqueSource, opaque, strings.Replace(opaqueCode, "  cbz w19, done\n", "", 1), VerdictWitnessed},
		{"ordinary conditional still skips", "take ? scan(v, n) | false", checkedRead, strings.Replace(code, "  cbz w19, done\n", "", 1), VerdictMismatch},
		{"matching guard", "take && scan(v, n)", checkedRead, code, VerdictProven},
		{"guarded header helper", "take && scan(v, n)", headerScan, code, VerdictProven},
		{"wrong argument in header helper", "take && scan(v, n)", headerScan, strings.Replace(code, "  bl scan", "  add w2, w2, #1\n  bl scan", 1), VerdictWitnessed},
		{"or skips header helper", "take || scan(v, n)", headerScan, orCode, VerdictProven},
		{"eager or header helper", "take || scan(v, n)", headerScan, strings.Replace(orCode, "  cbnz w19, done\n", "", 1), VerdictWitnessed},
		{"eager trap", "take && scan(v, n)", checkedRead, strings.Replace(code, "  cbz w19, done\n", "", 1), VerdictMismatch},
		{"matching rare root trap", "take && scan(v, n)", rootGuard, code, VerdictProven},
		{"wrong argument before loop", "take && scan(v, n)", rootGuard, strings.Replace(code, "  bl scan", "  add w2, w2, #1\n  bl scan", 1), VerdictWitnessed},
		{"matching rare iteration trap", "take && scan(v, n)", iterationGuard, code, VerdictProven},
		{"wrong argument at iteration 1234", "take && scan(v, n)", iterationGuard, strings.Replace(code, "  bl scan", "  add w2, w2, #1\n  bl scan", 1), VerdictWitnessed},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src, err := parseSignatureWithBody(decl + " = " + tc.source)
			if err != nil {
				t.Fatal(err)
			}
			callee, err := parseSignatureWithBody(tc.body)
			if err != nil {
				t.Fatal(err)
			}
			u, es := ParseUnit("guarded_loop.oakasm", decl+" = {\n"+tc.code+"\n}\n")
			if len(es) != 0 {
				t.Fatal(es)
			}
			fn := u.Functions[0]
			fn.Callees = map[string]*ast.FunctionStatement{"scan": callee, "keep": keep}
			if findings := Check(fn, sig, map[string]bool{"scan": true}); len(findings) != 0 {
				t.Fatal(findings)
			}
			v := Verify(fn, sig, src.Body)
			if v.Kind != tc.want {
				t.Fatalf("%s: %s", v.Kind, v.Message)
			}
		})
	}
}

func TestGuardedLoopHeaderWriteIsNotReplayed(t *testing.T) {
	src, err := parseSignatureWithBody(`scan: (n: u32) -> u32 {
  i: u32 = u32(0)
  while (true ? { i = i + u32(1); i } | u32(0)) < n { }
  i
}`)
	if err != nil {
		t.Fatal(err)
	}
	lo := newLowering(src)
	lo.inlining = map[string]bool{"scan": true}
	lo.trapDomainTracked = true
	lo.conditionalOperand = true
	_, why, ok := lo.lower(src.Body, 32)
	if ok || !strings.Contains(why, "possibly effectful header") {
		t.Fatalf("guarded loop with a header increment: ok=%t, reason=%q", ok, why)
	}
}

func TestGuardedTrapCasesTruthTable(t *testing.T) {
	// Mix word-valued and one-bit leaves. In a trap predicate only bit
	// zero is significant, including under a wider bitwise and/or.
	x, y, z := paramTerm("x", 3), paramTerm("y", 3), paramTerm("z", 3)
	forms := []*term{constTerm(0, 3), constTerm(1, 1), x, y, z, cmpTerm("hi", x, y), cmpTerm("eq", y, z)}
	for _, op := range []string{"and", "or"} {
		for _, a := range forms[:7] {
			for _, b := range forms[:7] {
				forms = append(forms, binaryTerm(op, a, b))
			}
		}
	}
	base := len(forms)
	for i := 0; i < 64; i++ {
		forms = append(forms, binaryTerm("and", binaryTerm("or", forms[2*i%base], forms[(3*i+1)%base]), forms[(5*i+2)%base]))
	}
	for _, form := range forms {
		rows, ok := positiveTrapCases(form)
		if !ok {
			t.Fatal("small formula exceeded the case bounds")
		}
		for v := uint64(0); v < 512; v++ {
			env := map[string]uint64{"x": v & 7, "y": v >> 3 & 7, "z": v >> 6}
			got := false
			for _, row := range rows {
				holds := true
				for _, atom := range row {
					holds = holds && atom.eval(env)&1 != 0
				}
				got = got || holds
			}
			if want := form.eval(env)&1 != 0; got != want {
				t.Fatalf("cases(%s) on %v = %v, want %v", form, env, got, want)
			}
		}
	}
	// Refuse exponential expansion in a repeated formula, even when
	// every disjunct denotes the same Boolean fact.
	huge := binaryTerm("or", x, y)
	for range 25 {
		huge = &term{kind: termBinary, op: "and", width: 3, left: huge, right: huge}
	}
	if _, ok := positiveTrapCases(huge); ok {
		t.Fatal("unbounded trap case expansion")
	}
}

func TestTrapCoverageUnderEntryFacts(t *testing.T) {
	x, y := paramTerm("x", 2), paramTerm("y", 2)
	a, b := truncate(x, 1), truncate(y, 1)
	c := cmpTerm("eq", x, y)
	p, q := conjoin(a, b), binaryTerm("or", a, b)
	r := iteTerm(x, b, c) // the condition may be nonzero with its low bit clear
	xor := binaryTerm("xor", x, y)
	forms := []*term{a, b, c, p, q, r, xor, notTerm(c),
		conjoin(r, c), binaryTerm("or", p, r), conjoin(r, q), binaryTerm("or", xor, b)}
	var states []map[string]uint64
	for xv := range uint64(4) {
		for yv := range uint64(4) {
			states = append(states, map[string]uint64{"x": xv, "y": yv})
		}
	}
	implies := func(premise, left, right *term) (bool, bool) {
		for _, st := range states {
			if premise.eval(st)&1 != 0 && left.eval(st) != right.eval(st) {
				return false, true
			}
		}
		return true, true
	}
	for _, premise := range forms {
		for _, m := range forms {
			for _, s := range forms {
				if guardedTrapsImply(premise, m, s, implies) {
					for _, st := range states {
						if premise.eval(st)&m.eval(st)&1 != 0 && s.eval(st)&1 == 0 {
							t.Fatalf("invalid cover under %s: %s implies %s on %v", premise, m, s, st)
						}
					}
				}
			}
		}
	}
	// A projection may occur beneath a negation or a conditional;
	// only whole disjuncts can be removed from the target.
	projected := map[*term]bool{q: true, b: true}
	for _, form := range forms {
		full := binaryTerm("or", b, form)
		direct := trapOrFalse(omitProjectedTraps(full, projected, map[*term]*term{}))
		for _, st := range states {
			if direct.eval(st)&1 != 0 && full.eval(st)&1 == 0 {
				t.Fatalf("discarding source evidence grew %s to %s on %v", full, direct, st)
			}
		}
	}
}
