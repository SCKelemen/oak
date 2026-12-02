package prove

import (
	"fmt"
	"math"
	"sort"
	"strconv"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
)

// Bryant-Heule Extended-Resolution ROBDD certificate producer and independent
// fail-closed ER-LRAT checker (docs/notes/diagram-certificates-2026-12.md).
//
// Each internal BDD node u = ITE(cond, high, low) introduces a fresh extension
// variable u > maxVar with 1..4 conservative ITE defining clauses. Every apply
// operation (AND, and via De Morgan / composition: OR, XOR, ITE) and every
// Tseitin gate equivalence g <-> u_g is justified by pure RUP steps with exact
// ordered clause hints, culminating in the empty clause from the obligation's
// CNF formula.
//
// The independent checker (checkERLRAT) verifies every define step (strictly
// fresh variable, acyclic operands, exact ITE clauses) and every RUP step
// (strict unit propagation in hint order ending in conflict) against the CNF
// regenerated directly from the checked Oak source model.

const (
	erFalse = 0
	erTrue  = 1 << 29
)

func erNeg(e int) int {
	if e == erFalse {
		return erTrue
	}
	if e == erTrue {
		return erFalse
	}
	return -e
}

func erIsConst(e int) bool { return e == erFalse || e == erTrue }

func erAbs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

func erEdgeString(e int) string {
	switch e {
	case erFalse:
		return "F"
	case erTrue:
		return "T"
	default:
		return strconv.Itoa(e)
	}
}

func parseEREdgeString(s string, maxVar int) (int, error) {
	switch s {
	case "F":
		return erFalse, nil
	case "T":
		return erTrue, nil
	}
	lit, err := strconv.Atoi(s)
	if err != nil || lit == 0 || strconv.Itoa(lit) != s {
		return 0, fmt.Errorf("invalid ER edge %q", s)
	}
	v := erAbs(lit)
	if v < 1 || v > maxVar {
		return 0, fmt.Errorf("ER edge literal %d out of range [1..%d]", lit, maxVar)
	}
	return lit, nil
}

// erDefineClauses returns the 1..4 conservative ITE defining clauses for
// u <-> ITE(cond, hi, lo).
func erDefineClauses(u, cond, hi, lo int) [][]int {
	var out [][]int
	// cond => (hi => u) : (-cond, -hi, u)
	if hi == erTrue {
		out = append(out, []int{-cond, u})
	} else if hi != erFalse {
		out = append(out, []int{-cond, -hi, u})
	}
	// cond => (u => hi) : (-cond, hi, -u)
	if hi == erFalse {
		out = append(out, []int{-cond, -u})
	} else if hi != erTrue {
		out = append(out, []int{-cond, hi, -u})
	}
	// !cond => (lo => u) : (cond, -lo, u)
	if lo == erTrue {
		out = append(out, []int{cond, u})
	} else if lo != erFalse {
		out = append(out, []int{cond, -lo, u})
	}
	// !cond => (u => lo) : (cond, lo, -u)
	if lo == erFalse {
		out = append(out, []int{cond, -u})
	} else if lo != erTrue {
		out = append(out, []int{cond, lo, -u})
	}
	return out
}

type tseitinGateKind int

const (
	gateAnd tseitinGateKind = iota + 1
	gateOr
	gateXor
	gateIte
)

type tseitinGate struct {
	kind      tseitinGateKind
	out       int   // positive DIMACS variable
	a, b, s   int   // signed DIMACS literals (s used only for gateIte)
	clauseIDs []int // 1-based clause IDs in the original DIMACS formula
}

// parseTseitinGates recognizes the canonical gate clause blocks emitted by
// asm.ExportCNF (asm/cnf.go) plus the trailing obligation clause.
func parseTseitinGates(numVars int, clauses []lratClause) ([]tseitinGate, []int, int, error) {
	if len(clauses) == 0 {
		return nil, nil, 0, fmt.Errorf("empty CNF formula")
	}
	end := len(clauses) - 1
	obClause := clauses[end]
	obID := len(clauses)

	defined := make([]bool, numVars+1)
	var gates []tseitinGate
	i := 0
	for i < end {
		// Check 6-clause ITE pattern:
		// (-g, -s, a), (-g, s, b), (g, -s, -a), (g, s, -b), (-g, a, b), (g, -a, -b)
		if i+6 <= end &&
			len(clauses[i]) == 3 && len(clauses[i+1]) == 3 &&
			len(clauses[i+2]) == 3 && len(clauses[i+3]) == 3 &&
			len(clauses[i+4]) == 3 && len(clauses[i+5]) == 3 {
			c0, c1, c2, c3, c4, c5 := clauses[i], clauses[i+1], clauses[i+2], clauses[i+3], clauses[i+4], clauses[i+5]
			if c0[0] < 0 {
				g := -c0[0]
				s := -c0[1]
				a := c0[2]
				b := c1[2]
				if g > 0 && g <= numVars && !defined[g] &&
					erAbs(s) < g && erAbs(a) < g && erAbs(b) < g &&
					c1[0] == -g && c1[1] == s &&
					c2[0] == g && c2[1] == -s && c2[2] == -a &&
					c3[0] == g && c3[1] == s && c3[2] == -b &&
					c4[0] == -g && c4[1] == a && c4[2] == b &&
					c5[0] == g && c5[1] == -a && c5[2] == -b {
					defined[g] = true
					gates = append(gates, tseitinGate{
						kind:      gateIte,
						out:       g,
						s:         s,
						a:         a,
						b:         b,
						clauseIDs: []int{i + 1, i + 2, i + 3, i + 4, i + 5, i + 6},
					})
					i += 6
					continue
				}
			}
		}

		// Check 4-clause XOR pattern:
		// (-g, a, b), (-g, -a, -b), (g, -a, b), (g, a, -b)
		if i+4 <= end &&
			len(clauses[i]) == 3 && len(clauses[i+1]) == 3 &&
			len(clauses[i+2]) == 3 && len(clauses[i+3]) == 3 {
			c0, c1, c2, c3 := clauses[i], clauses[i+1], clauses[i+2], clauses[i+3]
			if c0[0] < 0 {
				g := -c0[0]
				a, b := c0[1], c0[2]
				if g > 0 && g <= numVars && !defined[g] &&
					erAbs(a) < g && erAbs(b) < g &&
					c1[0] == -g && c1[1] == -a && c1[2] == -b &&
					c2[0] == g && c2[1] == -a && c2[2] == b &&
					c3[0] == g && c3[1] == a && c3[2] == -b {
					defined[g] = true
					gates = append(gates, tseitinGate{
						kind:      gateXor,
						out:       g,
						a:         a,
						b:         b,
						clauseIDs: []int{i + 1, i + 2, i + 3, i + 4},
					})
					i += 4
					continue
				}
			}
		}

		// Check 3-clause AND pattern: (-g, a), (-g, b), (g, -a, -b)
		if i+3 <= end && len(clauses[i]) == 2 && len(clauses[i+1]) == 2 && len(clauses[i+2]) == 3 {
			c0, c1, c2 := clauses[i], clauses[i+1], clauses[i+2]
			if c0[0] < 0 {
				g := -c0[0]
				a, b := c0[1], c1[1]
				if g > 0 && g <= numVars && !defined[g] &&
					erAbs(a) < g && erAbs(b) < g &&
					c1[0] == -g &&
					c2[0] == g && c2[1] == -a && c2[2] == -b {
					defined[g] = true
					gates = append(gates, tseitinGate{
						kind:      gateAnd,
						out:       g,
						a:         a,
						b:         b,
						clauseIDs: []int{i + 1, i + 2, i + 3},
					})
					i += 3
					continue
				}
			}
			// Check 3-clause OR pattern: (g, -a), (g, -b), (-g, a, b)
			if c0[0] > 0 {
				g := c0[0]
				a, b := -c0[1], -c1[1]
				if g > 0 && g <= numVars && !defined[g] &&
					erAbs(a) < g && erAbs(b) < g &&
					c1[0] == g &&
					c2[0] == -g && c2[1] == a && c2[2] == b {
					defined[g] = true
					gates = append(gates, tseitinGate{
						kind:      gateOr,
						out:       g,
						a:         a,
						b:         b,
						clauseIDs: []int{i + 1, i + 2, i + 3},
					})
					i += 3
					continue
				}
			}
		}
		return nil, nil, 0, fmt.Errorf("unrecognized CNF clause structure at clause %d", i+1)
	}
	return gates, obClause, obID, nil
}

type erNode struct {
	cond   int   // original input variable
	hi, lo int   // erEdge
	defIDs []int // clause IDs of this node's defining ITE clauses
}

type erNodeKey struct{ cond, hi, lo int }

type erAndKey struct{ a, b int }

type erAndRes struct {
	h     int
	abToH int // (-a, -b, h), 0 if tautology
	hToA  int // (-h, a), 0 if tautology
	hToB  int // (-h, b), 0 if tautology
}

type erBDDProver struct {
	origVars   int
	maxVar     int
	nextClause int
	nodeBudget int
	stepBudget int

	varRank []int // varRank[v] for 1..origVars

	clauses [][]int // 1-indexed: clauses[id] holds clause id
	nodes   map[int]erNode
	unique  map[erNodeKey]int
	andMemo map[erAndKey]erAndRes

	steps       []ERStep
	defineCount int
	rupCount    int
}

func newERBDDProver(numVars int, initialClauses []lratClause, varRank []int, nodeBudget, stepBudget int) *erBDDProver {
	db := make([][]int, len(initialClauses)+1)
	for i, cl := range initialClauses {
		cp := make([]int, len(cl))
		copy(cp, cl)
		db[i+1] = cp
	}
	return &erBDDProver{
		origVars:   numVars,
		maxVar:     numVars,
		nextClause: len(initialClauses) + 1,
		nodeBudget: nodeBudget,
		stepBudget: stepBudget,
		varRank:    varRank,
		clauses:    db,
		nodes:      map[int]erNode{},
		unique:     map[erNodeKey]int{},
		andMemo:    map[erAndKey]erAndRes{},
	}
}

func (p *erBDDProver) topVar(e int) int {
	if erIsConst(e) {
		return 0
	}
	v := erAbs(e)
	if n, ok := p.nodes[v]; ok {
		return n.cond
	}
	return v
}

func (p *erBDDProver) rankOf(e int) int {
	v := p.topVar(e)
	if v == 0 {
		return math.MaxInt
	}
	return p.varRank[v]
}

func (p *erBDDProver) cofactors(e, x int) (hi, lo int, defs []int) {
	if erIsConst(e) {
		return e, e, nil
	}
	v := erAbs(e)
	if n, ok := p.nodes[v]; ok {
		if n.cond != x {
			return e, e, nil
		}
		if e > 0 {
			return n.hi, n.lo, n.defIDs
		}
		return erNeg(n.hi), erNeg(n.lo), n.defIDs
	}
	if v == x {
		if e > 0 {
			return erTrue, erFalse, nil
		}
		return erFalse, erTrue, nil
	}
	return e, e, nil
}

func (p *erBDDProver) defIDsOf(e int) []int {
	if erIsConst(e) {
		return nil
	}
	if n, ok := p.nodes[erAbs(e)]; ok {
		return n.defIDs
	}
	return nil
}

func (p *erBDDProver) mk(cond, hi, lo int) (int, error) {
	if hi == lo {
		return hi, nil
	}
	if hi == erTrue && lo == erFalse {
		return cond, nil
	}
	if hi == erFalse && lo == erTrue {
		return -cond, nil
	}
	complement := false
	if hi == erFalse || (hi != erTrue && hi < 0) {
		complement = true
		hi, lo = erNeg(hi), erNeg(lo)
	}
	key := erNodeKey{cond: cond, hi: hi, lo: lo}
	if u, ok := p.unique[key]; ok {
		if complement {
			return -u, nil
		}
		return u, nil
	}
	if p.defineCount >= p.nodeBudget {
		return 0, fmt.Errorf("diagram certificate node budget (%d) exceeded", p.nodeBudget)
	}
	if len(p.steps) >= p.stepBudget {
		return 0, fmt.Errorf("diagram certificate step budget (%d) exceeded", p.stepBudget)
	}
	p.maxVar++
	u := p.maxVar
	firstID := p.nextClause
	defs := erDefineClauses(u, cond, hi, lo)
	defIDs := make([]int, len(defs))
	for i, cl := range defs {
		id := p.nextClause
		p.nextClause++
		p.clauses = append(p.clauses, cl)
		defIDs[i] = id
	}
	p.steps = append(p.steps, ERStep{
		Kind:          "define",
		FirstClauseID: firstID,
		Var:           u,
		Cond:          cond,
		High:          erEdgeString(hi),
		Low:           erEdgeString(lo),
	})
	p.defineCount++
	p.nodes[u] = erNode{cond: cond, hi: hi, lo: lo, defIDs: defIDs}
	p.unique[key] = u
	if complement {
		return -u, nil
	}
	return u, nil
}

// simplifyERClause reduces a slice of erEdges to deduplicated DIMACS literals.
// Returns (lits, true) when the clause is a tautology.
func simplifyERClause(raw []int) ([]int, bool) {
	var lits []int
	seen := make(map[int]bool, len(raw))
	for _, e := range raw {
		if e == erTrue {
			return nil, true
		}
		if e == erFalse {
			continue
		}
		if seen[-e] {
			return nil, true
		}
		if !seen[e] {
			seen[e] = true
			lits = append(lits, e)
		}
	}
	return lits, false
}

// emitRUP emits a RUP step for rawEdges justified by local unit propagation
// over candidateIDs. Returns 0 when rawEdges is a tautology.
func (p *erBDDProver) emitRUP(rawEdges []int, candidateIDs []int) (int, error) {
	lits, taut := simplifyERClause(rawEdges)
	if taut {
		return 0, nil
	}
	// Deduplicate positive candidate clause IDs.
	cands := make([]int, 0, len(candidateIDs))
	seenCand := make(map[int]bool, len(candidateIDs))
	for _, cid := range candidateIDs {
		if cid <= 0 || seenCand[cid] {
			continue
		}
		seenCand[cid] = true
		cands = append(cands, cid)
	}

	// Assume negation of lits.
	assign := make(map[int]int8, len(lits)+len(cands))
	for _, l := range lits {
		if l > 0 {
			assign[l] = -1
		} else {
			assign[-l] = 1
		}
	}
	litVal := func(l int) int8 {
		if l > 0 {
			return assign[l]
		}
		return -assign[-l]
	}

	used := make([]bool, len(cands))
	var hints []int
	conflict := false
	for {
		// First prefer an immediate conflict clause.
		for idx, cid := range cands {
			if used[idx] {
				continue
			}
			cl := p.clauses[cid]
			allFalse := true
			for _, l := range cl {
				if litVal(l) >= 0 {
					allFalse = false
					break
				}
			}
			if allFalse {
				hints = append(hints, cid)
				conflict = true
				break
			}
		}
		if conflict {
			break
		}
		// Otherwise propagate a unit clause.
		progressed := false
		for idx, cid := range cands {
			if used[idx] {
				continue
			}
			cl := p.clauses[cid]
			sat := false
			unassigned := 0
			unitLit := 0
			for _, l := range cl {
				v := litVal(l)
				if v > 0 {
					sat = true
					break
				}
				if v == 0 {
					unassigned++
					unitLit = l
				}
			}
			if !sat && unassigned == 1 {
				used[idx] = true
				if unitLit > 0 {
					assign[unitLit] = 1
				} else {
					assign[-unitLit] = -1
				}
				hints = append(hints, cid)
				progressed = true
				break
			}
		}
		if !progressed {
			break
		}
	}
	if !conflict {
		return 0, fmt.Errorf("internal ER-BDD RUP derivation failed for clause %v", lits)
	}
	if len(p.steps) >= p.stepBudget {
		return 0, fmt.Errorf("diagram certificate step budget (%d) exceeded", p.stepBudget)
	}
	id := p.nextClause
	p.nextClause++
	p.clauses = append(p.clauses, lits)
	p.steps = append(p.steps, ERStep{
		Kind:          "rup",
		FirstClauseID: id,
		Lits:          lits,
		Hints:         hints,
	})
	p.rupCount++
	return id, nil
}

func (p *erBDDProver) proveBySplit(clause []int, x int, hiCands, loCands []int) (int, error) {
	if _, taut := simplifyERClause(clause); taut {
		return 0, nil
	}
	hiClause := append([]int{-x}, clause...)
	loClause := append([]int{x}, clause...)
	hiID, err := p.emitRUP(hiClause, hiCands)
	if err != nil {
		return 0, err
	}
	loID, err := p.emitRUP(loClause, loCands)
	if err != nil {
		return 0, err
	}
	return p.emitRUP(clause, []int{hiID, loID})
}

func (p *erBDDProver) applyAnd(a, b int) (erAndRes, error) {
	switch {
	case a == erFalse || b == erFalse || a == erNeg(b):
		return erAndRes{h: erFalse}, nil
	case a == erTrue:
		return erAndRes{h: b}, nil
	case b == erTrue:
		return erAndRes{h: a}, nil
	case a == b:
		return erAndRes{h: a}, nil
	}
	swapped := false
	if a > b {
		a, b = b, a
		swapped = true
	}
	key := erAndKey{a: a, b: b}
	if cached, ok := p.andMemo[key]; ok {
		if swapped {
			cached.hToA, cached.hToB = cached.hToB, cached.hToA
		}
		return cached, nil
	}

	ra, rb := p.rankOf(a), p.rankOf(b)
	x := p.topVar(a)
	if rb < ra {
		x = p.topVar(b)
	}
	aHi, aLo, aDefs := p.cofactors(a, x)
	bHi, bLo, bDefs := p.cofactors(b, x)

	hiRes, err := p.applyAnd(aHi, bHi)
	if err != nil {
		return erAndRes{}, err
	}
	loRes, err := p.applyAnd(aLo, bLo)
	if err != nil {
		return erAndRes{}, err
	}
	h, err := p.mk(x, hiRes.h, loRes.h)
	if err != nil {
		return erAndRes{}, err
	}
	hDefs := p.defIDsOf(h)

	// Clause 1: (-a, -b, h)
	hiC1 := make([]int, 0, len(aDefs)+len(bDefs)+len(hDefs)+1)
	hiC1 = append(hiC1, aDefs...)
	hiC1 = append(hiC1, bDefs...)
	hiC1 = append(hiC1, hDefs...)
	hiC1 = append(hiC1, hiRes.abToH)
	loC1 := make([]int, 0, len(aDefs)+len(bDefs)+len(hDefs)+1)
	loC1 = append(loC1, aDefs...)
	loC1 = append(loC1, bDefs...)
	loC1 = append(loC1, hDefs...)
	loC1 = append(loC1, loRes.abToH)
	idABtoH, err := p.proveBySplit([]int{erNeg(a), erNeg(b), h}, x, hiC1, loC1)
	if err != nil {
		return erAndRes{}, err
	}

	// Clause 2: (-h, a)
	hiC2 := make([]int, 0, len(aDefs)+len(hDefs)+1)
	hiC2 = append(hiC2, aDefs...)
	hiC2 = append(hiC2, hDefs...)
	hiC2 = append(hiC2, hiRes.hToA)
	loC2 := make([]int, 0, len(aDefs)+len(hDefs)+1)
	loC2 = append(loC2, aDefs...)
	loC2 = append(loC2, hDefs...)
	loC2 = append(loC2, loRes.hToA)
	idHtoA, err := p.proveBySplit([]int{erNeg(h), a}, x, hiC2, loC2)
	if err != nil {
		return erAndRes{}, err
	}

	// Clause 3: (-h, b)
	hiC3 := make([]int, 0, len(bDefs)+len(hDefs)+1)
	hiC3 = append(hiC3, bDefs...)
	hiC3 = append(hiC3, hDefs...)
	hiC3 = append(hiC3, hiRes.hToB)
	loC3 := make([]int, 0, len(bDefs)+len(hDefs)+1)
	loC3 = append(loC3, bDefs...)
	loC3 = append(loC3, hDefs...)
	loC3 = append(loC3, loRes.hToB)
	idHtoB, err := p.proveBySplit([]int{erNeg(h), b}, x, hiC3, loC3)
	if err != nil {
		return erAndRes{}, err
	}

	res := erAndRes{h: h, abToH: idABtoH, hToA: idHtoA, hToB: idHtoB}
	p.andMemo[key] = res
	if swapped {
		res.hToA, res.hToB = res.hToB, res.hToA
	}
	return res, nil
}

func buildDiagramVarRanks(cnf asm.CNF, numVars int, order string) ([]int, string) {
	if order == "" {
		order = "interleaved"
	}
	ranks := make([]int, numVars+1)
	if len(cnf.Owners) > 0 {
		type keyedVar struct {
			v     int
			param string
			bit   int
		}
		owned := make([]keyedVar, 0, len(cnf.Owners))
		for v, owner := range cnf.Owners {
			if v >= 1 && v <= numVars {
				owned = append(owned, keyedVar{v: v, param: owner.Param, bit: owner.Bit})
			}
		}
		if order == "blocks" {
			sort.Slice(owned, func(i, j int) bool {
				if owned[i].param != owned[j].param {
					return owned[i].param < owned[j].param
				}
				return owned[i].bit < owned[j].bit
			})
		} else {
			// True interleaved bit order: bit 0 of every parameter, then bit 1,
			// etc. Keeps ripple-carry adders and multi-word comparators linear.
			order = "interleaved"
			sort.Slice(owned, func(i, j int) bool {
				if owned[i].bit != owned[j].bit {
					return owned[i].bit < owned[j].bit
				}
				if owned[i].param != owned[j].param {
					return owned[i].param < owned[j].param
				}
				return owned[i].v < owned[j].v
			})
		}
		next := 1
		for _, kv := range owned {
			ranks[kv.v] = next
			next++
		}
		for v := 1; v <= numVars; v++ {
			if ranks[v] == 0 {
				ranks[v] = next
				next++
			}
		}
		return ranks, order
	}
	for v := 1; v <= numVars; v++ {
		ranks[v] = v
	}
	return ranks, order
}

// EmitDiagramCertificate builds and seals a Bryant-Heule Extended-Resolution
// ROBDD certificate for theorem name directly against its regenerated CNF.
func EmitDiagramCertificate(model *compiler.SemanticModel, name string, order string, opts CertificateOptions) (Certificate, error) {
	cnf, reason, err := CNFFor(model, name)
	if err != nil {
		return Certificate{}, err
	}
	if reason != "" {
		return Certificate{}, fmt.Errorf("diagram: %s: %s", name, reason)
	}
	if cnf.Settled != nil || cnf.Text == "" {
		return Certificate{}, fmt.Errorf("diagram: %s folded to a constant without clauses", name)
	}
	numVars, clauses, err := ParseDIMACS(cnf.Text)
	if err != nil {
		return Certificate{}, err
	}
	gates, obClause, obID, err := parseTseitinGates(numVars, clauses)
	if err != nil {
		return Certificate{}, fmt.Errorf("diagram: %s: %w", name, err)
	}

	nodeBudget := opts.NodeBudget
	if nodeBudget <= 0 {
		nodeBudget = DefaultDiagramCertNodes
	}
	stepBudget := opts.StepBudget
	if stepBudget <= 0 {
		stepBudget = DefaultDiagramCertSteps
	}

	ranks, resolvedOrder := buildDiagramVarRanks(cnf, numVars, order)
	prover := newERBDDProver(numVars, clauses, ranks, nodeBudget, stepBudget)

	// Map each variable 1..numVars to its ROBDD edge and equivalence clauses:
	// fwd[v] proves (-v, edge[v]), bwd[v] proves (v, erNeg(edge[v])).
	edge := make([]int, numVars+1)
	fwd := make([]int, numVars+1)
	bwd := make([]int, numVars+1)
	for v := 1; v <= numVars; v++ {
		edge[v] = v
	}
	edgeOf := func(lit int) int {
		if lit > 0 {
			return edge[lit]
		}
		return erNeg(edge[-lit])
	}
	fwdOf := func(lit int) int {
		if lit > 0 {
			return fwd[lit]
		}
		return bwd[-lit]
	}
	bwdOf := func(lit int) int {
		if lit > 0 {
			return bwd[lit]
		}
		return fwd[-lit]
	}

	for _, gate := range gates {
		g := gate.out
		switch gate.kind {
		case gateAnd:
			ua, ub := edgeOf(gate.a), edgeOf(gate.b)
			res, err := prover.applyAnd(ua, ub)
			if err != nil {
				return Certificate{}, err
			}
			ug := res.h
			// (-g, ug): Tseitin (-g, a), (-g, b), fwd(a), fwd(b), abToH.
			cFwd := append(append([]int{}, gate.clauseIDs...), fwdOf(gate.a), fwdOf(gate.b), res.abToH)
			fID, err := prover.emitRUP([]int{-g, ug}, cFwd)
			if err != nil {
				return Certificate{}, err
			}
			// (g, -ug): hToA, bwd(a), hToB, bwd(b), Tseitin (g, -a, -b).
			cBwd := append(append([]int{}, gate.clauseIDs...), bwdOf(gate.a), bwdOf(gate.b), res.hToA, res.hToB)
			bID, err := prover.emitRUP([]int{g, erNeg(ug)}, cBwd)
			if err != nil {
				return Certificate{}, err
			}
			edge[g], fwd[g], bwd[g] = ug, fID, bID

		case gateOr:
			ua, ub := edgeOf(gate.a), edgeOf(gate.b)
			res, err := prover.applyAnd(erNeg(ua), erNeg(ub))
			if err != nil {
				return Certificate{}, err
			}
			ug := erNeg(res.h)
			cFwd := append(append([]int{}, gate.clauseIDs...), fwdOf(gate.a), fwdOf(gate.b), res.hToA, res.hToB)
			fID, err := prover.emitRUP([]int{-g, ug}, cFwd)
			if err != nil {
				return Certificate{}, err
			}
			cBwd := append(append([]int{}, gate.clauseIDs...), bwdOf(gate.a), bwdOf(gate.b), res.abToH)
			bID, err := prover.emitRUP([]int{g, erNeg(ug)}, cBwd)
			if err != nil {
				return Certificate{}, err
			}
			edge[g], fwd[g], bwd[g] = ug, fID, bID

		case gateXor:
			ua, ub := edgeOf(gate.a), edgeOf(gate.b)
			pRes, err := prover.applyAnd(ua, erNeg(ub))
			if err != nil {
				return Certificate{}, err
			}
			qRes, err := prover.applyAnd(erNeg(ua), ub)
			if err != nil {
				return Certificate{}, err
			}
			orRes, err := prover.applyAnd(erNeg(pRes.h), erNeg(qRes.h))
			if err != nil {
				return Certificate{}, err
			}
			ug := erNeg(orRes.h)
			allCands := append(append([]int{}, gate.clauseIDs...),
				fwdOf(gate.a), bwdOf(gate.a), fwdOf(gate.b), bwdOf(gate.b),
				pRes.abToH, pRes.hToA, pRes.hToB,
				qRes.abToH, qRes.hToA, qRes.hToB,
				orRes.abToH, orRes.hToA, orRes.hToB,
			)
			splitVar := erAbs(gate.a)
			fID, err := prover.proveBySplit([]int{-g, ug}, splitVar, allCands, allCands)
			if err != nil {
				return Certificate{}, err
			}
			bID, err := prover.proveBySplit([]int{g, erNeg(ug)}, splitVar, allCands, allCands)
			if err != nil {
				return Certificate{}, err
			}
			edge[g], fwd[g], bwd[g] = ug, fID, bID

		case gateIte:
			us, ua, ub := edgeOf(gate.s), edgeOf(gate.a), edgeOf(gate.b)
			pRes, err := prover.applyAnd(us, ua)
			if err != nil {
				return Certificate{}, err
			}
			qRes, err := prover.applyAnd(erNeg(us), ub)
			if err != nil {
				return Certificate{}, err
			}
			orRes, err := prover.applyAnd(erNeg(pRes.h), erNeg(qRes.h))
			if err != nil {
				return Certificate{}, err
			}
			ug := erNeg(orRes.h)
			allCands := append(append([]int{}, gate.clauseIDs...),
				fwdOf(gate.s), bwdOf(gate.s),
				fwdOf(gate.a), bwdOf(gate.a),
				fwdOf(gate.b), bwdOf(gate.b),
				pRes.abToH, pRes.hToA, pRes.hToB,
				qRes.abToH, qRes.hToA, qRes.hToB,
				orRes.abToH, orRes.hToA, orRes.hToB,
			)
			splitVar := erAbs(gate.s)
			fID, err := prover.proveBySplit([]int{-g, ug}, splitVar, allCands, allCands)
			if err != nil {
				return Certificate{}, err
			}
			bID, err := prover.proveBySplit([]int{g, erNeg(ug)}, splitVar, allCands, allCands)
			if err != nil {
				return Certificate{}, err
			}
			edge[g], fwd[g], bwd[g] = ug, fID, bID
		}
	}

	// Verify every literal in the obligation clause reduces to constant FALSE,
	// so fwdOf(l_i) is the unit clause (-l_i), and derive the empty clause.
	finalCands := make([]int, 0, len(obClause)+1)
	for _, lit := range obClause {
		if edgeOf(lit) != erFalse {
			return Certificate{}, fmt.Errorf("diagram: %s obligation literal %d did not reduce to false (theorem may be refuted)", name, lit)
		}
		finalCands = append(finalCands, fwdOf(lit))
	}
	finalCands = append(finalCands, obID)
	if _, err := prover.emitRUP(nil, finalCands); err != nil {
		return Certificate{}, fmt.Errorf("diagram: %s empty-clause derivation failed: %w", name, err)
	}

	diagCert := &DiagramCertificate{
		FormulaSHA256: digest(cnf.Text),
		Order:         resolvedOrder,
		Variables:     cnf.Variables,
		Clauses:       cnf.Clauses,
		BDDNodes:      prover.defineCount,
		DefineSteps:   prover.defineCount,
		RUPSteps:      prover.rupCount,
		Steps:         prover.steps,
	}
	if err := checkERLRAT(cnf.Text, diagCert); err != nil {
		return Certificate{}, fmt.Errorf("diagram: self-check failed for %s: %w", name, err)
	}
	cert, err := newBaseCertificate(model, name, EvidenceDiagram, Decided)
	if err != nil {
		return Certificate{}, err
	}
	cert.Diagram = diagCert
	if err := cert.Seal(); err != nil {
		return Certificate{}, err
	}
	return cert, nil
}

// checkERLRAT is a standalone, fail-closed Extended-Resolution LRAT checker.
// It validates every define step (conservative fresh-variable ITE extension)
// and every RUP step (exact ordered unit-propagation hints) against cnfText,
// accepting ONLY if the final step derives the empty clause.
func checkERLRAT(cnfText string, cert *DiagramCertificate) error {
	if cert == nil {
		return fmt.Errorf("er-lrat: missing diagram certificate payload")
	}
	numVars, initialClauses, err := ParseDIMACS(cnfText)
	if err != nil {
		return fmt.Errorf("er-lrat: parse DIMACS: %w", err)
	}
	if cert.FormulaSHA256 != digest(cnfText) {
		return fmt.Errorf("er-lrat: formula SHA-256 mismatch")
	}
	if cert.Variables != numVars || cert.Clauses != len(initialClauses) {
		return fmt.Errorf("er-lrat: formula dimensions mismatch (cert %d/%d, formula %d/%d)",
			cert.Variables, cert.Clauses, numVars, len(initialClauses))
	}
	if len(cert.Steps) == 0 {
		return fmt.Errorf("er-lrat: empty proof")
	}

	db := make([][]int, len(initialClauses)+1)
	for i, cl := range initialClauses {
		db[i+1] = cl
	}
	maxVar := numVars
	nextClauseID := len(initialClauses) + 1
	defineCount := 0
	rupCount := 0
	derivedEmpty := false

	// Reusable assignment table grown as fresh extension variables are defined.
	assign := make([]int8, maxVar+1)
	var touched []int
	resetAssign := func() {
		for _, v := range touched {
			assign[v] = 0
		}
		touched = touched[:0]
	}
	setLit := func(lit int) {
		v := erAbs(lit)
		if assign[v] == 0 {
			touched = append(touched, v)
		}
		if lit > 0 {
			assign[v] = 1
		} else {
			assign[v] = -1
		}
	}
	valLit := func(lit int) int8 {
		if lit > 0 {
			return assign[lit]
		}
		return -assign[-lit]
	}

	for idx, step := range cert.Steps {
		if derivedEmpty {
			return fmt.Errorf("er-lrat: step %d follows already-derived empty clause", idx+1)
		}
		if step.FirstClauseID != nextClauseID {
			return fmt.Errorf("er-lrat: step %d first_clause_id=%d, want %d", idx+1, step.FirstClauseID, nextClauseID)
		}
		switch step.Kind {
		case "define":
			if len(step.Lits) != 0 || len(step.Hints) != 0 {
				return fmt.Errorf("er-lrat: define step %d must not carry lits or hints", idx+1)
			}
			if step.Var != maxVar+1 {
				return fmt.Errorf("er-lrat: define step %d var=%d is not strictly fresh (want %d)", idx+1, step.Var, maxVar+1)
			}
			if step.Cond < 1 || step.Cond > maxVar {
				return fmt.Errorf("er-lrat: define step %d cond=%d out of range [1..%d]", idx+1, step.Cond, maxVar)
			}
			hi, err := parseEREdgeString(step.High, maxVar)
			if err != nil {
				return fmt.Errorf("er-lrat: define step %d high: %w", idx+1, err)
			}
			lo, err := parseEREdgeString(step.Low, maxVar)
			if err != nil {
				return fmt.Errorf("er-lrat: define step %d low: %w", idx+1, err)
			}
			if hi == lo {
				return fmt.Errorf("er-lrat: define step %d has identical high and low cofactors", idx+1)
			}
			if (!erIsConst(hi) && erAbs(hi) == step.Cond) || (!erIsConst(lo) && erAbs(lo) == step.Cond) {
				return fmt.Errorf("er-lrat: define step %d cofactor references cond variable %d", idx+1, step.Cond)
			}
			defs := erDefineClauses(step.Var, step.Cond, hi, lo)
			if len(defs) == 0 {
				return fmt.Errorf("er-lrat: define step %d produced no clauses", idx+1)
			}
			maxVar = step.Var
			assign = append(assign, 0)
			for _, cl := range defs {
				db = append(db, cl)
				nextClauseID++
			}
			defineCount++

		case "rup":
			if step.Var != 0 || step.Cond != 0 || step.High != "" || step.Low != "" {
				return fmt.Errorf("er-lrat: rup step %d must not carry define fields", idx+1)
			}
			if len(step.Hints) == 0 {
				return fmt.Errorf("er-lrat: rup step %d has no hints", idx+1)
			}
			resetAssign()
			for _, lit := range step.Lits {
				if lit == 0 || erAbs(lit) > maxVar {
					resetAssign()
					return fmt.Errorf("er-lrat: rup step %d literal %d out of range [1..%d]", idx+1, lit, maxVar)
				}
				if valLit(lit) != 0 {
					resetAssign()
					return fmt.Errorf("er-lrat: rup step %d has duplicate or complementary literal %d", idx+1, lit)
				}
				setLit(-lit)
			}
			conflicted := false
			for hIdx, hid := range step.Hints {
				if hid < 1 || hid >= nextClauseID || db[hid] == nil {
					resetAssign()
					return fmt.Errorf("er-lrat: rup step %d hint %d names no live clause", idx+1, hid)
				}
				unassigned := 0
				unitLit := 0
				for _, l := range db[hid] {
					v := valLit(l)
					if v > 0 {
						resetAssign()
						return fmt.Errorf("er-lrat: rup step %d hint %d is already satisfied", idx+1, hid)
					}
					if v == 0 {
						unassigned++
						unitLit = l
					}
				}
				if unassigned == 0 {
					if hIdx != len(step.Hints)-1 {
						resetAssign()
						return fmt.Errorf("er-lrat: rup step %d conflicted before final hint", idx+1)
					}
					conflicted = true
					break
				}
				if unassigned > 1 {
					resetAssign()
					return fmt.Errorf("er-lrat: rup step %d hint %d is not unit (%d unassigned literals)", idx+1, hid, unassigned)
				}
				if hIdx == len(step.Hints)-1 {
					resetAssign()
					return fmt.Errorf("er-lrat: rup step %d final hint %d did not conflict", idx+1, hid)
				}
				setLit(unitLit)
			}
			resetAssign()
			if !conflicted {
				return fmt.Errorf("er-lrat: rup step %d failed to reach conflict", idx+1)
			}
			db = append(db, step.Lits)
			nextClauseID++
			rupCount++
			if len(step.Lits) == 0 {
				derivedEmpty = true
			}

		default:
			return fmt.Errorf("er-lrat: step %d has unknown kind %q", idx+1, step.Kind)
		}
	}

	if !derivedEmpty {
		return fmt.Errorf("er-lrat: proof did not derive the empty clause")
	}
	if defineCount != cert.DefineSteps || defineCount != cert.BDDNodes {
		return fmt.Errorf("er-lrat: define/node count mismatch (verified %d, cert define=%d bdd_nodes=%d)",
			defineCount, cert.DefineSteps, cert.BDDNodes)
	}
	if rupCount != cert.RUPSteps {
		return fmt.Errorf("er-lrat: rup count mismatch (verified %d, cert %d)", rupCount, cert.RUPSteps)
	}
	return nil
}
