package prove

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/typechecker"
)

// Independent symbolic polynomial & bitwise AC normal-form certificate emitter
// and verifier modulo 2^w (for w in {8, 16, 32, 64, 128}).
//
// Soundness invariants (fail-closed):
//  1. Verification NEVER consults asm.WordLevelDecision or any prover verdict
//     string; it re-reads the checked theorem AST directly from model and
//     uses model.TypeChecker's recorded types, arithmetic widths, shift widths,
//     and CheckedBinding dispatch tags.
//  2. Every value carries its exact unrefined fixed-width machine integer type
//     (width in {8, 16, 32, 64, 128} and signedness). Floats, Bools, strings,
//     aggregates, platform-sized ints, refined types, and custom operators are
//     strictly rejected.
//  3. Every admitted expression is provably total (trap-free) and pure:
//     division/remainder, variable or out-of-range shifts, signed bitwise/shift
//     ops, indexing/slicing, refinement constructors, assertions, trapping
//     arithmetic, mutable/measured/section/target/NaN-derived globals, and
//     effectful/extern/asm/generic/recursive helpers are strictly rejected.
//  4. Every sub-expression wraps modulo 2^w at its OWN checked width before any
//     implicit or explicit widening; unsigned widening zero-extends and signed
//     widening sign-extends (producing distinct opaque atoms when non-constant).
//  5. Monomials are canonical sorted lists of interned atom IDs (never split
//     on "*"), eliminating string-collision unsoundness across nested atoms.
//  6. Lexical locals ALWAYS shadow parameters and equality substitutions.

const (
	wordNFMaxMonomials   = 2048
	wordNFMaxInlineDepth = 8
)

// wordIntType is an exact, unrefined fixed-width machine integer type.
type wordIntType struct {
	width  int
	signed bool
}

func (t wordIntType) String() string {
	if t.signed {
		return fmt.Sprintf("i%d", t.width)
	}
	return fmt.Sprintf("u%d", t.width)
}

func parseWordIntName(name string) (wordIntType, bool) {
	switch name {
	case "u8", "byte":
		return wordIntType{width: 8, signed: false}, true
	case "i8":
		return wordIntType{width: 8, signed: true}, true
	case "u16":
		return wordIntType{width: 16, signed: false}, true
	case "i16":
		return wordIntType{width: 16, signed: true}, true
	case "u32":
		return wordIntType{width: 32, signed: false}, true
	case "i32":
		return wordIntType{width: 32, signed: true}, true
	case "u64":
		return wordIntType{width: 64, signed: false}, true
	case "i64":
		return wordIntType{width: 64, signed: true}, true
	case "u128":
		return wordIntType{width: 128, signed: false}, true
	default:
		return wordIntType{}, false
	}
}

func parseWordIntType(typ typechecker.Type) (wordIntType, bool) {
	pt, ok := typ.(*typechecker.PrimitiveType)
	if !ok || pt == nil || pt.Refinement != "" {
		return wordIntType{}, false
	}
	return parseWordIntName(pt.Name)
}

func isValidWordNFWidth(w int) bool {
	return w == 8 || w == 16 || w == 32 || w == 64 || w == 128
}

func intLiteralFits(n *big.Int, t wordIntType) bool {
	if n == nil || !isValidWordNFWidth(t.width) {
		return false
	}
	if !t.signed {
		if n.Sign() < 0 {
			return false
		}
		limit := new(big.Int).Lsh(big.NewInt(1), uint(t.width))
		return n.Cmp(limit) < 0
	}
	half := new(big.Int).Lsh(big.NewInt(1), uint(t.width-1))
	minVal := new(big.Int).Neg(half)
	maxVal := new(big.Int).Sub(half, big.NewInt(1))
	return n.Cmp(minVal) >= 0 && n.Cmp(maxVal) <= 0
}

func signExtendBig(v *big.Int, fromWidth int) *big.Int {
	mod := new(big.Int).Lsh(big.NewInt(1), uint(fromWidth))
	mask := new(big.Int).Sub(mod, big.NewInt(1))
	r := new(big.Int).And(v, mask)
	if r.Bit(fromWidth-1) == 1 {
		return new(big.Int).Sub(r, mod)
	}
	return r
}

// EmitWordNFCertificate builds and seals an independently verifiable
// word-normal-form certificate directly from the theorem's checked AST.
func EmitWordNFCertificate(model *compiler.SemanticModel, name string) (Certificate, error) {
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil {
		return Certificate{}, fmt.Errorf("word-normal-form: no checked program")
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return Certificate{}, err
	}
	theorem := functions[name]
	if theorem == nil || !theorem.Theorem {
		return Certificate{}, fmt.Errorf("word-normal-form: unknown theorem %q", name)
	}
	claims, err := normalizeWordNFTheorem(model, theorem, functions)
	if err != nil {
		return Certificate{}, err
	}
	cert, err := newBaseCertificate(model, name, EvidenceWordNormalForm, Decided)
	if err != nil {
		return Certificate{}, err
	}
	cert.WordNormalForm = &WordNFCertificate{
		Claims:          claims,
		TrapFreeChecked: true,
	}
	if err := cert.Seal(); err != nil {
		return Certificate{}, err
	}
	return cert, nil
}

// verifyWordNFCertificate independently checks a WordNFCertificate against
// model without trusting any prover verdict string or asm.WordLevelDecision.
func verifyWordNFCertificate(model *compiler.SemanticModel, cert Certificate) error {
	wf := cert.WordNormalForm
	if wf == nil {
		return fmt.Errorf("word-normal-form: missing payload")
	}
	if !wf.TrapFreeChecked {
		return fmt.Errorf("word-normal-form: trap-free check not attested")
	}
	if len(wf.Claims) == 0 {
		return fmt.Errorf("word-normal-form: certificate carries no claims")
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return err
	}
	theorem := functions[cert.Theorem]
	if theorem == nil || !theorem.Theorem {
		return fmt.Errorf("word-normal-form: unknown theorem %q", cert.Theorem)
	}
	recomputed, err := normalizeWordNFTheorem(model, theorem, functions)
	if err != nil {
		return fmt.Errorf("word-normal-form: independent normalization rejected theorem: %w", err)
	}
	if len(recomputed) != len(wf.Claims) {
		return fmt.Errorf("word-normal-form: claim count mismatch (cert %d, source %d)", len(wf.Claims), len(recomputed))
	}
	for i, want := range recomputed {
		got := wf.Claims[i]
		if !isValidWordNFWidth(got.Width) || got.Width != want.Width || got.ModulusBits != want.ModulusBits || got.Width != got.ModulusBits {
			return fmt.Errorf("word-normal-form: claim %d width mismatch (%d/%d vs %d)", i, got.Width, got.ModulusBits, want.Width)
		}
		if !got.DifferenceZero {
			return fmt.Errorf("word-normal-form: claim %d does not attest difference_zero", i)
		}
		if got.LeftExpr != want.LeftExpr || got.RightExpr != want.RightExpr {
			return fmt.Errorf("word-normal-form: claim %d expression mismatch", i)
		}
		if !slices.Equal(got.Hypotheses, want.Hypotheses) {
			return fmt.Errorf("word-normal-form: claim %d hypotheses mismatch", i)
		}
		if err := verifyCanonicalPolyTerms(got.NormalForm, got.Width); err != nil {
			return fmt.Errorf("word-normal-form: claim %d invalid normal form: %w", i, err)
		}
		if !slices.Equal(got.NormalForm, want.NormalForm) {
			return fmt.Errorf("word-normal-form: claim %d normal form does not match independent polynomial reduction mod 2^%d", i, want.Width)
		}
		if len(got.Steps) == 0 || !slices.Equal(got.Steps, want.Steps) {
			return fmt.Errorf("word-normal-form: claim %d rewrite steps do not match independent derivation", i)
		}
	}
	return nil
}

func verifyCanonicalPolyTerms(terms []WordPolyTerm, width int) error {
	if !isValidWordNFWidth(width) {
		return fmt.Errorf("unsupported width %d", width)
	}
	mod := new(big.Int).Lsh(big.NewInt(1), uint(width))
	for i, term := range terms {
		if i > 0 && terms[i-1].Monomial >= term.Monomial {
			return fmt.Errorf("monomials not strictly sorted at index %d", i)
		}
		if term.CoeffHex == "" || term.CoeffHex == "0" {
			return fmt.Errorf("zero or empty coefficient at index %d", i)
		}
		c, ok := new(big.Int).SetString(term.CoeffHex, 16)
		if !ok || c.Sign() <= 0 || c.Cmp(mod) >= 0 || c.Text(16) != term.CoeffHex {
			return fmt.Errorf("non-canonical coefficient %q for width %d", term.CoeffHex, width)
		}
	}
	return nil
}

// wordAtomTable interns opaque symbolic atoms (parameters, widenings,
// truncations, logical right shifts, AC bitwise terms) with injective,
// evaluation-order-independent structural keys so no two distinct semantic
// atoms can ever collide in a polynomial monomial.
type wordAtomTable struct {
	keyToID  map[string]int
	idToKey  []string // 1-indexed unique order-independent structural key
	idToDisp []string // 1-indexed balanced-paren display string (no top-level '*')
	idParam  []string // non-empty iff this atom is literally a theorem parameter
	idDeps   []map[string]bool
}

func newWordAtomTable() *wordAtomTable {
	return &wordAtomTable{
		keyToID:  map[string]int{},
		idToKey:  []string{""},
		idToDisp: []string{""},
		idParam:  []string{""},
		idDeps:   []map[string]bool{nil},
	}
}

func (a *wordAtomTable) intern(structKey, display, paramName string, deps map[string]bool) int {
	if id, ok := a.keyToID[structKey]; ok {
		return id
	}
	id := len(a.idToKey)
	a.keyToID[structKey] = id
	a.idToKey = append(a.idToKey, structKey)
	a.idToDisp = append(a.idToDisp, display)
	a.idParam = append(a.idParam, paramName)
	cloned := make(map[string]bool, len(deps))
	for k, v := range deps {
		if v {
			cloned[k] = true
		}
	}
	a.idDeps = append(a.idDeps, cloned)
	return id
}

func (a *wordAtomTable) internParam(name string, t wordIntType) int {
	key := fmt.Sprintf("P(%d:%t:%d:%s)", t.width, t.signed, len(name), name)
	return a.intern(key, name, name, map[string]bool{name: true})
}

func (a *wordAtomTable) encodeMonomial(ids []int) string {
	if len(ids) == 0 {
		return ""
	}
	sorted := slices.Clone(ids)
	sort.Slice(sorted, func(i, j int) bool {
		return a.idToKey[sorted[i]] < a.idToKey[sorted[j]]
	})
	var b strings.Builder
	for i, id := range sorted {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Itoa(id))
	}
	return b.String()
}

func (a *wordAtomTable) decodeMonomial(key string) []int {
	if key == "" {
		return nil
	}
	parts := strings.Split(key, ",")
	ids := make([]int, len(parts))
	for i, p := range parts {
		id, _ := strconv.Atoi(p)
		ids[i] = id
	}
	return ids
}

func (a *wordAtomTable) multiplyMonomialKeys(ka, kb string) string {
	if ka == "" {
		return kb
	}
	if kb == "" {
		return ka
	}
	ia := a.decodeMonomial(ka)
	ib := a.decodeMonomial(kb)
	all := make([]int, 0, len(ia)+len(ib))
	all = append(all, ia...)
	all = append(all, ib...)
	return a.encodeMonomial(all)
}

func (a *wordAtomTable) monomialStructKey(key string) string {
	if key == "" {
		return "1"
	}
	ids := a.decodeMonomial(key)
	var b strings.Builder
	fmt.Fprintf(&b, "M%d(", len(ids))
	for i, id := range ids {
		if i > 0 {
			b.WriteByte(',')
		}
		sk := a.idToKey[id]
		fmt.Fprintf(&b, "%d:%s", len(sk), sk)
	}
	b.WriteByte(')')
	return b.String()
}

func (a *wordAtomTable) monomialDisplay(key string) string {
	if key == "" {
		return ""
	}
	ids := a.decodeMonomial(key)
	disps := make([]string, len(ids))
	for i, id := range ids {
		disps[i] = a.idToDisp[id]
	}
	sort.Strings(disps)
	return strings.Join(disps, "*")
}

// wordPoly is Σ terms[monomialIDKey] * monomial (mod 2^width), exact over big.Int.
// Every key in terms is a comma-separated list of interned atom IDs sorted by
// their order-independent structural keys ("" denotes the constant term 1).
type wordPoly struct {
	atoms *wordAtomTable
	width int
	mod   *big.Int
	mask  *big.Int
	terms map[string]*big.Int
}

func newWordPoly(atoms *wordAtomTable, width int) *wordPoly {
	mod := new(big.Int).Lsh(big.NewInt(1), uint(width))
	mask := new(big.Int).Sub(mod, big.NewInt(1))
	return &wordPoly{
		atoms: atoms,
		width: width,
		mod:   mod,
		mask:  mask,
		terms: map[string]*big.Int{},
	}
}

func constWordPoly(atoms *wordAtomTable, width int, v *big.Int) *wordPoly {
	p := newWordPoly(atoms, width)
	r := new(big.Int).And(v, p.mask)
	if r.Sign() != 0 {
		p.terms[""] = r
	}
	return p
}

func atomWordPoly(atoms *wordAtomTable, width int, atomID int) *wordPoly {
	p := newWordPoly(atoms, width)
	p.terms[atoms.encodeMonomial([]int{atomID})] = big.NewInt(1)
	return p
}

func (p *wordPoly) isZero() bool { return len(p.terms) == 0 }

func (p *wordPoly) isConst() (*big.Int, bool) {
	if len(p.terms) == 0 {
		return big.NewInt(0), true
	}
	if len(p.terms) == 1 {
		if c, ok := p.terms[""]; ok {
			return new(big.Int).Set(c), true
		}
	}
	return nil, false
}

// singleParam returns (paramName, true) iff p is identically 1 * param(paramName).
func (p *wordPoly) singleParam() (string, bool) {
	if len(p.terms) != 1 {
		return "", false
	}
	for m, c := range p.terms {
		if m == "" || c.Cmp(big.NewInt(1)) != 0 {
			return "", false
		}
		ids := p.atoms.decodeMonomial(m)
		if len(ids) == 1 && p.atoms.idParam[ids[0]] != "" {
			return p.atoms.idParam[ids[0]], true
		}
	}
	return "", false
}

func (p *wordPoly) mentionedParams() map[string]bool {
	out := map[string]bool{}
	for m := range p.terms {
		for _, id := range p.atoms.decodeMonomial(m) {
			for name := range p.atoms.idDeps[id] {
				out[name] = true
			}
		}
	}
	return out
}

func (p *wordPoly) mentionsParam(name string) bool {
	for m := range p.terms {
		for _, id := range p.atoms.decodeMonomial(m) {
			if p.atoms.idDeps[id][name] {
				return true
			}
		}
	}
	return false
}

func (p *wordPoly) clone() *wordPoly {
	out := &wordPoly{
		atoms: p.atoms,
		width: p.width,
		mod:   p.mod,
		mask:  p.mask,
		terms: make(map[string]*big.Int, len(p.terms)),
	}
	for m, c := range p.terms {
		out.terms[m] = new(big.Int).Set(c)
	}
	return out
}

func (p *wordPoly) add(q *wordPoly) *wordPoly {
	out := p.clone()
	for m, c := range q.terms {
		sum := new(big.Int).Set(c)
		if prev, ok := out.terms[m]; ok {
			sum.Add(sum, prev)
		}
		sum.And(sum, out.mask)
		if sum.Sign() == 0 {
			delete(out.terms, m)
		} else {
			out.terms[m] = sum
		}
	}
	return out
}

func (p *wordPoly) neg() *wordPoly {
	out := newWordPoly(p.atoms, p.width)
	for m, c := range p.terms {
		n := new(big.Int).Sub(out.mod, c)
		n.And(n, out.mask)
		if n.Sign() != 0 {
			out.terms[m] = n
		}
	}
	return out
}

func (p *wordPoly) sub(q *wordPoly) *wordPoly {
	return p.add(q.neg())
}

func (p *wordPoly) bitNot() *wordPoly {
	// Two's complement identity in Z / 2^w Z: ^x == (2^w - 1) - x == -x - 1 (mod 2^w).
	return p.neg().sub(constWordPoly(p.atoms, p.width, big.NewInt(1)))
}

func (p *wordPoly) mul(q *wordPoly) (*wordPoly, bool) {
	out := newWordPoly(p.atoms, p.width)
	for ma, ca := range p.terms {
		for mb, cb := range q.terms {
			m := p.atoms.multiplyMonomialKeys(ma, mb)
			prod := new(big.Int).Mul(ca, cb)
			if prev, ok := out.terms[m]; ok {
				prod.Add(prod, prev)
			}
			prod.And(prod, out.mask)
			if prod.Sign() == 0 {
				delete(out.terms, m)
			} else {
				out.terms[m] = prod
				if len(out.terms) > wordNFMaxMonomials {
					return nil, false
				}
			}
		}
	}
	return out, true
}

// structKey returns a canonical, injective, evaluation-order-independent key
// for p used to intern compound atoms and sort AC bitwise operands.
func (p *wordPoly) structKey() string {
	type entry struct {
		sk   string
		chex string
	}
	entries := make([]entry, 0, len(p.terms))
	for m, c := range p.terms {
		entries = append(entries, entry{
			sk:   p.atoms.monomialStructKey(m),
			chex: c.Text(16),
		})
	}
	sort.Slice(entries, func(i, j int) bool {
		return entries[i].sk < entries[j].sk
	})
	var b strings.Builder
	fmt.Fprintf(&b, "W%d[", p.width)
	for i, e := range entries {
		if i > 0 {
			b.WriteByte('+')
		}
		fmt.Fprintf(&b, "%s*%s", e.chex, e.sk)
	}
	b.WriteByte(']')
	return b.String()
}

func (p *wordPoly) toTerms() ([]WordPolyTerm, error) {
	out := make([]WordPolyTerm, 0, len(p.terms))
	seen := make(map[string]bool, len(p.terms))
	for m, c := range p.terms {
		disp := p.atoms.monomialDisplay(m)
		if seen[disp] {
			return nil, fmt.Errorf("word-normal-form: display monomial collision on %q", disp)
		}
		seen[disp] = true
		out = append(out, WordPolyTerm{
			Monomial: disp,
			CoeffHex: c.Text(16),
		})
	}
	sort.Slice(out, func(i, j int) bool {
		return out[i].Monomial < out[j].Monomial
	})
	return out, nil
}

func (p *wordPoly) canonicalString() string {
	terms, err := p.toTerms()
	if err != nil {
		return p.structKey()
	}
	if len(terms) == 0 {
		return "0"
	}
	parts := make([]string, len(terms))
	for i, t := range terms {
		if t.Monomial == "" {
			parts[i] = "0x" + t.CoeffHex
		} else if t.CoeffHex == "1" {
			parts[i] = t.Monomial
		} else {
			parts[i] = "0x" + t.CoeffHex + "*" + t.Monomial
		}
	}
	return strings.Join(parts, " + ")
}

type wordNFVal struct {
	typ  wordIntType
	poly *wordPoly
	// bitKind tracks canonical flattened AC bitwise expressions ("xor", "and", "or")
	// on unsigned values so nested bitwise identities like (x ^ y) ^ y == x cancel cleanly.
	bitKind     string
	bitConst    *big.Int
	bitOperands []*wordNFVal
}

func (v *wordNFVal) structKey() string {
	return fmt.Sprintf("%s:%s", v.typ.String(), v.poly.structKey())
}

type wordGlobalConst struct {
	typ wordIntType
	val *big.Int
}

type wordNFContext struct {
	tc        *typechecker.TypeChecker
	functions map[string]*ast.FunctionStatement
	globals   map[string]wordGlobalConst
	params    map[string]wordIntType // theorem parameter name -> exact type
	locals    map[string]*wordNFVal  // lexical locals (always shadow params & subst)
	subst     map[string]*wordNFVal  // equality hypotheses: theorem param -> replacement
	atoms     *wordAtomTable
	inlining  map[string]bool
	steps     []WordRewriteStep
	depth     int
}

func normalizeWordNFTheorem(model *compiler.SemanticModel, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) ([]WordNFClaim, error) {
	if theorem.Body == nil {
		return nil, fmt.Errorf("word-normal-form: theorem has no body")
	}
	if theorem.Receiver != nil || len(theorem.TypeParams) != 0 || theorem.ExternSymbol != "" || theorem.AsmBacked || theorem.Kernel {
		return nil, fmt.Errorf("word-normal-form: theorem %s has unsupported declaration modifiers", theorem.Name.Value)
	}
	params := map[string]wordIntType{}
	for _, p := range theorem.Parameters {
		if p == nil || p.Name == nil || p.Type == nil {
			return nil, fmt.Errorf("word-normal-form: malformed theorem parameter")
		}
		typ := model.TypeChecker.ParseTypeExpression(p.Type)
		wt, ok := parseWordIntType(typ)
		if !ok {
			return nil, fmt.Errorf("word-normal-form: parameter %s type %s is not an unrefined fixed-width integer", p.Name.Value, p.Type.String())
		}
		if _, dup := params[p.Name.Value]; dup {
			return nil, fmt.Errorf("word-normal-form: duplicate parameter %s", p.Name.Value)
		}
		params[p.Name.Value] = wt
	}

	globals := collectImmutableWordGlobals(model.Tree.Root, model.TypeChecker)

	ctx := &wordNFContext{
		tc:        model.TypeChecker,
		functions: functions,
		globals:   globals,
		params:    params,
		locals:    map[string]*wordNFVal{},
		subst:     map[string]*wordNFVal{},
		atoms:     newWordAtomTable(),
		inlining:  map[string]bool{},
	}

	// Unwrap leading block locals before the final Boolean claim expression.
	claimExpr, err := ctx.evalLeadingLocals(theorem.Body)
	if err != nil {
		return nil, err
	}

	return ctx.proveBoolExpr(claimExpr, nil)
}

// collectImmutableWordGlobals gathers ONLY strictly immutable, non-measured,
// non-section, non-target, non-NaN-derived fixed-width integer globals with
// their exact checked width and signedness.
func collectImmutableWordGlobals(root *ast.Program, tc *typechecker.TypeChecker) map[string]wordGlobalConst {
	out := map[string]wordGlobalConst{}
	if root == nil || tc == nil {
		return out
	}
	variable := codegen.VariableGlobalValues(root)
	proofConsts := compiler.ProofConstantGlobals(root, tc)
	for _, stmt := range root.Statements {
		vd, ok := stmt.(*ast.VariableDeclaration)
		if !ok || vd.Name == nil || vd.Value == nil {
			continue
		}
		name := vd.Name.Value
		if variable[name] || vd.Measured != nil || vd.Section != "" || vd.Threadgroup {
			continue
		}
		if _, isTarget := typechecker.TargetConstantCall(vd.Value); isTarget {
			continue
		}
		checked := tc.Env().CheckedDeclarationType(vd)
		gt, ok := parseWordIntType(checked)
		if !ok {
			continue
		}
		if gt.width <= 64 {
			pc, exists := proofConsts[name]
			if !exists {
				continue
			}
			pct, ok := parseWordIntName(pc.Type)
			if !ok || pct != gt {
				continue
			}
			out[name] = wordGlobalConst{
				typ: gt,
				val: new(big.Int).SetUint64(pc.Value),
			}
			continue
		}
		if gt.width == 128 && !gt.signed {
			if n, ok := parsePureU128GlobalLiteral(vd.Value); ok {
				out[name] = wordGlobalConst{
					typ: gt,
					val: n,
				}
			}
		}
	}
	return out
}

func parsePureU128GlobalLiteral(expr ast.Expression) (*big.Int, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return new(big.Int).SetUint64(e.Magnitude()), true
	case *ast.InvocationExpression:
		if e.CheckedBinding != ast.CallIntrinsic || e.ResolvedMethod != "" || len(e.Arguments) != 1 {
			return nil, false
		}
		id, ok := e.Function.(*ast.Identifier)
		if !ok || id.Value != "u128" {
			return nil, false
		}
		if lit, ok := e.Arguments[0].(*ast.IntegerLiteral); ok {
			return new(big.Int).SetUint64(lit.Magnitude()), true
		}
	}
	return nil, false
}

func (c *wordNFContext) checkedDeclType(vd *ast.VariableDeclaration) (wordIntType, error) {
	if vd == nil || vd.Name == nil || vd.Value == nil {
		return wordIntType{}, fmt.Errorf("word-normal-form: local declaration requires a name and initializer")
	}
	if vd.Measured != nil || vd.Section != "" || vd.Threadgroup {
		return wordIntType{}, fmt.Errorf("word-normal-form: unsupported storage modifier on local %s", vd.Name.Value)
	}
	var fromEnv wordIntType
	hasEnv := false
	if checked := c.tc.Env().CheckedDeclarationType(vd); checked != nil {
		wt, ok := parseWordIntType(checked)
		if !ok {
			return wordIntType{}, fmt.Errorf("word-normal-form: local %s has unsupported type %s", vd.Name.Value, checked.String())
		}
		fromEnv, hasEnv = wt, true
	}
	if vd.Type != nil {
		parsed := c.tc.ParseTypeExpression(vd.Type)
		wt, ok := parseWordIntType(parsed)
		if !ok {
			return wordIntType{}, fmt.Errorf("word-normal-form: local %s declared type %s is not an unrefined fixed-width integer", vd.Name.Value, vd.Type.String())
		}
		if hasEnv && wt != fromEnv {
			return wordIntType{}, fmt.Errorf("word-normal-form: local %s type mismatch (%s vs %s)", vd.Name.Value, wt, fromEnv)
		}
		return wt, nil
	}
	if hasEnv {
		return fromEnv, nil
	}
	return wordIntType{}, fmt.Errorf("word-normal-form: cannot determine checked type of local %s", vd.Name.Value)
}

func (c *wordNFContext) evalLeadingLocals(expr ast.Expression) (ast.Expression, error) {
	be, ok := expr.(*ast.BlockExpression)
	if !ok || be.Block == nil {
		return expr, nil
	}
	stmts := be.Block.Statements
	if len(stmts) == 0 {
		return nil, fmt.Errorf("word-normal-form: empty block")
	}
	for _, stmt := range stmts[:len(stmts)-1] {
		vd, ok := stmt.(*ast.VariableDeclaration)
		if !ok {
			return nil, fmt.Errorf("word-normal-form: unsupported statement %T in theorem body", stmt)
		}
		targetTyp, err := c.checkedDeclType(vd)
		if err != nil {
			return nil, err
		}
		val, err := c.evalExpr(vd.Value, nil)
		if err != nil {
			return nil, err
		}
		val, err = c.widenTo(val, targetTyp)
		if err != nil {
			return nil, err
		}
		c.locals[vd.Name.Value] = val
		c.steps = append(c.steps, WordRewriteStep{
			Rule: "inline-local",
			From: vd.Name.Value,
			To:   val.poly.canonicalString(),
		})
	}
	last, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement)
	if !ok || last.Expression == nil || last.Discard {
		return nil, fmt.Errorf("word-normal-form: block must end with a value expression")
	}
	return c.evalLeadingLocals(last.Expression)
}

func (c *wordNFContext) proveBoolExpr(expr ast.Expression, hyps []string) ([]WordNFClaim, error) {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		savedLocals := maps.Clone(c.locals)
		inner, err := c.evalLeadingLocals(e)
		if err != nil {
			c.locals = savedLocals
			return nil, err
		}
		claims, err := c.proveBoolExpr(inner, hyps)
		c.locals = savedLocals
		return claims, err

	case *ast.InfixExpression:
		if _, isOp := c.tc.OperatorCallee(e.Token); isOp {
			return nil, fmt.Errorf("word-normal-form: custom operator %q is not supported", e.Operator)
		}
		switch e.Operator {
		case "&&":
			leftClaims, err := c.proveBoolExpr(e.Left, hyps)
			if err != nil {
				return nil, err
			}
			rightClaims, err := c.proveBoolExpr(e.Right, hyps)
			if err != nil {
				return nil, err
			}
			return append(leftClaims, rightClaims...), nil
		case "||":
			// Handle equality hypothesis !(a == b) || claim or (a != b) || claim.
			if eqExpr, ok := extractNegatedEquality(e.Left); ok {
				return c.proveUnderEquality(eqExpr, e.Right, hyps)
			}
			return nil, fmt.Errorf("word-normal-form: unsupported disjunction %s", e.String())
		case "==":
			claim, err := c.proveEquality(e, hyps)
			if err != nil {
				return nil, err
			}
			return []WordNFClaim{claim}, nil
		default:
			return nil, fmt.Errorf("word-normal-form: unsupported claim operator %q", e.Operator)
		}

	default:
		return nil, fmt.Errorf("word-normal-form: unsupported claim expression %T", expr)
	}
}

func extractNegatedEquality(expr ast.Expression) (*ast.InfixExpression, bool) {
	switch e := expr.(type) {
	case *ast.PrefixExpression:
		if e.Operator == "!" {
			if eq, ok := e.Right.(*ast.InfixExpression); ok && eq.Operator == "==" {
				return eq, true
			}
		}
	case *ast.InfixExpression:
		if e.Operator == "!=" {
			return e, true
		}
	}
	return nil, false
}

func (c *wordNFContext) checkedEqualityType(eq *ast.InfixExpression) (wordIntType, error) {
	if _, isOp := c.tc.OperatorCallee(eq.Token); isOp {
		return wordIntType{}, fmt.Errorf("word-normal-form: custom equality operator is not supported")
	}
	if expTyp, ok := c.tc.ExpressionTypeAt(eq.Token); !ok {
		return wordIntType{}, fmt.Errorf("word-normal-form: missing checked type for equality %s", eq.String())
	} else if _, isBool := expTyp.(*typechecker.BoolType); !isBool {
		return wordIntType{}, fmt.Errorf("word-normal-form: equality %s has non-Bool type %s", eq.String(), expTyp.String())
	}
	arithName, ok := c.tc.ArithmeticType(eq.Token)
	if !ok {
		return wordIntType{}, fmt.Errorf("word-normal-form: equality %s is not a fixed-width integer comparison", eq.String())
	}
	cmpTyp, ok := parseWordIntName(arithName)
	if !ok {
		return wordIntType{}, fmt.Errorf("word-normal-form: equality %s operand type %q is not an unrefined fixed-width integer", eq.String(), arithName)
	}
	return cmpTyp, nil
}

func (c *wordNFContext) proveUnderEquality(eqExpr *ast.InfixExpression, body ast.Expression, hyps []string) ([]WordNFClaim, error) {
	cmpTyp, err := c.checkedEqualityType(eqExpr)
	if err != nil {
		return nil, err
	}
	lv, err := c.evalExpr(eqExpr.Left, nil)
	if err != nil {
		return nil, err
	}
	lv, err = c.widenTo(lv, cmpTyp)
	if err != nil {
		return nil, err
	}
	rv, err := c.evalExpr(eqExpr.Right, nil)
	if err != nil {
		return nil, err
	}
	rv, err = c.widenTo(rv, cmpTyp)
	if err != nil {
		return nil, err
	}

	// Orient equality strictly on the evaluated polynomials: only when one side
	// reduces to a single unshadowed theorem parameter p of the exact same type
	// and p does not appear in the other side. Because c.locals always shadows
	// c.subst, a shadowed local can never trigger or read a parameter subst.
	var targetName string
	var replacement *wordNFVal
	if p, ok := lv.poly.singleParam(); ok && c.params[p] == cmpTyp && !rv.poly.mentionsParam(p) {
		targetName, replacement = p, rv
	} else if p, ok := rv.poly.singleParam(); ok && c.params[p] == cmpTyp && !lv.poly.mentionsParam(p) {
		targetName, replacement = p, lv
	} else {
		return nil, fmt.Errorf("word-normal-form: equality hypothesis %s == %s cannot be oriented as a sound parameter substitution", eqExpr.Left.String(), eqExpr.Right.String())
	}

	prev, hadPrev := c.subst[targetName]
	c.subst[targetName] = replacement
	defer func() {
		if hadPrev {
			c.subst[targetName] = prev
		} else {
			delete(c.subst, targetName)
		}
	}()

	nextHyps := append(slices.Clone(hyps), eqExpr.Left.String()+" == "+eqExpr.Right.String())
	return c.proveBoolExpr(body, nextHyps)
}

func (c *wordNFContext) proveEquality(eqExpr *ast.InfixExpression, hyps []string) (WordNFClaim, error) {
	cmpTyp, err := c.checkedEqualityType(eqExpr)
	if err != nil {
		return WordNFClaim{}, err
	}
	baseSteps := slices.Clone(c.steps)
	c.steps = nil
	lv, err := c.evalExpr(eqExpr.Left, nil)
	if err != nil {
		c.steps = baseSteps
		return WordNFClaim{}, err
	}
	lv, err = c.widenTo(lv, cmpTyp)
	if err != nil {
		c.steps = baseSteps
		return WordNFClaim{}, err
	}
	leftSteps := slices.Clone(c.steps)
	c.steps = nil
	rv, err := c.evalExpr(eqExpr.Right, nil)
	if err != nil {
		c.steps = baseSteps
		return WordNFClaim{}, err
	}
	rv, err = c.widenTo(rv, cmpTyp)
	if err != nil {
		c.steps = baseSteps
		return WordNFClaim{}, err
	}
	rightSteps := slices.Clone(c.steps)
	c.steps = baseSteps

	if lv.typ != cmpTyp || rv.typ != cmpTyp {
		return WordNFClaim{}, fmt.Errorf("word-normal-form: operand type mismatch %s vs %s (expected %s)", lv.typ, rv.typ, cmpTyp)
	}
	diff := lv.poly.sub(rv.poly)
	if !diff.isZero() {
		return WordNFClaim{}, fmt.Errorf("word-normal-form: LHS (%s) != RHS (%s) mod 2^%d (diff = %s)",
			lv.poly.canonicalString(), rv.poly.canonicalString(), cmpTyp.width, diff.canonicalString())
	}
	nfTerms, err := lv.poly.toTerms()
	if err != nil {
		return WordNFClaim{}, err
	}

	allSteps := make([]WordRewriteStep, 0, len(baseSteps)+len(leftSteps)+len(rightSteps)+3)
	allSteps = append(allSteps, baseSteps...)
	allSteps = append(allSteps, leftSteps...)
	allSteps = append(allSteps, WordRewriteStep{
		Rule: "normalize-lhs",
		From: eqExpr.Left.String(),
		To:   lv.poly.canonicalString(),
	})
	allSteps = append(allSteps, rightSteps...)
	allSteps = append(allSteps, WordRewriteStep{
		Rule: "normalize-rhs",
		From: eqExpr.Right.String(),
		To:   rv.poly.canonicalString(),
	})
	allSteps = append(allSteps, WordRewriteStep{
		Rule: "lhs-sub-rhs-mod-2^w",
		From: lv.poly.canonicalString() + " - (" + rv.poly.canonicalString() + ")",
		To:   "0",
	})

	return WordNFClaim{
		Width:          cmpTyp.width,
		ModulusBits:    cmpTyp.width,
		LeftExpr:       eqExpr.Left.String(),
		RightExpr:      eqExpr.Right.String(),
		Hypotheses:     slices.Clone(hyps),
		NormalForm:     nfTerms,
		DifferenceZero: true,
		Steps:          allSteps,
	}, nil
}

// widenTo converts val from its exact checked type to target, enforcing Oak's
// same-signedness widening rule. Unsigned widens by zero-extension and signed
// widens by sign-extension; non-constant widenings produce distinct opaque
// interned atoms so wrapping at the narrower width is NEVER erased.
func (c *wordNFContext) widenTo(val *wordNFVal, target wordIntType) (*wordNFVal, error) {
	if val.typ == target {
		return val, nil
	}
	if val.typ.signed != target.signed || val.typ.width > target.width {
		return nil, fmt.Errorf("word-normal-form: illegal widening from %s to %s", val.typ, target)
	}
	if cv, isConst := val.poly.isConst(); isConst {
		if val.typ.signed {
			sext := signExtendBig(cv, val.typ.width)
			return &wordNFVal{typ: target, poly: constWordPoly(c.atoms, target.width, sext)}, nil
		}
		return &wordNFVal{typ: target, poly: constWordPoly(c.atoms, target.width, cv)}, nil
	}
	tag := "zext"
	if target.signed {
		tag = "sext"
	}
	sk := fmt.Sprintf("%s(%d->%d:%s)", strings.ToUpper(tag), val.typ.width, target.width, val.poly.structKey())
	disp := fmt.Sprintf("%s_%d_%d(%s)", tag, val.typ.width, target.width, val.poly.canonicalString())
	atomID := c.atoms.intern(sk, disp, "", val.poly.mentionedParams())
	return &wordNFVal{
		typ:  target,
		poly: atomWordPoly(c.atoms, target.width, atomID),
	}, nil
}

func (c *wordNFContext) checkedExprIntType(expr ast.Expression) (wordIntType, bool) {
	tok, ok := ast.ExpressionToken(expr)
	if !ok {
		return wordIntType{}, false
	}
	typ, found := c.tc.ExpressionTypeAt(tok)
	if !found {
		return wordIntType{}, false
	}
	return parseWordIntType(typ)
}

func (c *wordNFContext) evalExpr(expr ast.Expression, literalHint *wordIntType) (*wordNFVal, error) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		var et wordIntType
		if typ, found := c.tc.ExpressionTypeAt(e.Token); found {
			wt, ok := parseWordIntType(typ)
			if !ok {
				return nil, fmt.Errorf("word-normal-form: integer literal %s has non-fixed-width type %s", e.Token.Literal, typ.String())
			}
			et = wt
		} else if literalHint != nil {
			et = *literalHint
		} else {
			return nil, fmt.Errorf("word-normal-form: unresolved type for integer literal %q", e.Token.Literal)
		}
		n := new(big.Int).SetUint64(e.Magnitude())
		if !intLiteralFits(n, et) {
			return nil, fmt.Errorf("word-normal-form: literal %s out of range for %s", e.Token.Literal, et)
		}
		return &wordNFVal{typ: et, poly: constWordPoly(c.atoms, et.width, n)}, nil

	case *ast.Identifier:
		var checkedTyp *wordIntType
		if typ, found := c.tc.ExpressionTypeAt(e.Token); found {
			wt, ok := parseWordIntType(typ)
			if !ok {
				return nil, fmt.Errorf("word-normal-form: identifier %s has unsupported type %s", e.Value, typ.String())
			}
			checkedTyp = &wt
		}
		// Lexical lookup order: locals ALWAYS shadow theorem params, subst, and globals.
		if loc, ok := c.locals[e.Value]; ok {
			if checkedTyp != nil && loc.typ != *checkedTyp {
				return nil, fmt.Errorf("word-normal-form: local %s type mismatch (%s vs %s)", e.Value, loc.typ, *checkedTyp)
			}
			return loc, nil
		}
		if pt, ok := c.params[e.Value]; ok {
			if checkedTyp != nil && pt != *checkedTyp {
				return nil, fmt.Errorf("word-normal-form: param %s type mismatch (%s vs %s)", e.Value, pt, *checkedTyp)
			}
			if sub, hasSub := c.subst[e.Value]; hasSub {
				if sub.typ != pt {
					return nil, fmt.Errorf("word-normal-form: subst type mismatch for %s", e.Value)
				}
				c.steps = append(c.steps, WordRewriteStep{
					Rule: "equality-subst",
					From: e.Value,
					To:   sub.poly.canonicalString(),
				})
				return sub, nil
			}
			id := c.atoms.internParam(e.Value, pt)
			return &wordNFVal{typ: pt, poly: atomWordPoly(c.atoms, pt.width, id)}, nil
		}
		if g, ok := c.globals[e.Value]; ok {
			if checkedTyp != nil && g.typ != *checkedTyp {
				return nil, fmt.Errorf("word-normal-form: global %s type mismatch (%s vs %s)", e.Value, g.typ, *checkedTyp)
			}
			return &wordNFVal{typ: g.typ, poly: constWordPoly(c.atoms, g.typ.width, g.val)}, nil
		}
		return nil, fmt.Errorf("word-normal-form: unsupported identifier %q (mutable state, measured constant, or unknown symbol)", e.Value)

	case *ast.PrefixExpression:
		if _, isOp := c.tc.OperatorCallee(e.Token); isOp {
			return nil, fmt.Errorf("word-normal-form: custom prefix operator %q is not supported", e.Operator)
		}
		et, hasET := c.checkedExprIntType(e)
		if arithName, hasArith := c.tc.ArithmeticType(e.Token); hasArith {
			at, ok := parseWordIntName(arithName)
			if !ok {
				return nil, fmt.Errorf("word-normal-form: prefix %q arithmetic type %q is not fixed-width int", e.Operator, arithName)
			}
			if hasET && et != at {
				return nil, fmt.Errorf("word-normal-form: prefix %q type mismatch (%s vs %s)", e.Operator, et, at)
			}
			et, hasET = at, true
		}
		if !hasET {
			if literalHint != nil {
				et, hasET = *literalHint, true
			} else {
				return nil, fmt.Errorf("word-normal-form: unresolved type for prefix %s", e.String())
			}
		}
		switch e.Operator {
		case "-":
			if lit, isLit := e.Right.(*ast.IntegerLiteral); isLit {
				neg := new(big.Int).Neg(new(big.Int).SetUint64(lit.Magnitude()))
				if !intLiteralFits(neg, et) {
					return nil, fmt.Errorf("word-normal-form: literal -%s out of range for %s", lit.Token.Literal, et)
				}
				return &wordNFVal{typ: et, poly: constWordPoly(c.atoms, et.width, neg)}, nil
			}
			rv, err := c.evalExpr(e.Right, nil)
			if err != nil {
				return nil, err
			}
			if rv.typ != et {
				return nil, fmt.Errorf("word-normal-form: unary minus operand type mismatch (%s vs %s)", rv.typ, et)
			}
			return &wordNFVal{typ: et, poly: rv.poly.neg()}, nil
		case "^":
			if et.signed {
				return nil, fmt.Errorf("word-normal-form: bitwise complement requires unsigned integer, got %s", et)
			}
			rv, err := c.evalExpr(e.Right, nil)
			if err != nil {
				return nil, err
			}
			if rv.typ != et {
				return nil, fmt.Errorf("word-normal-form: unary ^ operand type mismatch (%s vs %s)", rv.typ, et)
			}
			return &wordNFVal{typ: et, poly: rv.poly.bitNot()}, nil
		default:
			return nil, fmt.Errorf("word-normal-form: unsupported prefix operator %q", e.Operator)
		}

	case *ast.InfixExpression:
		if _, isOp := c.tc.OperatorCallee(e.Token); isOp {
			return nil, fmt.Errorf("word-normal-form: custom infix operator %q is not supported", e.Operator)
		}
		et, ok := c.checkedExprIntType(e)
		if !ok {
			return nil, fmt.Errorf("word-normal-form: expression %s does not have an unrefined fixed-width integer type", e.String())
		}
		switch e.Operator {
		case "+", "-", "*":
			arithName, hasArith := c.tc.ArithmeticType(e.Token)
			if !hasArith {
				return nil, fmt.Errorf("word-normal-form: missing recorded arithmetic type for %s", e.String())
			}
			at, ok := parseWordIntName(arithName)
			if !ok || at != et {
				return nil, fmt.Errorf("word-normal-form: arithmetic type mismatch on %s (%q vs %s)", e.String(), arithName, et)
			}
			lv, err := c.evalExpr(e.Left, nil)
			if err != nil {
				return nil, err
			}
			lv, err = c.widenTo(lv, et)
			if err != nil {
				return nil, err
			}
			rv, err := c.evalExpr(e.Right, nil)
			if err != nil {
				return nil, err
			}
			rv, err = c.widenTo(rv, et)
			if err != nil {
				return nil, err
			}
			switch e.Operator {
			case "+":
				return &wordNFVal{typ: et, poly: lv.poly.add(rv.poly)}, nil
			case "-":
				return &wordNFVal{typ: et, poly: lv.poly.sub(rv.poly)}, nil
			case "*":
				prod, ok := lv.poly.mul(rv.poly)
				if !ok {
					return nil, fmt.Errorf("word-normal-form: polynomial expansion exceeded %d monomials", wordNFMaxMonomials)
				}
				return &wordNFVal{typ: et, poly: prod}, nil
			}
			return nil, fmt.Errorf("word-normal-form: unsupported arithmetic operator %q", e.Operator)

		case "^", "&", "|":
			if et.signed {
				return nil, fmt.Errorf("word-normal-form: bitwise %q requires unsigned integer, got %s", e.Operator, et)
			}
			lv, err := c.evalExpr(e.Left, nil)
			if err != nil {
				return nil, err
			}
			rv, err := c.evalExpr(e.Right, nil)
			if err != nil {
				return nil, err
			}
			if lv.typ != et || rv.typ != et {
				return nil, fmt.Errorf("word-normal-form: bitwise %q requires same-type operands (%s, %s vs %s)", e.Operator, lv.typ, rv.typ, et)
			}
			return c.evalBitwiseAC(e.Operator, et, lv, rv), nil

		case "<<", ">>":
			if et.signed {
				return nil, fmt.Errorf("word-normal-form: shift %q requires unsigned integer, got %s", e.Operator, et)
			}
			sw, hasSW := c.tc.ShiftWidth(e.Token)
			if !hasSW || sw != et.width {
				return nil, fmt.Errorf("word-normal-form: missing or mismatched shift width on %s", e.String())
			}
			if arithName, hasArith := c.tc.ArithmeticType(e.Token); !hasArith {
				return nil, fmt.Errorf("word-normal-form: missing arithmetic width on shift %s", e.String())
			} else if at, ok := parseWordIntName(arithName); !ok || at != et {
				return nil, fmt.Errorf("word-normal-form: shift arithmetic type mismatch on %s", e.String())
			}
			lv, err := c.evalExpr(e.Left, nil)
			if err != nil {
				return nil, err
			}
			rv, err := c.evalExpr(e.Right, nil)
			if err != nil {
				return nil, err
			}
			if lv.typ != et || rv.typ != et {
				return nil, fmt.Errorf("word-normal-form: shift %q requires same-type unsigned operands (%s, %s vs %s)", e.Operator, lv.typ, rv.typ, et)
			}
			// Only constant in-range shift counts (0 <= k < width) are total.
			kBig, ok := rv.poly.isConst()
			if !ok || kBig.Sign() < 0 || !kBig.IsInt64() || kBig.Int64() >= int64(et.width) {
				return nil, fmt.Errorf("word-normal-form: shift count must be a constant in [0, %d)", et.width)
			}
			k := uint(kBig.Int64())
			if k == 0 {
				return lv, nil
			}
			if e.Operator == "<<" {
				scale := new(big.Int).Lsh(big.NewInt(1), k)
				prod, ok := lv.poly.mul(constWordPoly(c.atoms, et.width, scale))
				if !ok {
					return nil, fmt.Errorf("word-normal-form: shift scaling overflowed monomials")
				}
				return &wordNFVal{typ: et, poly: prod}, nil
			}
			// Logical unsigned right shift by constant k in [1, width).
			if lc, ok := lv.poly.isConst(); ok {
				return &wordNFVal{typ: et, poly: constWordPoly(c.atoms, et.width, new(big.Int).Rsh(lc, k))}, nil
			}
			sk := fmt.Sprintf("LSHR(%d,%d:%s)", et.width, k, lv.poly.structKey())
			disp := fmt.Sprintf("lshr_%d(%s,%d)", et.width, lv.poly.canonicalString(), k)
			atomID := c.atoms.intern(sk, disp, "", lv.poly.mentionedParams())
			return &wordNFVal{typ: et, poly: atomWordPoly(c.atoms, et.width, atomID)}, nil

		default:
			// Explicitly reject /, %, comparisons, etc. so trapping or
			// non-algebraic operations always fail closed.
			return nil, fmt.Errorf("word-normal-form: unsupported or potentially trapping operator %q", e.Operator)
		}

	case *ast.InvocationExpression:
		return c.evalInvocation(e)

	case *ast.BlockExpression:
		et, ok := c.checkedExprIntType(e)
		if !ok {
			return nil, fmt.Errorf("word-normal-form: block expression does not have an unrefined fixed-width integer type")
		}
		saved := maps.Clone(c.locals)
		inner, err := c.evalLeadingLocals(e)
		if err != nil {
			c.locals = saved
			return nil, err
		}
		val, err := c.evalExpr(inner, nil)
		c.locals = saved
		if err != nil {
			return nil, err
		}
		return c.widenTo(val, et)

	default:
		return nil, fmt.Errorf("word-normal-form: unsupported expression %T (%s)", expr, expr.String())
	}
}

func (c *wordNFContext) evalInvocation(e *ast.InvocationExpression) (*wordNFVal, error) {
	if e.ResolvedMethod != "" {
		return nil, fmt.Errorf("word-normal-form: method call %q is not supported", e.ResolvedMethod)
	}
	if _, isRef := c.tc.RefinedConstruction(e.Token); isRef || e.CheckedBinding == ast.CallRefinement {
		return nil, fmt.Errorf("word-normal-form: trapping refinement construction %s is not supported", e.String())
	}
	if _, isReinterp := c.tc.ReinterpretationAt(e.Token); isReinterp {
		return nil, fmt.Errorf("word-normal-form: reinterpretation call %s is not supported", e.String())
	}
	if _, isLayout := c.tc.LayoutQueryAt(e.Token); isLayout {
		return nil, fmt.Errorf("word-normal-form: layout query %s is not supported", e.String())
	}
	id, ok := e.Function.(*ast.Identifier)
	if !ok {
		return nil, fmt.Errorf("word-normal-form: unsupported call target %s", e.Function.String())
	}
	et, ok := c.checkedExprIntType(e)
	if !ok {
		return nil, fmt.Errorf("word-normal-form: call %s does not return an unrefined fixed-width integer", e.String())
	}

	switch e.CheckedBinding {
	case ast.CallIntrinsic:
		// 1. Primitive integer constructor / widening: u8(x)..u128(x), i8(x)..i64(x).
		if castTyp, isInt := parseWordIntName(id.Value); isInt && len(e.Arguments) == 1 {
			if castTyp != et {
				return nil, fmt.Errorf("word-normal-form: cast type %s does not match checked type %s", castTyp, et)
			}
			// Direct literal or negated literal inside constructor (e.g. u64(0), i8(-128)).
			if _, isLit := e.Arguments[0].(*ast.IntegerLiteral); isLit {
				return c.evalExpr(e.Arguments[0], &castTyp)
			}
			if neg, isNeg := e.Arguments[0].(*ast.PrefixExpression); isNeg && neg.Operator == "-" {
				if _, isLit := neg.Right.(*ast.IntegerLiteral); isLit {
					return c.evalExpr(neg, &castTyp)
				}
			}
			inner, err := c.evalExpr(e.Arguments[0], nil)
			if err != nil {
				return nil, err
			}
			return c.widenTo(inner, castTyp)
		}

		// 2. Total integer-to-integer conversions: {target}_bits_{source} and {target}_trunc_{source}.
		if targetName, op, sourceName, isConv := typechecker.ConversionParts(id.Value); isConv && len(e.Arguments) == 1 {
			targetTyp, okT := parseWordIntName(targetName)
			sourceTyp, okS := parseWordIntName(sourceName)
			if !okT || !okS || targetTyp != et {
				return nil, fmt.Errorf("word-normal-form: unsupported conversion %q", id.Value)
			}
			switch op {
			case "bits":
				if sourceTyp.width != targetTyp.width {
					return nil, fmt.Errorf("word-normal-form: bits conversion width mismatch in %q", id.Value)
				}
				inner, err := c.evalExpr(e.Arguments[0], nil)
				if err != nil {
					return nil, err
				}
				if inner.typ != sourceTyp {
					return nil, fmt.Errorf("word-normal-form: %s operand type %s != %s", id.Value, inner.typ, sourceTyp)
				}
				// Same bit pattern mod 2^w, updated signedness; drop AC bitwise metadata across sign change.
				return &wordNFVal{typ: targetTyp, poly: inner.poly}, nil

			case "trunc":
				if targetTyp.width >= sourceTyp.width || targetTyp.signed != sourceTyp.signed {
					return nil, fmt.Errorf("word-normal-form: invalid trunc conversion %q", id.Value)
				}
				inner, err := c.evalExpr(e.Arguments[0], nil)
				if err != nil {
					return nil, err
				}
				if inner.typ != sourceTyp {
					return nil, fmt.Errorf("word-normal-form: %s operand type %s != %s", id.Value, inner.typ, sourceTyp)
				}
				if cv, isConst := inner.poly.isConst(); isConst {
					return &wordNFVal{typ: targetTyp, poly: constWordPoly(c.atoms, targetTyp.width, cv)}, nil
				}
				sk := fmt.Sprintf("TRUNC(%s->%s:%s)", sourceTyp, targetTyp, inner.poly.structKey())
				disp := fmt.Sprintf("trunc_%s_%s(%s)", targetTyp, sourceTyp, inner.poly.canonicalString())
				atomID := c.atoms.intern(sk, disp, "", inner.poly.mentionedParams())
				return &wordNFVal{typ: targetTyp, poly: atomWordPoly(c.atoms, targetTyp.width, atomID)}, nil
			}
		}

		return nil, fmt.Errorf("word-normal-form: unsupported or potentially trapping intrinsic %q", id.Value)

	case ast.CallPackageBinding:
		// Guard against local/param shadowing (even though CheckedBinding already distinguishes CallValue).
		if _, isLocal := c.locals[id.Value]; isLocal {
			return nil, fmt.Errorf("word-normal-form: local %q shadows package function", id.Value)
		}
		if _, isParam := c.params[id.Value]; isParam {
			return nil, fmt.Errorf("word-normal-form: param %q shadows package function", id.Value)
		}
		callee := c.functions[id.Value]
		if callee == nil || callee.Body == nil || callee.Theorem || callee.Receiver != nil ||
			len(callee.TypeParams) != 0 || callee.ExternSymbol != "" || callee.AsmBacked ||
			callee.Kernel || len(callee.Effects) != 0 || callee.ReturnType == nil ||
			len(callee.Parameters) != len(e.Arguments) {
			return nil, fmt.Errorf("word-normal-form: callee %q is not a pure fixed-width helper", id.Value)
		}
		if c.inlining[id.Value] {
			return nil, fmt.Errorf("word-normal-form: recursive call to %q is not supported", id.Value)
		}
		if c.depth >= wordNFMaxInlineDepth {
			return nil, fmt.Errorf("word-normal-form: inline depth limit exceeded at %s", id.Value)
		}
		retTyp, ok := parseWordIntType(c.tc.ParseTypeExpression(callee.ReturnType))
		if !ok || retTyp != et {
			return nil, fmt.Errorf("word-normal-form: callee %q return type mismatch", id.Value)
		}
		argVals := make([]*wordNFVal, len(e.Arguments))
		for i, arg := range e.Arguments {
			paramTyp, ok := parseWordIntType(c.tc.ParseTypeExpression(callee.Parameters[i].Type))
			if !ok {
				return nil, fmt.Errorf("word-normal-form: callee %s parameter %d is not an unrefined fixed-width int", id.Value, i)
			}
			v, err := c.evalExpr(arg, nil)
			if err != nil {
				return nil, err
			}
			v, err = c.widenTo(v, paramTyp)
			if err != nil {
				return nil, err
			}
			argVals[i] = v
		}

		c.inlining[id.Value] = true
		defer delete(c.inlining, id.Value)

		subCtx := &wordNFContext{
			tc:        c.tc,
			functions: c.functions,
			globals:   c.globals,
			params:    map[string]wordIntType{},
			locals:    map[string]*wordNFVal{},
			subst:     map[string]*wordNFVal{},
			atoms:     c.atoms,
			inlining:  c.inlining,
			depth:     c.depth + 1,
		}
		for i, p := range callee.Parameters {
			subCtx.locals[p.Name.Value] = argVals[i]
		}
		bodyExpr, err := subCtx.evalLeadingLocals(callee.Body)
		if err != nil {
			return nil, err
		}
		// Evaluate callee body at its OWN exact return type (never caller's context width!).
		res, err := subCtx.evalExpr(bodyExpr, nil)
		if err != nil {
			return nil, err
		}
		res, err = subCtx.widenTo(res, retTyp)
		if err != nil {
			return nil, err
		}
		c.steps = append(c.steps, subCtx.steps...)
		return res, nil

	default:
		return nil, fmt.Errorf("word-normal-form: unsupported call binding for %q", id.Value)
	}
}

// evalBitwiseAC normalizes unsigned associative-commutative bitwise expressions
// (^, &, |) with exact constant folding, self-cancellation (x ^ x = 0),
// idempotence (x & x = x, x | x = x), absorbing/identity elements, and
// order-independent canonical operand sorting.
func (c *wordNFContext) evalBitwiseAC(op string, typ wordIntType, lv, rv *wordNFVal) *wordNFVal {
	width := typ.width
	kind := map[string]string{"^": "xor", "&": "and", "|": "or"}[op]
	mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(width)), big.NewInt(1))

	var constVal *big.Int
	switch kind {
	case "xor", "or":
		constVal = big.NewInt(0)
	case "and":
		constVal = new(big.Int).Set(mask)
	}

	var flat []*wordNFVal
	collect := func(v *wordNFVal) {
		if cv, isC := v.poly.isConst(); isC {
			switch kind {
			case "xor":
				constVal.Xor(constVal, cv)
			case "and":
				constVal.And(constVal, cv)
			case "or":
				constVal.Or(constVal, cv)
			}
			constVal.And(constVal, mask)
			return
		}
		if v.bitKind == kind && v.typ == typ {
			switch kind {
			case "xor":
				constVal.Xor(constVal, v.bitConst)
			case "and":
				constVal.And(constVal, v.bitConst)
			case "or":
				constVal.Or(constVal, v.bitConst)
			}
			constVal.And(constVal, mask)
			flat = append(flat, v.bitOperands...)
			return
		}
		flat = append(flat, v)
	}
	collect(lv)
	collect(rv)

	// Absorbing elements: x & 0 == 0, x | all_ones == all_ones.
	// Sound because lv and rv have already been proved trap-free.
	if kind == "and" && constVal.Sign() == 0 {
		return &wordNFVal{typ: typ, poly: constWordPoly(c.atoms, width, big.NewInt(0))}
	}
	if kind == "or" && constVal.Cmp(mask) == 0 {
		return &wordNFVal{typ: typ, poly: constWordPoly(c.atoms, width, mask)}
	}

	sort.Slice(flat, func(i, j int) bool {
		return flat[i].structKey() < flat[j].structKey()
	})

	var reduced []*wordNFVal
	switch kind {
	case "xor":
		// Cancel pairs: a ^ a == 0.
		for i := 0; i < len(flat); {
			j := i + 1
			for j < len(flat) && flat[j].structKey() == flat[i].structKey() {
				j++
			}
			if (j-i)%2 == 1 {
				reduced = append(reduced, flat[i])
			} else {
				c.steps = append(c.steps, WordRewriteStep{
					Rule: "xor-self-cancel",
					From: flat[i].poly.canonicalString() + " ^ " + flat[i].poly.canonicalString(),
					To:   "0",
				})
			}
			i = j
		}
		if len(reduced) == 0 {
			return &wordNFVal{typ: typ, poly: constWordPoly(c.atoms, width, constVal)}
		}
		if len(reduced) == 1 && constVal.Sign() == 0 {
			return reduced[0]
		}
		if len(reduced) == 1 && constVal.Cmp(mask) == 0 {
			return &wordNFVal{typ: typ, poly: reduced[0].poly.bitNot()}
		}
	case "and", "or":
		// Idempotence: a & a == a, a | a == a.
		for _, item := range flat {
			if len(reduced) == 0 || reduced[len(reduced)-1].structKey() != item.structKey() {
				reduced = append(reduced, item)
			}
		}
		if len(reduced) == 0 {
			return &wordNFVal{typ: typ, poly: constWordPoly(c.atoms, width, constVal)}
		}
		if len(reduced) == 1 {
			if kind == "and" && constVal.Cmp(mask) == 0 {
				return reduced[0]
			}
			if kind == "or" && constVal.Sign() == 0 {
				return reduced[0]
			}
		}
	}

	// Intern an injective, collision-free atom for the normalized AC expression.
	var sk strings.Builder
	fmt.Fprintf(&sk, "BIT(%s,%d,%s", kind, width, constVal.Text(16))
	deps := map[string]bool{}
	parts := make([]string, 0, len(reduced)+1)
	if (kind == "xor" && constVal.Sign() != 0) ||
		(kind == "or" && constVal.Sign() != 0) ||
		(kind == "and" && constVal.Cmp(mask) != 0) {
		parts = append(parts, "0x"+constVal.Text(16))
	}
	for _, opnd := range reduced {
		osk := opnd.poly.structKey()
		fmt.Fprintf(&sk, ",%d:%s", len(osk), osk)
		parts = append(parts, opnd.poly.canonicalString())
		for dep := range opnd.poly.mentionedParams() {
			deps[dep] = true
		}
	}
	sk.WriteByte(')')
	disp := fmt.Sprintf("%s_%d(%s)", kind, width, strings.Join(parts, ","))
	atomID := c.atoms.intern(sk.String(), disp, "", deps)
	return &wordNFVal{
		typ:         typ,
		poly:        atomWordPoly(c.atoms, width, atomID),
		bitKind:     kind,
		bitConst:    constVal,
		bitOperands: reduced,
	}
}
