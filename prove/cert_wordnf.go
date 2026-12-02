package prove

import (
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/typechecker"
)

// Independent symbolic polynomial & bitwise AC normal-form certificate emitter
// and verifier modulo 2^w (for w in {8, 16, 32, 64, 128}).
//
// Crucially, verification NEVER consults asm.WordLevelDecision or the prover's
// verdict string: it re-reads the checked theorem AST directly from the model,
// checks strict trap freedom, normalizes both sides of every equality claim in
// Z / 2^w Z via exact big.Int polynomial arithmetic and canonical AC bitwise
// algebra, and checks that NF(LHS) - NF(RHS) == 0 (mod 2^w) and matches the
// certificate's recorded normal form and rewrite steps.

const (
	wordNFMaxMonomials   = 2048
	wordNFMaxInlineDepth = 8
)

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
		if got.Width != want.Width || got.ModulusBits != want.ModulusBits || got.Width <= 0 || got.Width != got.ModulusBits {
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

// wordPoly is Σ terms[monomial] * monomial (mod 2^width), exact over big.Int.
type wordPoly struct {
	width int
	mod   *big.Int
	mask  *big.Int
	terms map[string]*big.Int
}

func newWordPoly(width int) *wordPoly {
	mod := new(big.Int).Lsh(big.NewInt(1), uint(width))
	mask := new(big.Int).Sub(mod, big.NewInt(1))
	return &wordPoly{
		width: width,
		mod:   mod,
		mask:  mask,
		terms: map[string]*big.Int{},
	}
}

func constWordPoly(width int, v *big.Int) *wordPoly {
	p := newWordPoly(width)
	r := new(big.Int).And(v, p.mask)
	if r.Sign() != 0 {
		p.terms[""] = r
	}
	return p
}

func atomWordPoly(width int, atom string) *wordPoly {
	p := newWordPoly(width)
	p.terms[atom] = big.NewInt(1)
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

func (p *wordPoly) clone() *wordPoly {
	out := &wordPoly{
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
	out := newWordPoly(p.width)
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
	// Two's complement identity in Z / 2^w Z: ^x == -x - 1 (mod 2^w).
	return p.neg().sub(constWordPoly(p.width, big.NewInt(1)))
}

// splitMonomial splits a monomial key into its atoms. A compound atom
// (shr, cast, xor, and, or) names the canonical form of its operands, which
// holds "*" itself, so only a "*" outside every parenthesis separates atoms.
// Splitting at every "*" made a product's key the multiset of the pieces of
// its atoms, and two different products of compound atoms could share one
// key: ((a*3)^1)*((b*5)^1) and ((b*3)^1)*((a*5)^1) both became
// "a)*b)*xor_8(0x1,0x3*xor_8(0x1,0x5", so their difference read as zero.
func splitMonomial(m string) []string {
	var atoms []string
	depth, start := 0, 0
	for i := 0; i < len(m); i++ {
		switch m[i] {
		case '(':
			depth++
		case ')':
			depth--
		case '*':
			if depth == 0 {
				atoms = append(atoms, m[start:i])
				start = i + 1
			}
		}
	}
	return append(atoms, m[start:])
}

func multiplyMonomials(a, b string) string {
	if a == "" {
		return b
	}
	if b == "" {
		return a
	}
	pa := splitMonomial(a)
	pb := splitMonomial(b)
	all := make([]string, 0, len(pa)+len(pb))
	all = append(all, pa...)
	all = append(all, pb...)
	sort.Strings(all)
	return strings.Join(all, "*")
}

func (p *wordPoly) mul(q *wordPoly) (*wordPoly, bool) {
	out := newWordPoly(p.width)
	for ma, ca := range p.terms {
		for mb, cb := range q.terms {
			m := multiplyMonomials(ma, mb)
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

func (p *wordPoly) toTerms() []WordPolyTerm {
	monos := make([]string, 0, len(p.terms))
	for m := range p.terms {
		monos = append(monos, m)
	}
	sort.Strings(monos)
	out := make([]WordPolyTerm, 0, len(monos))
	for _, m := range monos {
		out = append(out, WordPolyTerm{
			Monomial: m,
			CoeffHex: p.terms[m].Text(16),
		})
	}
	return out
}

func (p *wordPoly) canonicalString() string {
	terms := p.toTerms()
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
	width int
	poly  *wordPoly
	// bitKind tracks canonical flattened AC bitwise expressions ("xor", "and", "or")
	// so nested bitwise identities like (x ^ y) ^ y == x cancel cleanly.
	bitKind     string
	bitConst    *big.Int
	bitOperands []*wordNFVal
}

func (v *wordNFVal) canonicalKey() string {
	return fmt.Sprintf("w%d:%s", v.width, v.poly.canonicalString())
}

type wordNFContext struct {
	tc        *typechecker.TypeChecker
	functions map[string]*ast.FunctionStatement
	constants map[string]int64
	constU128 map[string]*big.Int
	// constBits is each package constant's declared bit width, the one
	// width it is read at.
	constBits map[string]int
	params    map[string]int // param name -> bit width
	locals    map[string]*wordNFVal
	subst     map[string]*wordNFVal // equality hypotheses x -> val
	steps     []WordRewriteStep
	depth     int
}

func intTypeWidth(name string) (int, bool) {
	switch name {
	case "u8", "i8", "byte":
		return 8, true
	case "u16", "i16":
		return 16, true
	case "u32", "i32":
		return 32, true
	case "u64", "i64":
		return 64, true
	case "u128":
		return 128, true
	default:
		return 0, false
	}
}

// signedIntType reports whether name is a signed fixed-width integer type.
func signedIntType(name string) bool {
	switch name {
	case "i8", "i16", "i32", "i64":
		return true
	}
	return false
}

// unrefinedIntWidth is the width of the fixed-width integer type that typ
// names, when it names one with no refinement.
func unrefinedIntWidth(tc *typechecker.TypeChecker, typ ast.Expression) (int, bool) {
	if typ == nil {
		return 0, false
	}
	pt, ok := tc.ParseTypeExpression(typ).(*typechecker.PrimitiveType)
	if !ok || pt.Refinement != "" {
		return 0, false
	}
	return intTypeWidth(pt.Name)
}

// constantWidth is the width a package constant is declared at: its type's,
// or, with no type written, the conversion its value is spelled with.
func constantWidth(tc *typechecker.TypeChecker, vd *ast.VariableDeclaration) (int, bool) {
	if vd.Type != nil {
		return unrefinedIntWidth(tc, vd.Type)
	}
	if call, ok := vd.Value.(*ast.InvocationExpression); ok && len(call.Arguments) == 1 {
		if id, ok := call.Function.(*ast.Identifier); ok {
			return intTypeWidth(id.Value)
		}
	}
	return 0, false
}

func normalizeWordNFTheorem(model *compiler.SemanticModel, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) ([]WordNFClaim, error) {
	if theorem.Body == nil {
		return nil, fmt.Errorf("word-normal-form: theorem has no body")
	}
	params := map[string]int{}
	for _, p := range theorem.Parameters {
		typ := model.TypeChecker.ParseTypeExpression(p.Type)
		pt, ok := typ.(*typechecker.PrimitiveType)
		if !ok || pt.Refinement != "" {
			return nil, fmt.Errorf("word-normal-form: parameter %s has non-scalar or refined type %s", p.Name.Value, p.Type.String())
		}
		w, ok := intTypeWidth(pt.Name)
		if !ok {
			return nil, fmt.Errorf("word-normal-form: parameter %s type %s is not a fixed-width integer", p.Name.Value, pt.Name)
		}
		params[p.Name.Value] = w
	}

	ctx := &wordNFContext{
		tc:        model.TypeChecker,
		functions: functions,
		constants: map[string]int64{},
		constU128: map[string]*big.Int{},
		constBits: map[string]int{},
		params:    params,
		locals:    map[string]*wordNFVal{},
		subst:     map[string]*wordNFVal{},
	}

	// Collect immutable scalar constants declared at package scope, each
	// with the width it is declared at, the only width it is read at: a
	// comparison promotes its narrower side (`20-types.md` §11.1), so in
	// x - x == K with x: u8 and K: u32 = 256 the constant is 256, not the 0
	// that 256 reads as at 8 bits.
	for _, stmt := range model.Tree.Root.Statements {
		vd, ok := stmt.(*ast.VariableDeclaration)
		if !ok || vd.Name == nil || vd.Value == nil {
			continue
		}
		c, ok := parseStaticIntExpr(vd.Value)
		if !ok {
			continue
		}
		w, ok := constantWidth(model.TypeChecker, vd)
		if !ok {
			continue
		}
		ctx.constU128[vd.Name.Value] = c
		ctx.constBits[vd.Name.Value] = w
	}

	// Unwrap leading block locals before the final Boolean claim expression.
	claimExpr, err := ctx.evalLeadingLocals(theorem.Body)
	if err != nil {
		return nil, err
	}

	return ctx.proveBoolExpr(claimExpr, nil)
}

func parseStaticIntExpr(expr ast.Expression) (*big.Int, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return parseBigIntLiteral(e.Token.Literal)
	case *ast.PrefixExpression:
		if e.Operator == "-" {
			if inner, ok := parseStaticIntExpr(e.Right); ok {
				return new(big.Int).Neg(inner), true
			}
		}
	case *ast.InvocationExpression:
		if id, ok := e.Function.(*ast.Identifier); ok && len(e.Arguments) == 1 {
			if w, isInt := intTypeWidth(id.Value); isInt {
				if inner, ok := parseStaticIntExpr(e.Arguments[0]); ok {
					mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w)), big.NewInt(1))
					return new(big.Int).And(inner, mask), true
				}
			}
		}
	}
	return nil, false
}

func parseBigIntLiteral(lit string) (*big.Int, bool) {
	clean := strings.ReplaceAll(strings.TrimSpace(lit), "_", "")
	if clean == "" {
		return nil, false
	}
	return new(big.Int).SetString(clean, 0)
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
		if !ok || vd.Name == nil || vd.Value == nil {
			return nil, fmt.Errorf("word-normal-form: unsupported statement %T in theorem body", stmt)
		}
		targetW := 0
		if vd.Type != nil {
			if typ := c.tc.ParseTypeExpression(vd.Type); typ != nil {
				if pt, ok := typ.(*typechecker.PrimitiveType); ok && pt.Refinement == "" {
					if w, ok := intTypeWidth(pt.Name); ok {
						targetW = w
					}
				}
			}
		}
		val, err := c.evalValue(vd.Value, targetW)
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
	if !ok || last.Expression == nil {
		return nil, fmt.Errorf("word-normal-form: block must end with a Boolean expression")
	}
	return c.evalLeadingLocals(last.Expression)
}

func (c *wordNFContext) proveBoolExpr(expr ast.Expression, hyps []string) ([]WordNFClaim, error) {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		savedLocals := make(map[string]*wordNFVal, len(c.locals))
		for k, v := range c.locals {
			savedLocals[k] = v
		}
		inner, err := c.evalLeadingLocals(e)
		if err != nil {
			return nil, err
		}
		claims, err := c.proveBoolExpr(inner, hyps)
		c.locals = savedLocals
		return claims, err
	case *ast.InfixExpression:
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
			if eqLeft, eqRight, ok := extractNegatedEquality(e.Left); ok {
				return c.proveUnderEquality(eqLeft, eqRight, e.Right, hyps)
			}
			return nil, fmt.Errorf("word-normal-form: unsupported disjunction %s", e.String())
		case "==":
			claim, err := c.proveEquality(e.Left, e.Right, hyps)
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

func extractNegatedEquality(expr ast.Expression) (ast.Expression, ast.Expression, bool) {
	switch e := expr.(type) {
	case *ast.PrefixExpression:
		if e.Operator == "!" {
			if eq, ok := e.Right.(*ast.InfixExpression); ok && eq.Operator == "==" {
				return eq.Left, eq.Right, true
			}
		}
	case *ast.InfixExpression:
		if e.Operator == "!=" {
			return e.Left, e.Right, true
		}
	}
	return nil, nil, false
}

func (c *wordNFContext) proveUnderEquality(eqLeft, eqRight, body ast.Expression, hyps []string) ([]WordNFClaim, error) {
	w := c.inferWidth(eqLeft)
	if w == 0 {
		w = c.inferWidth(eqRight)
	}
	if w == 0 {
		return nil, fmt.Errorf("word-normal-form: cannot infer width of equality hypothesis")
	}
	lv, err := c.evalValue(eqLeft, w)
	if err != nil {
		return nil, err
	}
	rv, err := c.evalValue(eqRight, w)
	if err != nil {
		return nil, err
	}

	// Orient equality as param -> rhs (when param does not appear in rhs).
	var targetName string
	var replacement *wordNFVal
	if id, ok := eqLeft.(*ast.Identifier); ok && c.params[id.Value] == w && !polyMentionsAtom(rv.poly, id.Value) {
		targetName, replacement = id.Value, rv
	} else if id, ok := eqRight.(*ast.Identifier); ok && c.params[id.Value] == w && !polyMentionsAtom(lv.poly, id.Value) {
		targetName, replacement = id.Value, lv
	} else {
		return nil, fmt.Errorf("word-normal-form: equality hypothesis %s == %s cannot be oriented as a substitution", eqLeft.String(), eqRight.String())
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

	nextHyps := append(slices.Clone(hyps), eqLeft.String()+" == "+eqRight.String())
	return c.proveBoolExpr(body, nextHyps)
}

func polyMentionsAtom(p *wordPoly, atom string) bool {
	for m := range p.terms {
		if m == "" {
			continue
		}
		for _, factor := range splitMonomial(m) {
			if factor == atom || strings.Contains(factor, atom) {
				return true
			}
		}
	}
	return false
}

func (c *wordNFContext) proveEquality(leftExpr, rightExpr ast.Expression, hyps []string) (WordNFClaim, error) {
	w := c.inferWidth(leftExpr)
	if w == 0 {
		w = c.inferWidth(rightExpr)
	}
	if w == 0 {
		return WordNFClaim{}, fmt.Errorf("word-normal-form: cannot infer integer width for %s == %s", leftExpr.String(), rightExpr.String())
	}
	baseSteps := slices.Clone(c.steps)
	c.steps = nil
	lv, err := c.evalValue(leftExpr, w)
	if err != nil {
		c.steps = baseSteps
		return WordNFClaim{}, err
	}
	leftSteps := slices.Clone(c.steps)
	c.steps = nil
	rv, err := c.evalValue(rightExpr, w)
	if err != nil {
		c.steps = baseSteps
		return WordNFClaim{}, err
	}
	rightSteps := slices.Clone(c.steps)
	c.steps = baseSteps

	if lv.width != w || rv.width != w {
		return WordNFClaim{}, fmt.Errorf("word-normal-form: mixed widths %d vs %d", lv.width, rv.width)
	}
	diff := lv.poly.sub(rv.poly)
	if !diff.isZero() {
		return WordNFClaim{}, fmt.Errorf("word-normal-form: LHS (%s) != RHS (%s) mod 2^%d (diff = %s)",
			lv.poly.canonicalString(), rv.poly.canonicalString(), w, diff.canonicalString())
	}

	allSteps := make([]WordRewriteStep, 0, len(baseSteps)+len(leftSteps)+len(rightSteps)+3)
	allSteps = append(allSteps, baseSteps...)
	allSteps = append(allSteps, leftSteps...)
	allSteps = append(allSteps, WordRewriteStep{
		Rule: "normalize-lhs",
		From: leftExpr.String(),
		To:   lv.poly.canonicalString(),
	})
	allSteps = append(allSteps, rightSteps...)
	allSteps = append(allSteps, WordRewriteStep{
		Rule: "normalize-rhs",
		From: rightExpr.String(),
		To:   rv.poly.canonicalString(),
	})
	allSteps = append(allSteps, WordRewriteStep{
		Rule: "lhs-sub-rhs-mod-2^w",
		From: lv.poly.canonicalString() + " - (" + rv.poly.canonicalString() + ")",
		To:   "0",
	})

	return WordNFClaim{
		Width:          w,
		ModulusBits:    w,
		LeftExpr:       leftExpr.String(),
		RightExpr:      rightExpr.String(),
		Hypotheses:     slices.Clone(hyps),
		NormalForm:     lv.poly.toTerms(),
		DifferenceZero: true,
		Steps:          allSteps,
	}, nil
}

func (c *wordNFContext) inferWidth(expr ast.Expression) int {
	switch e := expr.(type) {
	case *ast.Identifier:
		if v, ok := c.locals[e.Value]; ok {
			return v.width
		}
		if w, ok := c.params[e.Value]; ok {
			return w
		}
	case *ast.InvocationExpression:
		if id, ok := e.Function.(*ast.Identifier); ok {
			if w, ok := intTypeWidth(id.Value); ok {
				return w
			}
			if fn := c.functions[id.Value]; fn != nil && fn.ReturnType != nil {
				if typ := c.tc.ParseTypeExpression(fn.ReturnType); typ != nil {
					if pt, ok := typ.(*typechecker.PrimitiveType); ok {
						if w, ok := intTypeWidth(pt.Name); ok {
							return w
						}
					}
				}
			}
		}
	case *ast.PrefixExpression:
		return c.inferWidth(e.Right)
	case *ast.InfixExpression:
		if w := c.inferWidth(e.Left); w != 0 {
			return w
		}
		return c.inferWidth(e.Right)
	}
	return 0
}

func (c *wordNFContext) evalValue(expr ast.Expression, width int) (*wordNFVal, error) {
	if width == 0 {
		width = c.inferWidth(expr)
	}
	if width == 0 {
		return nil, fmt.Errorf("word-normal-form: unresolved width for %s", expr.String())
	}
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		n, ok := parseBigIntLiteral(e.Token.Literal)
		if !ok {
			return nil, fmt.Errorf("word-normal-form: invalid integer literal %q", e.Token.Literal)
		}
		return &wordNFVal{width: width, poly: constWordPoly(width, n)}, nil

	case *ast.Identifier:
		if sub, ok := c.subst[e.Value]; ok && sub.width == width {
			c.steps = append(c.steps, WordRewriteStep{
				Rule: "equality-subst",
				From: e.Value,
				To:   sub.poly.canonicalString(),
			})
			return sub, nil
		}
		if loc, ok := c.locals[e.Value]; ok {
			if loc.width != width {
				return nil, fmt.Errorf("word-normal-form: width mismatch for local %s (%d vs %d)", e.Value, loc.width, width)
			}
			return loc, nil
		}
		if pw, ok := c.params[e.Value]; ok {
			if pw != width {
				return nil, fmt.Errorf("word-normal-form: width mismatch for param %s (%d vs %d)", e.Value, pw, width)
			}
			return &wordNFVal{width: width, poly: atomWordPoly(width, e.Value)}, nil
		}
		if cv, ok := c.constU128[e.Value]; ok {
			if cw := c.constBits[e.Value]; cw != width {
				return nil, fmt.Errorf("word-normal-form: width mismatch for constant %s (%d vs %d)", e.Value, cw, width)
			}
			return &wordNFVal{width: width, poly: constWordPoly(width, cv)}, nil
		}
		return nil, fmt.Errorf("word-normal-form: unsupported identifier %q (mutable state or unknown symbol)", e.Value)

	case *ast.PrefixExpression:
		rv, err := c.evalValue(e.Right, width)
		if err != nil {
			return nil, err
		}
		switch e.Operator {
		case "-":
			return &wordNFVal{width: width, poly: rv.poly.neg()}, nil
		case "^":
			return &wordNFVal{width: width, poly: rv.poly.bitNot()}, nil
		default:
			return nil, fmt.Errorf("word-normal-form: unsupported prefix operator %q", e.Operator)
		}

	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*":
			lv, err := c.evalValue(e.Left, width)
			if err != nil {
				return nil, err
			}
			rv, err := c.evalValue(e.Right, width)
			if err != nil {
				return nil, err
			}
			switch e.Operator {
			case "+":
				return &wordNFVal{width: width, poly: lv.poly.add(rv.poly)}, nil
			case "-":
				return &wordNFVal{width: width, poly: lv.poly.sub(rv.poly)}, nil
			case "*":
				prod, ok := lv.poly.mul(rv.poly)
				if !ok {
					return nil, fmt.Errorf("word-normal-form: polynomial expansion exceeded %d monomials", wordNFMaxMonomials)
				}
				return &wordNFVal{width: width, poly: prod}, nil
			}
			return nil, fmt.Errorf("word-normal-form: unsupported arithmetic operator %q", e.Operator)
		case "^", "&", "|":
			lv, err := c.evalValue(e.Left, width)
			if err != nil {
				return nil, err
			}
			rv, err := c.evalValue(e.Right, width)
			if err != nil {
				return nil, err
			}
			return c.evalBitwiseAC(e.Operator, width, lv, rv), nil
		case "<<":
			// Only constant in-range shift counts (0 <= k < width) are total
			// and equal to multiplication by 2^k mod 2^w.
			lv, err := c.evalValue(e.Left, width)
			if err != nil {
				return nil, err
			}
			rv, err := c.evalValue(e.Right, width)
			if err != nil {
				return nil, err
			}
			kBig, ok := rv.poly.isConst()
			if !ok || kBig.Sign() < 0 || !kBig.IsInt64() || kBig.Int64() >= int64(width) {
				return nil, fmt.Errorf("word-normal-form: shift count must be a constant in [0, %d)", width)
			}
			scale := new(big.Int).Lsh(big.NewInt(1), uint(kBig.Int64()))
			prod, ok := lv.poly.mul(constWordPoly(width, scale))
			if !ok {
				return nil, fmt.Errorf("word-normal-form: shift scaling overflowed monomials")
			}
			return &wordNFVal{width: width, poly: prod}, nil
		case ">>":
			// Logical right shift by a constant in [0, width) is total (never traps).
			// Constant operand folds exactly; non-constant becomes a canonical atom.
			lv, err := c.evalValue(e.Left, width)
			if err != nil {
				return nil, err
			}
			rv, err := c.evalValue(e.Right, width)
			if err != nil {
				return nil, err
			}
			kBig, ok := rv.poly.isConst()
			if !ok || kBig.Sign() < 0 || !kBig.IsInt64() || kBig.Int64() >= int64(width) {
				return nil, fmt.Errorf("word-normal-form: right shift count must be a constant in [0, %d)", width)
			}
			k := uint(kBig.Int64())
			if k == 0 {
				return lv, nil
			}
			if lc, ok := lv.poly.isConst(); ok {
				return &wordNFVal{width: width, poly: constWordPoly(width, new(big.Int).Rsh(lc, k))}, nil
			}
			atom := fmt.Sprintf("shr(%s,%d)", lv.poly.canonicalString(), k)
			return &wordNFVal{width: width, poly: atomWordPoly(width, atom)}, nil
		default:
			// Explicitly reject /, %, comparisons, etc. so trapping or
			// non-algebraic operations always fail closed.
			return nil, fmt.Errorf("word-normal-form: unsupported or potentially trapping operator %q", e.Operator)
		}

	case *ast.InvocationExpression:
		id, ok := e.Function.(*ast.Identifier)
		if !ok {
			return nil, fmt.Errorf("word-normal-form: unsupported call target %s", e.Function.String())
		}
		// Fixed-width integer literal conversion e.g. u64(0), u32(x), u128(1).
		if castW, isInt := intTypeWidth(id.Value); isInt && len(e.Arguments) == 1 {
			if castW != width {
				return nil, fmt.Errorf("word-normal-form: cast width %d does not match context width %d", castW, width)
			}
			if innerLit, isLit := e.Arguments[0].(*ast.IntegerLiteral); isLit {
				n, ok := parseBigIntLiteral(innerLit.Token.Literal)
				if !ok {
					return nil, fmt.Errorf("word-normal-form: invalid integer literal %q", innerLit.Token.Literal)
				}
				return &wordNFVal{width: castW, poly: constWordPoly(castW, n)}, nil
			}
			if innerNeg, isNeg := e.Arguments[0].(*ast.PrefixExpression); isNeg && innerNeg.Operator == "-" {
				if innerLit, isLit := innerNeg.Right.(*ast.IntegerLiteral); isLit {
					n, ok := parseBigIntLiteral(innerLit.Token.Literal)
					if !ok {
						return nil, fmt.Errorf("word-normal-form: invalid integer literal %q", innerLit.Token.Literal)
					}
					return &wordNFVal{width: castW, poly: constWordPoly(castW, new(big.Int).Neg(n))}, nil
				}
			}
			argW := c.inferWidth(e.Arguments[0])
			if argW == castW {
				return c.evalValue(e.Arguments[0], castW)
			}
			// A widening to a signed type extends a signed operand's sign
			// from the operand's own width (i64(i16(-1)) is -1) and an
			// unsigned operand's with zeros (i64(u32(4294967295)) is
			// 4294967295), but the operand's canonical form records neither
			// its width nor its signedness (each operand above prints as
			// all ones), so an atom over the form alone would equate
			// different values. A widening to an unsigned type has an
			// unsigned operand (`20-types.md` §11.1) and extends it with
			// zeros, which the form's value determines.
			if argW != 0 && argW < castW && signedIntType(id.Value) {
				return nil, fmt.Errorf("word-normal-form: widening %s to the signed %s is not modeled", e.Arguments[0].String(), id.Value)
			}
			// Truncating or widening casts between different widths are handled
			// conservatively as canonical atoms over the normalized argument.
			if argW != 0 {
				inner, err := c.evalValue(e.Arguments[0], argW)
				if err != nil {
					return nil, err
				}
				if cv, ok := inner.poly.isConst(); ok && argW > castW {
					return &wordNFVal{width: castW, poly: constWordPoly(castW, cv)}, nil
				}
				atom := fmt.Sprintf("cast_%s(%s)", id.Value, inner.poly.canonicalString())
				return &wordNFVal{width: castW, poly: atomWordPoly(castW, atom)}, nil
			}
			return nil, fmt.Errorf("word-normal-form: unsupported cast argument %s", e.Arguments[0].String())
		}
		// Inline pure non-recursive helper functions declared in the same model.
		callee := c.functions[id.Value]
		if callee != nil && callee.Body != nil && !callee.Theorem && len(callee.Parameters) == len(e.Arguments) {
			if c.depth >= wordNFMaxInlineDepth {
				return nil, fmt.Errorf("word-normal-form: inline depth limit exceeded at %s", id.Value)
			}
			// The body is read at the width the callee returns or not at
			// all: a comparison promotes its narrower side, so in
			// x - x == big() with x: u8 and big: (): u32 = 256 the call is
			// 256, not the 0 that the body's 256 reads as at 8 bits.
			if rw, ok := unrefinedIntWidth(c.tc, callee.ReturnType); !ok || rw != width {
				return nil, fmt.Errorf("word-normal-form: callee %s does not return a %d-bit integer", id.Value, width)
			}
			argVals := make([]*wordNFVal, len(e.Arguments))
			for i, arg := range e.Arguments {
				pt, ok := c.tc.ParseTypeExpression(callee.Parameters[i].Type).(*typechecker.PrimitiveType)
				if !ok || pt.Refinement != "" {
					return nil, fmt.Errorf("word-normal-form: callee %s has unsupported parameter type", id.Value)
				}
				pw, ok := intTypeWidth(pt.Name)
				if !ok {
					return nil, fmt.Errorf("word-normal-form: callee %s parameter is not fixed-width int", id.Value)
				}
				v, err := c.evalValue(arg, pw)
				if err != nil {
					return nil, err
				}
				argVals[i] = v
			}
			subCtx := &wordNFContext{
				tc:        c.tc,
				functions: c.functions,
				constants: c.constants,
				constU128: c.constU128,
				constBits: c.constBits,
				params:    map[string]int{},
				locals:    map[string]*wordNFVal{},
				subst:     map[string]*wordNFVal{},
				depth:     c.depth + 1,
			}
			for i, p := range callee.Parameters {
				subCtx.locals[p.Name.Value] = argVals[i]
			}
			bodyExpr, err := subCtx.evalLeadingLocals(callee.Body)
			if err != nil {
				return nil, err
			}
			res, err := subCtx.evalValue(bodyExpr, width)
			if err != nil {
				return nil, err
			}
			c.steps = append(c.steps, subCtx.steps...)
			return res, nil
		}
		return nil, fmt.Errorf("word-normal-form: unsupported function call %q", id.Value)

	case *ast.BlockExpression:
		saved := make(map[string]*wordNFVal, len(c.locals))
		for k, v := range c.locals {
			saved[k] = v
		}
		inner, err := c.evalLeadingLocals(e)
		if err != nil {
			c.locals = saved
			return nil, err
		}
		val, err := c.evalValue(inner, width)
		c.locals = saved
		return val, err

	default:
		return nil, fmt.Errorf("word-normal-form: unsupported expression %T (%s)", expr, expr.String())
	}
}

// evalBitwiseAC normalizes associative-commutative bitwise expressions (^, &, |)
// with exact constant folding, self-cancellation (x ^ x = 0), idempotence
// (x & x = x, x | x = x), absorbing/identity elements, and canonical operand sorting.
func (c *wordNFContext) evalBitwiseAC(op string, width int, lv, rv *wordNFVal) *wordNFVal {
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
		if v.bitKind == kind {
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
	if kind == "and" && constVal.Sign() == 0 {
		return &wordNFVal{width: width, poly: constWordPoly(width, big.NewInt(0))}
	}
	if kind == "or" && constVal.Cmp(mask) == 0 {
		return &wordNFVal{width: width, poly: constWordPoly(width, mask)}
	}

	sort.Slice(flat, func(i, j int) bool {
		return flat[i].canonicalKey() < flat[j].canonicalKey()
	})

	var reduced []*wordNFVal
	switch kind {
	case "xor":
		// Cancel pairs: a ^ a == 0.
		for i := 0; i < len(flat); {
			j := i + 1
			for j < len(flat) && flat[j].canonicalKey() == flat[i].canonicalKey() {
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
			return &wordNFVal{width: width, poly: constWordPoly(width, constVal)}
		}
		if len(reduced) == 1 && constVal.Sign() == 0 {
			return reduced[0]
		}
		if len(reduced) == 1 && constVal.Cmp(mask) == 0 {
			return &wordNFVal{width: width, poly: reduced[0].poly.bitNot()}
		}
	case "and", "or":
		// Idempotence: a & a == a, a | a == a.
		for _, item := range flat {
			if len(reduced) == 0 || reduced[len(reduced)-1].canonicalKey() != item.canonicalKey() {
				reduced = append(reduced, item)
			}
		}
		if len(reduced) == 0 {
			return &wordNFVal{width: width, poly: constWordPoly(width, constVal)}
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

	// Build a canonical atom representing the normalized AC bitwise expression.
	parts := make([]string, 0, len(reduced)+1)
	if (kind == "xor" && constVal.Sign() != 0) ||
		(kind == "or" && constVal.Sign() != 0) ||
		(kind == "and" && constVal.Cmp(mask) != 0) {
		parts = append(parts, "0x"+constVal.Text(16))
	}
	for _, opnd := range reduced {
		parts = append(parts, opnd.poly.canonicalString())
	}
	atom := fmt.Sprintf("%s_%d(%s)", kind, width, strings.Join(parts, ","))
	_ = strconv.Itoa(width)
	return &wordNFVal{
		width:       width,
		poly:        atomWordPoly(width, atom),
		bitKind:     kind,
		bitConst:    constVal,
		bitOperands: reduced,
	}
}
