package typechecker

// Extent facts and proof-based bounds-check elision (docs/spec/50-borrowing.md
// extent propositions; roadmap milestone 8, first increment). A runtime
// check the program already performs — `len(v) >= 4 ? { ... }`,
// `while i < len(v) { ... }`, `len(a) == len(b) ? { ... }` — establishes a
// FACT for exactly the scope it dominates. An element access inside that
// scope whose index the fact bounds is recorded as PROVEN (position-keyed,
// the resolution pattern of typechecker/mono.go), and the backend emits it
// as direct element access instead of the checked helper. Every access the
// checker cannot prove stays checked; facts are never derived from anything
// a callee could invalidate (the only global values admitted are exact
// compile-time integers that a whole-program scan proves never mutated).
//
// Facts are flow-sensitive (third increment): an assignment to a
// participating binding kills the fact from that statement on, for the
// rest of every enclosing scope; a loop that assigns a participating
// binding anywhere kills the fact before its condition is even evaluated
// (an earlier statement of its body runs again after the assignment);
// kills inside one match arm reach the statements after the match but not
// the sibling arms. The right operand of `&&` and the consequence of `if`
// see the facts their guard establishes. Offset bounds come only from the
// wrap-free spelling `i < len(v) - K` (or `<=`) under a known
// `len(v) >= K`: fixed-width `i + K` wraps, so `i + K < len(v)` proves
// nothing about `i`.
//
// Discharge laws are Oak.Extents (Lean): a constant below a min-length
// bound is in range; an index bound transfers across a same-length fact; a
// constant below a static extent is in range.

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"hash"
	"math"
	"math/bits"
	"slices"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

type extentFactKind uint8

const (
	factMinLen      extentFactKind = iota // len(container) >= bound
	factIndexBound                        // index < len(container)
	factSameLen                           // len(container) == len(other)
	factUpperBound                        // other <= len(container), other a local binding
	factIndexLit                          // other < bound, a literal bound on a local binding
	factLowerLit                          // bound <= other, a literal lower bound on a local binding
	factBelow                             // other < via, a guard between two local bindings
	factDivUpper                          // other <= len(container) / bound, a quotient binding
	factDivIndex                          // other < len(container) / bound
	factLenAlias                          // other == len(container), a binding declared as the length
	factConditional                       // establishes conditionalKind only when condition is true
	factShadowed                          // a participant is hidden by a pattern binding
)

type extentFact struct {
	kind            extentFactKind
	conditionalKind extentFactKind
	condition       *ast.Identifier
	container       string
	other           string // factIndexBound: the index binding; factSameLen: the other container
	bound           int64  // factMinLen
	offset          int64  // factIndexBound: i + offset < len(container) (0 for a plain bound)
	// dead marks a fact invalidated by a later assignment to one of its
	// bindings (flow-sensitive kill); a dead fact proves nothing but keeps
	// its stack position so scope marks stay valid.
	dead bool
	// via names the intermediate binding a bound was composed through
	// (`i < n` with `n <= len(v)`): an assignment to it kills the fact.
	via string
	// indexDirect marks a composed index bound whose index comes from the
	// guard's own comparison (`i < n`), so a loop re-checks the index each
	// iteration even though the upper bound came through a binding.
	indexDirect bool
	// viaBinding marks a fact recovered through a Bool binding's remembered
	// condition rather than from the guard's own comparisons. A loop that
	// assigns one of its participants cannot carry it into the body: the
	// re-evaluated binding does not re-check the remembered condition.
	viaBinding bool
}

// IndexProof is the normalized checked proposition retained for one element
// access. ID is an opaque, deterministic identity over the exact source
// position and proposition. Extent is a fixed checked extent when the
// container itself has one, and -1 for a dynamic span/view extent.
//
// The native lowering may attach ID to the exact machine use implementing the
// access. The assembler checker accepts that reference only when the compiler
// supplies this independently produced record as authority; an instruction's
// string metadata is never proof by itself.
type IndexProof struct {
	ID string
	// Token is the access token's literal; it lets a backend's elision
	// obligation be checked against the proof for the same access.
	Token        string
	Proposition  string
	Container    string
	Extent       int64
	Scope        string
	Provenance   string
	Witness      string
	Dependencies []string
}

// IndexProven reports whether the element access at tok was proven in
// range, which lets a backend elide its check. Under the elision audit
// (SetElisionAudit; `--sanitize=elision`, docs/spec/115-tooling.md section
// 1a) it reports false for every access, so every backend keeps every
// check: a check that fails where the plain build elided it is an unsound
// proof, a compiler bug. The proofs themselves are unchanged (IndexProof).
func (tc *TypeChecker) IndexProven(tok token.Token) bool {
	return !tc.auditElision && tc.provenIndices[positionKey(tok)]
}

// SetElisionAudit keeps every check the checker proved unnecessary
// (IndexProven).
func (tc *TypeChecker) SetElisionAudit(on bool) { tc.auditElision = on }

// ElisionAuditEnabled requires backends to retain the original checked accesses.
func (tc *TypeChecker) ElisionAuditEnabled() bool { return tc.auditElision }

// ProvenIndexCount is the number of element accesses proven in range: the
// checks a build elides, and an elision audit keeps.
func (tc *TypeChecker) ProvenIndexCount() int {
	count := 0
	for _, proven := range tc.provenIndices {
		if proven {
			count++
		}
	}
	return count
}

// IndexProof returns the checked proposition for the element access at tok.
// A legacy or test-only boolean entry without proof metadata is deliberately
// not upgraded to authority.
func (tc *TypeChecker) IndexProof(tok token.Token) (IndexProof, bool) {
	proof, ok := tc.indexProofs[positionKey(tok)]
	if !ok || proof.ID == "" || !tc.provenIndices[positionKey(tok)] {
		return IndexProof{}, false
	}
	proof.Dependencies = append([]string(nil), proof.Dependencies...)
	return proof, true
}

// IndexProofs returns the immutable authority set for native seam checking,
// keyed by opaque proof ID. The returned map and dependency slices are copies.
func (tc *TypeChecker) IndexProofs() map[string]IndexProof {
	out := map[string]IndexProof{}
	if tc == nil {
		return out
	}
	for key, proof := range tc.indexProofs {
		if !tc.provenIndices[key] || proof.ID == "" {
			continue
		}
		proof.Dependencies = append([]string(nil), proof.Dependencies...)
		out[proof.ID] = proof
	}
	return out
}

// indexStanding is what the checker knows about the element accesses it has
// checked at one source position.
//
// A position can hold more than one access. The parser copies a deferred
// statement to every exit of its block and leaves the original at the
// block's end, and it copies the rest of a block into every arm that does
// not return (parser/defer.go, parser/return.go; docs/spec/10-syntax.md
// sections 2e and 4b). The copies are distinct nodes that keep the
// original's tokens, each is checked under the facts that dominate it, and
// the backends ask for a proof by position (IndexProven). A proof therefore
// stands only while every access checked at the position has one: the copy
// of `defer s[i] = 9` before a `break` under `i < len(s)` is in range, the
// copy at the end of the loop body is not, and both keep the check
// (docs/spec/50-borrowing.md, "One position, several copies").
type indexStanding uint8

const (
	// indexPending: the access being checked has no proof yet.
	indexPending indexStanding = iota + 1
	// indexAllProven: every access checked at the position so far has one.
	indexAllProven
	// indexRefused: an access at the position ended without a proof. No
	// later proof at the position is recorded.
	indexRefused
)

// beginIndexAccess opens the check of one element access at tok. It runs
// once per access, before any law is tried. An earlier access at the same
// position that ended without a proof refuses the position; an earlier
// proof is withdrawn until this access has its own.
func (tc *TypeChecker) beginIndexAccess(tok token.Token) {
	key := positionKey(tok)
	if tc.indexStandings == nil {
		tc.indexStandings = make(map[tokenKey]indexStanding)
	}
	switch tc.indexStandings[key] {
	case indexRefused:
		return
	case indexPending:
		tc.indexStandings[key] = indexRefused
		return
	}
	tc.indexStandings[key] = indexPending
	delete(tc.provenIndices, key)
	delete(tc.indexProofs, key)
}

func (tc *TypeChecker) recordCheckedIndexProof(tok token.Token, container string, arr *ArrayType, proposition, witness string, dependencies ...string) {
	key := positionKey(tok)
	switch tc.indexStandings[key] {
	case indexRefused:
		return
	case indexPending:
		tc.indexStandings[key] = indexAllProven
	}
	if tc.provenIndices == nil {
		tc.provenIndices = make(map[tokenKey]bool)
	}
	if tc.indexProofs == nil {
		tc.indexProofs = make(map[tokenKey]IndexProof)
	}
	extent := int64(-1)
	if arr != nil && arr.Length >= 0 && !arr.IsSlice && !arr.IsSpan {
		extent = arr.Length
	}
	proof := IndexProof{
		Token:        tok.Literal,
		Proposition:  proposition,
		Container:    container,
		Extent:       extent,
		Scope:        fmtScope(key),
		Provenance:   "checked",
		Witness:      witness,
		Dependencies: append([]string(nil), dependencies...),
	}
	proof.ID = checkedIndexProofID(key, proof)
	tc.provenIndices[key] = true
	tc.indexProofs[key] = proof
}

// recordRefinementDischarge notes whether the construction `Name(e)` just
// checked at tok had its predicate proven. Constructions share a position
// the way element accesses do (indexStanding), and the backend drops the
// guard by position (RefinementDischarged), so the guard goes only while
// every construction checked there was discharged: an entry that is false
// stays false. `defer note(Slot(i))` copied before a `break` under
// `i < 4` and to the end of the loop body keeps the guard in both copies.
func (tc *TypeChecker) recordRefinementDischarge(tok token.Token, discharged bool) {
	key := positionKey(tok)
	if tc.refinementDischarged == nil {
		tc.refinementDischarged = map[tokenKey]bool{}
	}
	if earlier, checked := tc.refinementDischarged[key]; checked && !earlier {
		return
	}
	tc.refinementDischarged[key] = discharged
}

func fmtScope(key tokenKey) string {
	if key.context == "" {
		return "line " + strconv.Itoa(key.line) + ":" + strconv.Itoa(key.column)
	}
	return key.context + ":" + strconv.Itoa(key.line) + ":" + strconv.Itoa(key.column)
}

func checkedIndexProofID(key tokenKey, proof IndexProof) string {
	digest := sha256.New()
	writeIndexProofPart(digest, "oak.checked-index-proof.v1", key.context, strconv.Itoa(key.line), strconv.Itoa(key.column), key.literal,
		proof.Proposition, proof.Container, strconv.FormatInt(proof.Extent, 10), proof.Scope, proof.Provenance, proof.Witness)
	for _, dependency := range proof.Dependencies {
		writeIndexProofPart(digest, dependency)
	}
	return hex.EncodeToString(digest.Sum(nil))
}

func writeIndexProofPart(digest hash.Hash, values ...string) {
	for _, value := range values {
		var length [8]byte
		binary.BigEndian.PutUint64(length[:], uint64(len(value)))
		_, _ = digest.Write(length[:])
		_, _ = digest.Write([]byte(value))
	}
}

func (tc *TypeChecker) pushExtentFacts(facts []extentFact) int {
	mark := len(tc.extentFacts)
	tc.extentFacts = append(tc.extentFacts, facts...)
	return mark
}

func (tc *TypeChecker) popExtentFacts(mark int) {
	tc.extentFacts = tc.extentFacts[:mark]
	if mark < tc.conjunctions.above {
		tc.forgetConjunctions()
	}
}

// A spelling denotes the top-level variable only while lexical lookup
// still resolves the declaration that supplied its value.
func (tc *TypeChecker) visibleGlobal(name string) (*TypeScheme, bool) {
	if tc.globalEnv == nil {
		return nil, false
	}
	global, exists := tc.globalEnv.Get(name)
	if !exists {
		return nil, false
	}
	visible, ok := tc.env.Get(name)
	return global, ok && visible == global
}

// localBinding reports whether a binding or a field path is rooted at a
// visible local. A pattern binding can share a spelling with a global.
func (tc *TypeChecker) localBinding(name string) bool {
	if tc.globalEnv == nil || tc.env == tc.globalEnv {
		return false
	}
	root := pathRoot(name)
	binding, bound := tc.env.Get(root)
	if !bound {
		return false
	}
	global, found := tc.globalEnv.Get(root)
	return !found || global != binding
}

// globalIndexBinding admits a top-level unsigned scalar variable as an
// index participant (docs/spec/50-borrowing.md, "a cursor that is a
// global"): a guard on it establishes a fact exactly as on a local, and the
// fact dies at any assignment to it (killFacts, as for a local) and at any
// call to a program function (killGlobalIndexFacts: a callee may write
// it). The name is remembered so the call kill knows what to kill. A
// global never stands in a container position through this rule.
func (tc *TypeChecker) globalIndexBinding(name string) bool {
	if tc.globalEnv == nil || tc.env == tc.globalEnv || strings.Contains(name, ".") {
		return false
	}
	scheme, isGlobal := tc.visibleGlobal(name)
	if !isGlobal || scheme == nil {
		return false
	}
	prim, isPrim := scheme.Type.(*PrimitiveType)
	if !isPrim {
		return false
	}
	switch normalizePrimitiveName(prim.Name) {
	case "u8", "u16", "u32", "u64":
	default:
		return false
	}
	if tc.globalIndexNames == nil {
		tc.globalIndexNames = map[string]bool{}
	}
	tc.globalIndexNames[name] = true
	return true
}

// killGlobalIndexFacts kills every fact a global index participates in
// when node calls a program function, which may write the global.
func (tc *TypeChecker) killGlobalIndexFacts(node ast.Node) {
	if len(tc.globalIndexNames) > 0 && tc.containsProgramCall(node) {
		tc.killFacts(tc.globalIndexNames)
	}
}

// containsProgramCall reports a call to a program function anywhere in
// node — not a scalar constructor, a conversion, `len`, `span`, `view`,
// `subslice`, or `assert`, none of which writes a global. Unknown node
// kinds count as calls: the rule fails closed.
func (tc *TypeChecker) containsProgramCall(node ast.Node) bool {
	switch n := node.(type) {
	case nil:
		return false
	case *ast.BlockStatement:
		for _, stmt := range n.Statements {
			if tc.containsProgramCall(stmt) {
				return true
			}
		}
		return false
	case *ast.BlockExpression:
		return tc.containsProgramCall(n.Block)
	case *ast.QuantifierExpression:
		return tc.containsProgramCall(n.Body)
	case *ast.UnsafeBlock:
		return tc.containsProgramCall(n.Body)
	case *ast.ExpressionStatement:
		return tc.containsProgramCall(n.Expression)
	case *ast.AssignmentStatement:
		return tc.containsProgramCall(n.Value)
	case *ast.VariableDeclaration:
		return n.Value != nil && tc.containsProgramCall(n.Value)
	case *ast.IndexAssignmentStatement:
		return tc.containsProgramCall(n.Target) || tc.containsProgramCall(n.Value)
	case *ast.WhileStatement:
		return tc.containsProgramCall(n.Condition) || tc.containsProgramCall(n.Body)
	case *ast.IfStatement:
		return tc.containsProgramCall(n.Condition) || tc.containsProgramCall(n.Consequence) || (n.Alternative != nil && tc.containsProgramCall(n.Alternative))
	case *ast.BreakStatement:
		return false
	case *ast.Identifier, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean, *ast.StringLiteral:
		return false
	case *ast.InfixExpression:
		return tc.containsProgramCall(n.Left) || tc.containsProgramCall(n.Right)
	case *ast.PrefixExpression:
		return tc.containsProgramCall(n.Right)
	case *ast.IndexExpression:
		return tc.containsProgramCall(n.Left) || (n.Index != nil && tc.containsProgramCall(n.Index))
	case *ast.MatchExpression:
		if tc.containsProgramCall(n.Scrutinee) {
			return true
		}
		for _, arm := range n.Arms {
			if arm != nil && tc.containsProgramCall(arm.Body) {
				return true
			}
		}
		return false
	case *ast.InvocationExpression:
		if tc.isProgramCall(n) {
			return true
		}
		for _, arg := range n.Arguments {
			if tc.containsProgramCall(arg) {
				return true
			}
		}
		return false
	}
	return true
}

// isProgramCall reports a call that may run program code: anything but a
// scalar constructor, a conversion, or one of the checker's own builtins.
func (tc *TypeChecker) isProgramCall(call *ast.InvocationExpression) bool {
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return true
	}
	if _, declared := tc.globalOwners[ident.Value]; declared {
		// A program function, even one named like a builtin: a user `cap`
		// that moves a global index is a call the facts must die at.
		return true
	}
	switch normalizePrimitiveName(ident.Value) {
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "Bool":
		return false
	}
	if _, _, _, isConversion := ConversionParts(ident.Value); isConversion {
		return false
	}
	switch ident.Value {
	case "len", "span", "view", "subslice", "assert":
		return false
	}
	return true
}

// widenedIndex reads `u32(i)` / `u64(i)` / `u16(i)` over a binding of a
// narrower or equal unsigned type: the widening is the identity on the
// value (20-types.md §11.1), so a bound on the binding is the same bound
// on the index and the discharge law is the binding's own.
func (tc *TypeChecker) widenedIndex(expr ast.Expression) (ast.Expression, bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return nil, false
	}
	target, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return nil, false
	}
	targetBits := unsignedBits(normalizePrimitiveName(target.Value))
	if targetBits == 0 {
		return nil, false
	}
	arg, isArg := call.Arguments[0].(*ast.Identifier)
	if !isArg {
		return nil, false
	}
	var scheme *TypeScheme
	if tc.env != nil {
		scheme, _ = tc.env.Get(arg.Value)
	}
	if scheme == nil && tc.globalEnv != nil {
		scheme, _ = tc.globalEnv.Get(arg.Value)
	}
	if scheme == nil {
		return nil, false
	}
	prim, isPrim := scheme.Type.(*PrimitiveType)
	if !isPrim {
		return nil, false
	}
	if bits := unsignedBits(normalizePrimitiveName(prim.Name)); bits == 0 || bits > targetBits {
		return nil, false
	}
	return arg, true
}

func unsignedBits(name string) int {
	switch name {
	case "u8":
		return 8
	case "u16":
		return 16
	case "u32":
		return 32
	case "u64":
		return 64
	}
	return 0
}

// globalStaticArray reports whether name is a top-level owned array of
// static extent: its length is a fact of the program, so it may stand in a
// fact's container position (docs/spec/50-borrowing.md, elision over
// top-level tables; the OS pilot's R3).
func (tc *TypeChecker) globalStaticArray(name string) bool {
	if tc.globalEnv == nil || strings.Contains(name, ".") {
		return false
	}
	scheme, isGlobal := tc.visibleGlobal(name)
	if !isGlobal || scheme == nil {
		return false
	}
	arr, isArray := scheme.Type.(*ArrayType)
	return isArray && arr.Length >= 0 && !arr.IsSlice && !arr.IsSpan
}

// pathOf renders a binding or a record field path rooted at a binding
// (`t`, `t.block`, `t.state.filled`) as the dotted name the facts use.
func pathOf(expr ast.Expression) (string, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value, true
	case *ast.IndexExpression:
		if !e.Dot {
			return "", false
		}
		base, ok := pathOf(e.Left)
		if !ok {
			return "", false
		}
		field, isIdent := e.Index.(*ast.Identifier)
		if !isIdent {
			return "", false
		}
		return base + "." + field.Value, true
	}
	return "", false
}

// extentContainerPath names the fixed-shape container of an element access.
// Unlike pathOf, it may pass through an element of an array/span of records:
// every `s[dom].pages` has the same declared extent, so the inner array's
// checked identity is `s.pages`. The outer `s[dom]` keeps its own independent
// dynamic guard; this helper licenses only the inner fixed-array access.
func extentContainerPath(expr ast.Expression) (string, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value, true
	case *ast.IndexExpression:
		if !e.Dot {
			return extentContainerPath(e.Left)
		}
		base, ok := extentContainerPath(e.Left)
		if !ok {
			return "", false
		}
		field, isIdent := e.Index.(*ast.Identifier)
		if !isIdent {
			return "", false
		}
		return base + "." + field.Value, true
	}
	return "", false
}

// pathRoot is the binding a path is rooted at.
func pathRoot(path string) string {
	if dot := strings.IndexByte(path, '.'); dot >= 0 {
		return path[:dot]
	}
	return path
}

// pathTouches reports whether assigning `assigned` can change the value
// named by `watched`: the same path, a prefix of it (the record holding
// the field), or a field under it (part of the record's value).
func pathTouches(assigned, watched string) bool {
	return assigned == watched || strings.HasPrefix(watched, assigned+".") || strings.HasPrefix(assigned, watched+".")
}

// touchedBy reports whether any assigned name can change the path.
func touchedBy(assigned map[string]bool, path string) bool {
	for name := range assigned {
		if pathTouches(name, path) {
			return true
		}
	}
	return false
}

// constantIndex recognizes a literal or a primitive constructor over one:
// v[3], v[u32(3)].
func constantIndex(expr ast.Expression) (int64, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		// Wide literals carry their u64 magnitude as a negative int64 bit
		// pattern. No signed extent or predicate bound represents them.
		return e.Value, !e.Wide
	case *ast.InfixExpression:
		// A sum, product, or difference of two literals converted to one
		// unsigned type (`u32(0) + u32(3)`, the shape an inlined helper's
		// constant argument leaves in its offsets; `u32(32) - u32(7)`, an
		// inlined rotate's count) is the literal it folds to when the
		// result fits the type, so the fixed-width operation cannot have
		// wrapped; `u8(200) + u8(100)` and `u32(1) - u32(2)` are not folded.
		if e.Operator != "+" && e.Operator != "*" && e.Operator != "-" {
			return 0, false
		}
		typeName := ""
		for _, side := range []ast.Expression{e.Left, e.Right} {
			call, isCall := side.(*ast.InvocationExpression)
			if !isCall || len(call.Arguments) != 1 {
				return 0, false
			}
			conv, isIdent := call.Function.(*ast.Identifier)
			if !isIdent || (typeName != "" && conv.Value != typeName) {
				return 0, false
			}
			typeName = conv.Value
		}
		width, isPrim := conversionPrimitives[typeName]
		if !isPrim || !strings.HasPrefix(typeName, "u") || width > 64 {
			return 0, false
		}
		left, leftConst := constantIndex(e.Left)
		right, rightConst := constantIndex(e.Right)
		if !leftConst || !rightConst || left < 0 || right < 0 {
			return 0, false
		}
		var value uint64
		switch e.Operator {
		case "+":
			value = uint64(left) + uint64(right)
		case "-":
			if left < right {
				return 0, false
			}
			value = uint64(left - right)
		default:
			if right != 0 && uint64(left) > ^uint64(0)/uint64(right) {
				return 0, false
			}
			value = uint64(left) * uint64(right)
		}
		if width < 64 && value >= uint64(1)<<uint(width) || value >= 1<<32 {
			return 0, false
		}
		return int64(value), true
	case *ast.InvocationExpression:
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent || len(e.Arguments) != 1 {
			return 0, false
		}
		if _, isPrim := conversionPrimitives[ident.Value]; !isPrim {
			return 0, false
		}
		return constantIndex(e.Arguments[0])
	}
	return 0, false
}

// extentConstant is constantIndex plus an exact never-mutated integer global
// already checked earlier in declaration order. Unknown, mutable, measured,
// placed, signed, or otherwise unsupported globals remain ordinary bindings.
func (tc *TypeChecker) extentConstant(expr ast.Expression) (int64, bool) {
	if ident, isIdent := expr.(*ast.Identifier); isIdent {
		if value, exact := tc.extentIntegerGlobals[ident.Value]; exact {
			_, global := tc.visibleGlobal(ident.Value)
			return value, global
		}
		return 0, false
	}
	return constantIndex(expr)
}

// lenOf recognizes len(name) over an identifier.
func lenOf(expr ast.Expression) (string, bool) {
	call, ok := expr.(*ast.InvocationExpression)
	if !ok || len(call.Arguments) != 1 {
		return "", false
	}
	fn, isIdent := call.Function.(*ast.Identifier)
	if !isIdent || fn.Value != "len" {
		return "", false
	}
	return pathOf(call.Arguments[0])
}

// lenMinus recognizes `len(name) - K` with K a literal.
func lenMinus(expr ast.Expression) (name string, k int64, ok bool) {
	infix, isInfix := expr.(*ast.InfixExpression)
	if !isInfix || infix.Operator != "-" {
		return "", 0, false
	}
	name, isLen := lenOf(infix.Left)
	if !isLen {
		return "", 0, false
	}
	k, isConst := constantIndex(infix.Right)
	if !isConst || k < 0 {
		return "", 0, false
	}
	return name, k, true
}

// offsetIndex recognizes `i` or `i + K` (either order) with K a literal.
func offsetIndex(expr ast.Expression) (name string, offset int64, ok bool) {
	if path, isPath := pathOf(expr); isPath {
		return path, 0, true
	}
	infix, isInfix := expr.(*ast.InfixExpression)
	if !isInfix || infix.Operator != "+" {
		return "", 0, false
	}
	if path, isPath := pathOf(infix.Left); isPath {
		if k, isConst := constantIndex(infix.Right); isConst && k >= 0 {
			return path, k, true
		}
	}
	if path, isPath := pathOf(infix.Right); isPath {
		if k, isConst := constantIndex(infix.Left); isConst && k >= 0 {
			return path, k, true
		}
	}
	return "", 0, false
}

// minusIndex recognizes `i - K` with K a literal.
func minusIndex(expr ast.Expression) (name string, k int64, ok bool) {
	infix, isInfix := expr.(*ast.InfixExpression)
	if !isInfix || infix.Operator != "-" {
		return "", 0, false
	}
	name, isPath := pathOf(infix.Left)
	if !isPath {
		return "", 0, false
	}
	k, isConst := constantIndex(infix.Right)
	if !isConst || k < 0 {
		return "", 0, false
	}
	return name, k, true
}

// scaledIndex recognizes `i * K`, `K * i`, and either plus a literal `j`
// (in either order): the word loads of a block.
func scaledIndex(expr ast.Expression) (name string, scale int64, offset int64, ok bool) {
	product := func(e ast.Expression) (string, int64, bool) {
		infix, isInfix := e.(*ast.InfixExpression)
		if !isInfix || infix.Operator != "*" {
			return "", 0, false
		}
		if name, isPath := pathOf(infix.Left); isPath {
			if k, isConst := constantIndex(infix.Right); isConst && k >= 0 {
				return name, k, true
			}
		}
		if name, isPath := pathOf(infix.Right); isPath {
			if k, isConst := constantIndex(infix.Left); isConst && k >= 0 {
				return name, k, true
			}
		}
		return "", 0, false
	}
	if name, scale, isProduct := product(expr); isProduct {
		return name, scale, 0, true
	}
	infix, isInfix := expr.(*ast.InfixExpression)
	if !isInfix || infix.Operator != "+" {
		return "", 0, 0, false
	}
	if name, scale, isProduct := product(infix.Left); isProduct {
		if j, isConst := constantIndex(infix.Right); isConst && j >= 0 {
			return name, scale, j, true
		}
	}
	if name, scale, isProduct := product(infix.Right); isProduct {
		if j, isConst := constantIndex(infix.Left); isConst && j >= 0 {
			return name, scale, j, true
		}
	}
	return "", 0, 0, false
}

// scaledIndex2 recognizes a sum of two scaled bindings and a literal, in
// any association and order — `i * K + j * M + c`, `i * K + (j * M + c)`,
// `i * K + j` (a bare binding is the scale-one term) — the shape a loop
// inside a loop produces over a flat buffer (a record's array field inside
// an array of records, the binary codec's nested arrays;
// docs/spec/50-borrowing.md, scaled index).
func scaledIndex2(expr ast.Expression) (name1 string, scale1 int64, name2 string, scale2 int64, offset int64, ok bool) {
	var addends []ast.Expression
	var flatten func(e ast.Expression)
	flatten = func(e ast.Expression) {
		if infix, isInfix := e.(*ast.InfixExpression); isInfix && infix.Operator == "+" {
			flatten(infix.Left)
			flatten(infix.Right)
			return
		}
		addends = append(addends, e)
	}
	flatten(expr)
	if len(addends) < 2 {
		return "", 0, "", 0, 0, false
	}
	// term reads one addend as a scaled binding: `i * K`, `K * i`, or `i`.
	term := func(addend ast.Expression) (string, int64, bool) {
		if n, isPath := pathOf(addend); isPath {
			return n, 1, true
		}
		infix, isInfix := addend.(*ast.InfixExpression)
		if !isInfix || infix.Operator != "*" {
			return "", 0, false
		}
		if n, isPath := pathOf(infix.Left); isPath {
			if c, isConst := constantIndex(infix.Right); isConst && c >= 0 {
				return n, c, true
			}
		}
		if n, isPath := pathOf(infix.Right); isPath {
			if c, isConst := constantIndex(infix.Left); isConst && c >= 0 {
				return n, c, true
			}
		}
		return "", 0, false
	}
	products := 0
	for _, addend := range addends {
		if k, isConst := constantIndex(addend); isConst {
			if k < 0 || offset > math.MaxInt64-k {
				return "", 0, "", 0, 0, false
			}
			offset += k
			continue
		}
		name, k, isTerm := term(addend)
		if !isTerm {
			return "", 0, "", 0, 0, false
		}
		switch products {
		case 0:
			name1, scale1 = name, k
		case 1:
			name2, scale2 = name, k
		default:
			return "", 0, "", 0, 0, false
		}
		products++
	}
	if products != 2 || name1 == name2 {
		return "", 0, "", 0, 0, false
	}
	return name1, scale1, name2, scale2, offset, true
}

// valuePreservingBound strips the conversions under which a value cannot
// grow: a widening `u64(e)` (identity), an unsigned truncation
// `u32_trunc_u64(e)` (`e mod 2^w <= e`, Oak.Extents.masked_trunc_under_length)
// and an unsigned saturation `u32_saturating_u64(e)` (`min e B <= e`,
// masked_saturating_under_length). The page-table walk narrows its masked
// index — `table[u32_trunc_u64((va >> 12) & 511)]` — and the mask still
// bounds it (the OS pilot's R3 residual).
func valuePreservingBound(expr ast.Expression) ast.Expression {
	for {
		call, isCall := expr.(*ast.InvocationExpression)
		if !isCall || len(call.Arguments) != 1 {
			return expr
		}
		ident, isIdent := call.Function.(*ast.Identifier)
		if !isIdent {
			return expr
		}
		if _, isPrim := conversionPrimitives[ident.Value]; isPrim && !IsFloatName(ident.Value) {
			expr = call.Arguments[0]
			continue
		}
		target, op, source, ok := splitNarrowingFunctionName(ident.Value)
		if !ok || (op != "trunc" && op != "saturating") {
			return expr
		}
		if _, isPrim := conversionPrimitives[target]; !isPrim || !strings.HasPrefix(target, "u") || !strings.HasPrefix(source, "u") {
			return expr
		}
		expr = call.Arguments[0]
	}
}

// maskedIndex recognizes `e & M` (either order) with M a literal mask,
// possibly under value-preserving conversions (valuePreservingBound).
func maskedIndex(expr ast.Expression) (mask int64, ok bool) {
	infix, isInfix := valuePreservingBound(expr).(*ast.InfixExpression)
	if !isInfix || infix.Operator != "&" {
		return 0, false
	}
	if m, isConst := constantIndex(infix.Right); isConst && m >= 0 {
		return m, true
	}
	if m, isConst := constantIndex(infix.Left); isConst && m >= 0 {
		return m, true
	}
	return 0, false
}

// conditionInvalidation records which pre-existing facts a condition may
// not read from tc.extentFacts:
//   - prior names bindings mutated before the current conjunct runs (an
//     earlier conjunct of &&, or global indices in a loop with calls); any
//     pre-existing fact touching them is invalid, including a Bool binding's
//     own name.
//   - loop names bindings written anywhere in a while loop; any pre-existing
//     length alias or upper/min bound touching them, and any Bool fact whose
//     participants (container, other, via) touch them, cannot survive across
//     iterations. A Bool binding updated only in the loop body still keeps
//     its invariant participants once entry proved it true.
type conditionInvalidation struct {
	prior map[string]bool
	loop  map[string]bool
}

func (inv conditionInvalidation) withPrior(names map[string]bool) conditionInvalidation {
	if len(names) == 0 {
		return inv
	}
	merged := make(map[string]bool, len(inv.prior)+len(names))
	for k := range inv.prior {
		merged[k] = true
	}
	for k := range names {
		merged[k] = true
	}
	return conditionInvalidation{prior: merged, loop: inv.loop}
}

func (inv conditionInvalidation) invalidatesFact(fact extentFact) bool {
	return (len(inv.prior) > 0 && fact.dependsOn(inv.prior)) ||
		(len(inv.loop) > 0 && fact.dependsOn(inv.loop))
}

// factsFromCondition derives the facts a TRUE condition establishes:
// len(v) >= K, len(v) > K, K <= len(v), K < len(v); i < len(v), len(v) > i;
// len(a) == len(b); conjunctions of these.
func (tc *TypeChecker) factsFromCondition(cond ast.Expression) []extentFact {
	return tc.factsFromConditionIn(cond, conditionInvalidation{})
}

func (tc *TypeChecker) factsFromConditionIn(cond ast.Expression, inv conditionInvalidation) []extentFact {
	facts, pairs := tc.factsFromConditionWith(cond, nil, inv)
	// The list may be one that is kept for the conjunction around this
	// condition (conjunctions.go), which extends it in place: what is
	// derived from the pairs goes to a list of its own.
	return tc.resolveIndexPairs(facts[:len(facts):len(facts)], pairs, inv)
}

// indexPair is a guard `i < n` between two local bindings, resolved against
// upper-bound facts once the whole condition is known.
type indexPair struct{ index, bound string }

// resolveIndexPairs turns each `i < n` into `i < len(v)` for every live or
// just-derived fact `n <= len(v)` (Oak.Extents.bound_through_upper).
func (tc *TypeChecker) resolveIndexPairs(facts []extentFact, pairs []indexPair, inv conditionInvalidation) []extentFact {
	if len(pairs) >= resolveByBoundFrom {
		return tc.resolveIndexPairsByBound(facts, pairs, inv)
	}
	for _, pair := range pairs {
		for sIdx, source := range [][]extentFact{tc.extentFacts, facts} {
			for _, fact := range source {
				if fact.dead || fact.other != pair.bound {
					continue
				}
				if sIdx == 0 && inv.invalidatesFact(fact) {
					continue
				}
				switch fact.kind {
				case factUpperBound:
					facts = append(facts, extentFact{kind: factIndexBound, container: fact.container, other: pair.index, via: pair.bound, viaBinding: fact.viaBinding, indexDirect: true})
				case factDivUpper:
					// i < n with n <= len(v) / K: i < len(v) / K
					// (Oak.Extents.div_bound_scaled reads it at the index).
					facts = append(facts, extentFact{kind: factDivIndex, container: fact.container, other: pair.index, bound: fact.bound, via: pair.bound, viaBinding: fact.viaBinding, indexDirect: true})
				case factIndexLit:
					// i < n with n < B (a guard `count <= 8` around the
					// loops that fill and read a [8]T): i < B - 1
					// (Oak.Extents.bound_through_literal) — the dbs pilot's
					// segment-recovery loops, docs/notes/dbs-feedback-2026-09.md.
					if fact.bound >= 1 {
						facts = append(facts, extentFact{kind: factIndexLit, other: pair.index, bound: fact.bound - 1, via: pair.bound, viaBinding: fact.viaBinding, indexDirect: true})
					}
				}
			}
		}
	}
	return facts
}

// resolveByBoundFrom is the number of pairs from which a condition's pairs
// are resolved through a table of the facts by the binding they bound
// (resolveIndexPairsByBound). Below it each pair reads every fact, which
// for the two or three pairs of a condition as it is written by hand is
// less than a table costs.
const resolveByBoundFrom = 16

// resolveIndexPairsByBound is resolveIndexPairs for a condition of many
// pairs, and gives the same facts in the same order. Each pair is resolved
// against the facts that bound its bound, found in a table and not by
// reading every fact: a conjunction of n comparisons has n pairs and n
// facts, and each of its n nodes resolves the pairs before it, so reading
// every fact for every pair was the cube of the line.
func (tc *TypeChecker) resolveIndexPairsByBound(facts []extentFact, pairs []indexPair, inv conditionInvalidation) []extentFact {
	resolves := func(fact extentFact) bool {
		return !fact.dead && (fact.kind == factUpperBound || fact.kind == factDivUpper || fact.kind == factIndexLit)
	}
	// The facts in force and the condition's own, by the binding each
	// bounds, in the order they stand in.
	inForce, own := map[string][]int{}, map[string][]int{}
	for i, fact := range tc.extentFacts {
		if resolves(fact) && !inv.invalidatesFact(fact) {
			inForce[fact.other] = append(inForce[fact.other], i)
		}
	}
	for i, fact := range facts {
		if resolves(fact) {
			own[fact.other] = append(own[fact.other], i)
		}
	}
	resolve := func(fact extentFact, pair indexPair) {
		switch fact.kind {
		case factUpperBound:
			facts = append(facts, extentFact{kind: factIndexBound, container: fact.container, other: pair.index, via: pair.bound, viaBinding: fact.viaBinding, indexDirect: true})
		case factDivUpper:
			facts = append(facts, extentFact{kind: factDivIndex, container: fact.container, other: pair.index, bound: fact.bound, via: pair.bound, viaBinding: fact.viaBinding, indexDirect: true})
		case factIndexLit:
			if fact.bound >= 1 {
				// What a pair derives from a literal bound is a literal
				// bound, which a later pair is resolved against in turn.
				own[pair.index] = append(own[pair.index], len(facts))
				facts = append(facts, extentFact{kind: factIndexLit, other: pair.index, bound: fact.bound - 1, via: pair.bound, viaBinding: fact.viaBinding, indexDirect: true})
			}
		}
	}
	for _, pair := range pairs {
		// A pair reads the condition's facts as they stood before it:
		// what it derives is read by the pairs after it.
		before := own[pair.bound]
		for _, i := range inForce[pair.bound] {
			resolve(tc.extentFacts[i], pair)
		}
		for _, i := range before {
			resolve(facts[i], pair)
		}
	}
	return facts
}

// boolBindingFacts returns the facts a Bool binding remembers, marked as
// recovered through the binding. A binding does not re-evaluate its
// remembered comparison on every iteration, so indexDirect is always false.
func (tc *TypeChecker) boolBindingFacts(name string, inv conditionInvalidation) []extentFact {
	if len(inv.prior) > 0 && inv.prior[name] {
		return nil
	}
	var facts []extentFact
	for _, fact := range tc.extentFacts {
		if fact.dead || fact.kind != factConditional || fact.condition.Value != name {
			continue
		}
		if len(inv.prior) > 0 && fact.dependsOn(inv.prior) {
			continue
		}
		if len(inv.loop) > 0 && fact.participantsDependOn(inv.loop) {
			continue
		}
		fact.kind = fact.conditionalKind
		fact.condition = nil
		fact.viaBinding = true
		fact.indexDirect = false
		facts = append(facts, fact)
	}
	return facts
}

// minLengthKnown reports whether len(container) >= k is established by the
// live fact stack or by facts already derived from earlier conjuncts.
func (tc *TypeChecker) minLengthKnown(container string, k int64, earlier []extentFact, inv conditionInvalidation) bool {
	for sIdx, facts := range [][]extentFact{tc.extentFacts, earlier} {
		for _, fact := range facts {
			if fact.dead || fact.kind != factMinLen || fact.container != container || fact.bound < k {
				continue
			}
			if sIdx == 0 && inv.invalidatesFact(fact) {
				continue
			}
			return true
		}
	}
	return false
}

func (tc *TypeChecker) factsFromConditionWith(cond ast.Expression, earlier []extentFact, inv conditionInvalidation) ([]extentFact, []indexPair) {
	facts, pairs, aliased := tc.factsFromConditionAs(cond, earlier, true, inv)
	if !aliased {
		return facts, pairs
	}
	// A binding read as the length it was declared as (factLenAlias) is
	// still the binding: the facts the condition gives the binding itself
	// (`lo < hi` for the midpoint rule) come too.
	plain, plainPairs, _ := tc.factsFromConditionAs(cond, earlier, false, inv)
	return append(facts, plain...), append(pairs, plainPairs...)
}

// factsFromConditionAs is factsFromConditionWith with the length aliases
// resolved or not; aliased reports whether one was.
func (tc *TypeChecker) factsFromConditionAs(cond ast.Expression, earlier []extentFact, resolveAlias bool, inv conditionInvalidation) (facts []extentFact, pairs []indexPair, aliased bool) {
	conditionDerivations.Add(1)
	if ident, isIdent := cond.(*ast.Identifier); isIdent {
		// A Bool binding stands for the condition assigned to it.
		return tc.boolBindingFacts(ident.Value, inv), nil, false
	}
	infix, ok := cond.(*ast.InfixExpression)
	if !ok {
		return nil, nil, false
	}
	if infix.Operator == "&&" {
		// A conjunction with nothing earlier and nothing invalidated is
		// kept when it is derived (conjunctions.go), and the conjunction
		// around it takes it from there: `a && b && c` is `(a && b) && c`,
		// and the facts of `a && b` were derived to check `b`.
		plain := len(earlier) == 0 && len(inv.prior) == 0 && len(inv.loop) == 0
		var (
			left         []extentFact
			leftPairs    []indexPair
			leftAssigned map[string]bool
			leftCalls    bool
		)
		wanted := len(tc.globalIndexNames) > 0
		known := tc.keptConjunction(infix.Left, plain, wanted)
		if known != nil {
			if !known.recognized {
				tc.keepConjunction(infix, plain, &conjunction{})
				return nil, nil, false
			}
			left, leftPairs, leftAssigned, leftCalls = known.facts, known.pairs, known.assigned, known.calls
		} else {
			left, leftPairs = tc.factsFromConditionWith(infix.Left, earlier, inv)
			tc.dropConjunction(infix.Left)
			leftAssigned = map[string]bool{}
			if !assignedNames(infix.Left, leftAssigned) {
				tc.keepConjunction(infix, plain, &conjunction{})
				return nil, nil, false
			}
			leftCalls = wanted && tc.containsProgramCall(infix.Left)
		}
		rightInv := inv.withPrior(leftAssigned)
		rightEarlier := earlier
		if len(leftAssigned) > 0 {
			rightEarlier, _ = withoutFactsOn(rightEarlier, nil, leftAssigned)
		}
		if leftCalls {
			rightInv = rightInv.withPrior(tc.globalIndexNames)
			rightEarlier, _ = withoutFactsOn(rightEarlier, nil, tc.globalIndexNames)
		}
		// What the right conjunct sees as earlier is read and never
		// written to, so where nothing else is earlier it is the left
		// conjunct's own list, with no room for an append.
		before := left[:len(left):len(left)]
		if len(rightEarlier) > 0 {
			before = append(append([]extentFact{}, rightEarlier...), left...)
		}
		right, rightPairs := tc.factsFromConditionWith(infix.Right, before, rightInv)
		rightAssigned := map[string]bool{}
		if !assignedNames(infix.Right, rightAssigned) {
			tc.keepConjunction(infix, plain, &conjunction{})
			return nil, nil, false
		}
		if len(rightAssigned) > 0 {
			// The right conjunct runs after the left one was tested and may
			// overwrite a binding the left conjunct bounded (e.g.
			// `i < len(v) && (true ? { i = u32(6); true } | false)`).
			left, leftPairs = withoutFactsOn(left, leftPairs, rightAssigned)
		}
		rightCalls := wanted && tc.containsProgramCall(infix.Right)
		if rightCalls {
			// The right conjunct runs after the left one was tested, and a
			// program function it calls may write a global index: the left
			// conjunct's facts over globals do not reach the arm
			// (`IDX < len(t) && smash()`).
			left, leftPairs = withoutFactsOn(left, leftPairs, tc.globalIndexNames)
		}
		facts, pairs = append(left, right...), append(leftPairs, rightPairs...)
		for name := range rightAssigned {
			leftAssigned[name] = true
		}
		tc.keepConjunction(infix, plain, &conjunction{facts: facts, pairs: pairs, assigned: leftAssigned, calls: leftCalls || rightCalls, callsKnown: wanted, recognized: true})
		return facts, pairs, false
	}
	leftLen, leftIsLen := lenOf(infix.Left)
	rightLen, rightIsLen := lenOf(infix.Right)
	leftConst, leftIsConst := tc.extentConstant(infix.Left)
	rightConst, rightIsConst := tc.extentConstant(infix.Right)
	leftIndex, leftOffset, leftIsIndex := offsetIndex(infix.Left)
	rightIndex, rightOffset, rightIsIndex := offsetIndex(infix.Right)
	// A binding declared as a length reads as that length (factLenAlias),
	// not as an index.
	if resolveAlias && !leftIsLen && leftIsIndex && leftOffset == 0 {
		if container, isAlias := tc.lenAliasOf(leftIndex, earlier, inv); isAlias {
			leftLen, leftIsLen, leftIsIndex, aliased = container, true, false, true
		}
	}
	if resolveAlias && !rightIsLen && rightIsIndex && rightOffset == 0 {
		if container, isAlias := tc.lenAliasOf(rightIndex, earlier, inv); isAlias {
			rightLen, rightIsLen, rightIsIndex, aliased = container, true, false, true
		}
	}

	local := func(names ...string) bool {
		for _, name := range names {
			if !tc.localBinding(name) && !tc.globalIndexBinding(name) {
				return false
			}
		}
		return true
	}
	// container admits a fact's container position: a local binding, or a
	// top-level owned array, whose static extent no statement can change
	// (the index positions stay local: a callee may write a global index).
	container := func(name string) bool {
		return tc.localBinding(name) || tc.globalStaticArray(name)
	}

	minusLen, minusK, rightIsLenMinus := lenMinus(infix.Right)

	// Literal bounds on a binding (docs/spec/50-borrowing.md, literal bound
	// and lower bound): `i < K`, `i <= K`, `K > i`, `K >= i` bound i above;
	// `i >= K`, `i > K`, `K <= i`, `K < i` below. Only plain bindings, never
	// an offset form, whose fixed-width sum may have wrapped.
	if leftIsIndex && !leftIsConst && leftOffset == 0 && rightIsConst && rightConst >= 0 && local(leftIndex) {
		switch infix.Operator {
		case "<":
			return []extentFact{{kind: factIndexLit, other: leftIndex, bound: rightConst}}, nil, aliased
		case "<=":
			if rightConst < math.MaxInt64 {
				return []extentFact{{kind: factIndexLit, other: leftIndex, bound: rightConst + 1}}, nil, aliased
			}
		case ">=":
			return []extentFact{{kind: factLowerLit, other: leftIndex, bound: rightConst}}, nil, aliased
		case ">":
			if rightConst < math.MaxInt64 {
				return []extentFact{{kind: factLowerLit, other: leftIndex, bound: rightConst + 1}}, nil, aliased
			}
		}
	}
	if rightIsIndex && !rightIsConst && rightOffset == 0 && leftIsConst && leftConst >= 0 && local(rightIndex) {
		switch infix.Operator {
		case ">":
			return []extentFact{{kind: factIndexLit, other: rightIndex, bound: leftConst}}, nil, aliased
		case ">=":
			if leftConst < math.MaxInt64 {
				return []extentFact{{kind: factIndexLit, other: rightIndex, bound: leftConst + 1}}, nil, aliased
			}
		case "<=":
			return []extentFact{{kind: factLowerLit, other: rightIndex, bound: leftConst}}, nil, aliased
		case "<":
			if leftConst < math.MaxInt64 {
				return []extentFact{{kind: factLowerLit, other: rightIndex, bound: leftConst + 1}}, nil, aliased
			}
		}
	}

	switch infix.Operator {
	case ">=":
		if leftIsLen && rightIsConst && rightConst >= 0 && container(leftLen) {
			return []extentFact{{kind: factMinLen, container: leftLen, bound: rightConst}}, nil, aliased
		}
		// len(v) >= n: n bounds indices into v (Oak.Extents.bound_through_upper).
		if leftIsLen && rightIsIndex && !rightIsConst && rightOffset == 0 && container(leftLen) && local(rightIndex) {
			return []extentFact{{kind: factUpperBound, container: leftLen, other: rightIndex}}, nil, aliased
		}
	case ">":
		if leftIsLen && rightIsConst && rightConst >= 0 && rightConst < math.MaxInt64 && container(leftLen) {
			return []extentFact{{kind: factMinLen, container: leftLen, bound: rightConst + 1}}, nil, aliased
		}
		// n > i between two local bindings: i < n.
		if leftIsIndex && !leftIsConst && leftOffset == 0 && rightIsIndex && !rightIsConst && rightOffset == 0 &&
			!leftIsLen && local(leftIndex, rightIndex) {
			return []extentFact{{kind: factBelow, other: rightIndex, via: leftIndex, indexDirect: true}},
				[]indexPair{{index: rightIndex, bound: leftIndex}}, aliased
		}
		// len(v) > i: a plain index bound. An offset form (len(v) > i + K)
		// proves nothing, because fixed-width i + K may have wrapped.
		if leftIsLen && rightIsIndex && !rightIsConst && rightOffset == 0 && container(leftLen) && local(rightIndex) {
			// len(v) > n is both an index bound and an upper bound for n.
			return []extentFact{
				{kind: factIndexBound, container: leftLen, other: rightIndex},
				{kind: factUpperBound, container: leftLen, other: rightIndex},
			}, nil, aliased
		}
	case "<=":
		if leftIsConst && rightIsLen && leftConst >= 0 && container(rightLen) {
			return []extentFact{{kind: factMinLen, container: rightLen, bound: leftConst}}, nil, aliased
		}
		// n <= len(v): n bounds indices into v.
		if leftIsIndex && !leftIsConst && leftOffset == 0 && rightIsLen && local(leftIndex) && container(rightLen) {
			return []extentFact{{kind: factUpperBound, container: rightLen, other: leftIndex}}, nil, aliased
		}
		// i <= len(v) - K with len(v) >= K known: i + (K - 1) < len(v),
		// and the subtraction cannot wrap (Oak.Extents.guard_without_wrap).
		if leftIsIndex && !leftIsConst && leftOffset == 0 && rightIsLenMinus && minusK >= 1 &&
			local(leftIndex) && container(minusLen) && tc.minLengthKnown(minusLen, minusK, earlier, inv) {
			return []extentFact{{kind: factIndexBound, container: minusLen, other: leftIndex, offset: minusK - 1}}, nil, aliased
		}
	case "<":
		if leftIsConst && rightIsLen && leftConst >= 0 && leftConst < math.MaxInt64 && container(rightLen) {
			return []extentFact{{kind: factMinLen, container: rightLen, bound: leftConst + 1}}, nil, aliased
		}
		if leftIsIndex && !leftIsConst && leftOffset == 0 && rightIsLen && local(leftIndex) && container(rightLen) {
			// i < len(v) bounds i, and makes i an upper bound for indices into v.
			return []extentFact{
				{kind: factIndexBound, container: rightLen, other: leftIndex},
				{kind: factUpperBound, container: rightLen, other: leftIndex},
			}, nil, aliased
		}
		// i < n between two local bindings: resolved against upper bounds
		// once the whole condition is known.
		if leftIsIndex && !leftIsConst && leftOffset == 0 && rightIsIndex && !rightIsConst && rightOffset == 0 &&
			!rightIsLen && local(leftIndex, rightIndex) {
			// The relation itself is kept too: a midpoint declared under it
			// is below its upper end (Oak.Extents.midpoint_under_bound).
			return []extentFact{{kind: factBelow, other: leftIndex, via: rightIndex, indexDirect: true}},
				[]indexPair{{index: leftIndex, bound: rightIndex}}, aliased
		}
		// i < len(v) - K with len(v) >= K known: i + K < len(v)
		// (Oak.Extents.guard_without_wrap).
		if leftIsIndex && !leftIsConst && leftOffset == 0 && rightIsLenMinus &&
			local(leftIndex) && container(minusLen) && tc.minLengthKnown(minusLen, minusK, earlier, inv) {
			return []extentFact{{kind: factIndexBound, container: minusLen, other: leftIndex, offset: minusK}}, nil, aliased
		}
	case "==":
		if leftIsLen && rightIsLen && container(leftLen) && container(rightLen) {
			return []extentFact{{kind: factSameLen, container: leftLen, other: rightLen}}, nil, aliased
		}
		// len(v) == K: the length is at least K (Oak.Extents.exact_length_min),
		// so a constant index below K is in range — `assert(len(state) ==
		// u32(1))` before `state[0]`.
		if leftIsLen && rightIsConst && rightConst >= 0 && container(leftLen) {
			return []extentFact{{kind: factMinLen, container: leftLen, bound: rightConst}}, nil, aliased
		}
		if rightIsLen && leftIsConst && leftConst >= 0 && container(rightLen) {
			return []extentFact{{kind: factMinLen, container: rightLen, bound: leftConst}}, nil, aliased
		}
	}
	return nil, nil, aliased
}

// lenAliasOf finds the container a binding was declared as the length of
// (factLenAlias), live in the facts in force or the earlier conjuncts.
func (tc *TypeChecker) lenAliasOf(name string, earlier []extentFact, inv conditionInvalidation) (string, bool) {
	for sIdx, facts := range [][]extentFact{tc.extentFacts, earlier} {
		for _, fact := range facts {
			if fact.dead || fact.kind != factLenAlias || fact.other != name {
				continue
			}
			if sIdx == 0 && inv.invalidatesFact(fact) {
				continue
			}
			return fact.container, true
		}
	}
	return "", false
}

// assertCondition recognizes the statement `assert(cond)`.
func assertCondition(expr ast.Expression) (ast.Expression, bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return nil, false
	}
	if fn, isIdent := call.Function.(*ast.Identifier); !isIdent || fn.Value != "assert" {
		return nil, false
	}
	return call.Arguments[0], true
}

// enterAssertFacts gives the statements after `assert(cond)` the facts the
// condition establishes: the program traps unless it holds, so the rest
// of the block runs under it as the true arm of a `?` does
// (Oak.Extents.loop_invariant, the same discharge). Killed as a
// declaration's facts are.
func (tc *TypeChecker) enterAssertFacts(cond ast.Expression, rest []ast.Statement) {
	facts := tc.factsFromCondition(cond)
	if len(facts) == 0 {
		return
	}
	flowSensitive := true
	for _, fact := range facts {
		if fact.kind == factMinLen {
			flowSensitive = false
		}
	}
	if flowSensitive {
		tc.pushExtentFacts(facts)
		return
	}
	names := factNames(facts)
	for _, stmt := range rest {
		if assignsAny(stmt, names, false) {
			return
		}
	}
	tc.pushExtentFacts(facts)
}

// factNames lists every binding a fact set depends on.
func factNames(facts []extentFact) map[string]bool {
	names := map[string]bool{}
	for _, fact := range facts {
		names[fact.container] = true
		if fact.other != "" {
			names[fact.other] = true
		}
		if fact.via != "" {
			names[fact.via] = true
		}
	}
	return names
}

// withoutFactsOn drops the facts and index pairs that mention one of the
// names.
func withoutFactsOn(facts []extentFact, pairs []indexPair, names map[string]bool) ([]extentFact, []indexPair) {
	var keptFacts []extentFact
	for _, fact := range facts {
		if !fact.dependsOn(names) {
			keptFacts = append(keptFacts, fact)
		}
	}
	var keptPairs []indexPair
	for _, pair := range pairs {
		if !touchedBy(names, pair.index) && !touchedBy(names, pair.bound) {
			keptPairs = append(keptPairs, pair)
		}
	}
	return keptFacts, keptPairs
}

// dependsOn reports whether a fact mentions any of the names.
func (fact extentFact) dependsOn(names map[string]bool) bool {
	return (fact.condition != nil && names[fact.condition.Value]) ||
		fact.participantsDependOn(names)
}

func (fact extentFact) participantsDependOn(names map[string]bool) bool {
	return (fact.container != "" && touchedBy(names, fact.container)) ||
		(fact.other != "" && touchedBy(names, fact.other)) ||
		(fact.via != "" && touchedBy(names, fact.via))
}

// A Bool assignment records conditional facts on the same lexical stack as
// ordinary facts. Popping a scope and joining branch invalidations therefore
// apply equally to the condition, its participants, and direct bounds.
func (tc *TypeChecker) rememberBoolFacts(name *ast.Identifier, facts []extentFact) {
	if name == nil {
		return
	}
	for _, fact := range facts {
		fact.condition = name
		fact.conditionalKind = fact.kind
		fact.kind = factConditional
		tc.extentFacts = append(tc.extentFacts, fact)
	}
}

// loopConditionFacts derives the facts a while condition establishes for
// its body, with bindings as they are on entry. A fact composed through a
// binding or length alias the loop assigns, or recovered through a Bool
// binding when the loop assigns any of its participants, is dropped: the
// re-evaluated condition does not re-check it, while a direct comparison
// does.
func (tc *TypeChecker) loopConditionFacts(loop *ast.WhileStatement) []extentFact {
	assigned := map[string]bool{}
	if !assignedNames(loop, assigned) {
		return nil
	}
	inv := conditionInvalidation{loop: assigned}
	if len(tc.globalIndexNames) > 0 && tc.containsProgramCall(loop) {
		inv = inv.withPrior(tc.globalIndexNames)
	}
	kept := make([]extentFact, 0)
	for _, fact := range tc.factsFromConditionIn(loop.Condition, inv) {
		if fact.kind == factBelow {
			// The guard compares the two bindings itself on every
			// iteration; only a relation replayed from a Bool binding is
			// stale once either side is written.
			if fact.viaBinding && (touchedBy(assigned, fact.other) || touchedBy(assigned, fact.via)) {
				continue
			}
			kept = append(kept, fact)
			continue
		}
		if fact.via != "" && touchedBy(assigned, fact.via) {
			continue
		}
		if fact.viaBinding {
			// The container and the composed-through binding came from the
			// remembered condition; a directly compared index is re-checked.
			if touchedBy(assigned, fact.container) || (!fact.indexDirect && fact.other != "" && touchedBy(assigned, fact.other)) {
				continue
			}
		}
		kept = append(kept, fact)
	}
	return kept
}

// assignsAny reports whether the node (recursively) assigns to any of the
// names. exceptLast skips a trailing assignment statement of the top-level
// block (the loop's canonical increment).
func assignsAny(node ast.Node, names map[string]bool, exceptLast bool) bool {
	if exceptLast {
		if expr, ok := node.(*ast.BlockExpression); ok {
			node = expr.Block
		}
		if block, ok := node.(*ast.BlockStatement); ok && len(block.Statements) > 0 {
			last := len(block.Statements) - 1
			switch tail := block.Statements[last].(type) {
			case *ast.AssignmentStatement:
				node = &ast.BlockStatement{Statements: block.Statements[:last]}
			case *ast.IndexAssignmentStatement:
				if tail.Target != nil && tail.Target.Dot {
					node = &ast.BlockStatement{Statements: block.Statements[:last]}
				}
			}
		}
	}
	return anyAssignment(node, nil, func(path string, _ ast.Expression) bool { return touchedBy(names, path) })
}

// enterFactScope pushes the facts a dominating condition establishes for
// the scope that follows; assignments inside the scope kill them from the
// assignment on (killFacts), so no whole-scope rejection is needed.
func (tc *TypeChecker) enterFactScope(cond ast.Expression) int {
	facts := tc.factsFromCondition(cond)
	if len(facts) == 0 {
		return len(tc.extentFacts)
	}
	return tc.pushExtentFacts(facts)
}

// anyAssignment visits the writes visible to an enclosing scope. Nested
// pattern/quantifier binders hide outer names; function bodies execute
// only when called. The callback can stop after the first relevant write.
func anyAssignment(node ast.Node, bound []string, match func(string, ast.Expression) bool) bool {
	walk := func(child ast.Node) bool { return anyAssignment(child, bound, match) }
	write := func(path string, value ast.Expression) bool {
		return (len(bound) == 0 || !slices.Contains(bound, pathRoot(path))) && match(path, value)
	}
	switch n := node.(type) {
	case *ast.BlockStatement:
		for _, stmt := range n.Statements {
			if walk(stmt) {
				return true
			}
		}
	case *ast.BlockExpression:
		return n.Block != nil && walk(n.Block)
	case *ast.UnsafeBlock:
		return n.Body != nil && walk(n.Body)
	case *ast.AssignmentStatement:
		return (n.Name != nil && write(n.Name.Value, n.Value)) || walk(n.Value)
	case *ast.VariableDeclaration:
		return (n.Name != nil && write(n.Name.Value, n.Value)) || walk(n.Value)
	case *ast.IndexAssignmentStatement:
		if n.Target != nil {
			if n.Target.Dot {
				if path, ok := pathOf(n.Target); ok && write(path, n.Value) {
					return true
				}
			}
			if walk(n.Target) {
				return true
			}
		}
		return walk(n.Value)
	case *ast.WhileStatement:
		return walk(n.Condition) || (n.Body != nil && walk(n.Body))
	case *ast.IfStatement:
		return walk(n.Condition) || (n.Consequence != nil && walk(n.Consequence)) || walk(n.Alternative)
	case *ast.ExpressionStatement:
		return walk(n.Expression)
	case *ast.ReturnStatement:
		return walk(n.Value)
	case *ast.DeferStatement:
		return walk(n.Body)
	case *ast.MatchExpression:
		if walk(n.Scrutinee) {
			return true
		}
		for _, arm := range n.Arms {
			if arm != nil && anyAssignment(arm.Body, append(bound, patternBindingNames(arm.Pattern)...), match) {
				return true
			}
		}
	case *ast.QuantifierExpression:
		for _, binder := range n.Binders {
			if binder != nil && binder.Name != nil {
				bound = append(bound, binder.Name.Value)
			}
		}
		return n.Body != nil && anyAssignment(n.Body, bound, match)
	case *ast.InvocationExpression:
		if walk(n.Function) {
			return true
		}
		for _, arg := range n.Arguments {
			if walk(arg) {
				return true
			}
		}
	case *ast.InfixExpression:
		return walk(n.Left) || walk(n.Right)
	case *ast.PrefixExpression:
		return walk(n.Right)
	case *ast.IndexExpression:
		return walk(n.Left) || walk(n.Index)
	case *ast.SliceExpression:
		return walk(n.Seq) || walk(n.Low) || walk(n.High)
	case *ast.ArrayLiteral:
		for _, e := range n.Elements {
			if walk(e) {
				return true
			}
		}
	case *ast.RecordLiteral:
		for _, e := range n.FieldValues {
			if walk(e) {
				return true
			}
		}
	case *ast.VariantExpression:
		return walk(n.Payload)
	case *ast.TryExpression:
		return walk(n.Operand)
	case nil,
		*ast.Identifier, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean, *ast.StringLiteral,
		*ast.BreakStatement, *ast.FunctionLiteral, *ast.FunctionStatement,
		*ast.FieldAccessorExpression, *ast.FunctionTypeExpression, *ast.InterfaceType,
		*ast.ImportExpression, *ast.ADTType, *ast.PackageStatement, *ast.ModuleDeclaration,
		*ast.ImportStatement, *ast.TagDeclaration, *ast.ProtocolDeclaration,
		*ast.LiteralsDeclaration, *ast.REPLCommand:
		return false
	default:
		// Fail closed on any unrecognized AST node kind.
		return true
	}
	return false
}

// assignedNames collects every enclosing binding the node may write, and
// reports whether the traversal recognized every node kind it visited.
func assignedNames(node ast.Node, into map[string]bool) bool {
	return !anyAssignment(node, nil, func(path string, _ ast.Expression) bool {
		into[path] = true
		return false
	})
}

// killAllFacts conservatively invalidates every live fact when an
// unrecognized AST node could have performed an arbitrary write.
func (tc *TypeChecker) killAllFacts() {
	tc.forgetConjunctions()
	for i := range tc.extentFacts {
		tc.extentFacts[i].dead = true
	}
}

// killFacts marks every live fact that depends on one of the names dead,
// for the rest of every enclosing scope.
func (tc *TypeChecker) killFacts(names map[string]bool) {
	if len(names) == 0 {
		return
	}
	for i := range tc.extentFacts {
		fact := &tc.extentFacts[i]
		// A dead fact stays dead: it is not asked what it depends on. The
		// facts of a block are a list that only grows until the block
		// ends, so a body of 20,000 loops, each of which leaves a fact
		// that the next assignment kills, asked 200 million times.
		if !fact.dead && fact.dependsOn(names) {
			fact.dead = true
			tc.forgetConjunctions()
		}
	}
}

// killFactsAssignedBy kills the facts a statement or loop invalidates.
func (tc *TypeChecker) killFactsAssignedBy(node ast.Node) {
	names := map[string]bool{}
	if !assignedNames(node, names) {
		tc.killAllFacts()
		return
	}
	tc.killFacts(names)
}

// deadSnapshot records which facts are dead, so alternatives (match arms,
// if branches) can each start from the same state and the union of their
// kills applies after the construct.
func (tc *TypeChecker) deadSnapshot() []bool {
	dead := make([]bool, len(tc.extentFacts))
	for i, fact := range tc.extentFacts {
		dead[i] = fact.dead
	}
	return dead
}

func (tc *TypeChecker) restoreDead(snapshot []bool) {
	for i := range snapshot {
		if i < len(tc.extentFacts) && tc.extentFacts[i].dead != snapshot[i] {
			tc.extentFacts[i].dead = snapshot[i]
			tc.forgetConjunctions()
		}
	}
}

func unionDead(a, b []bool) []bool {
	out := make([]bool, len(a))
	for i := range a {
		out[i] = a[i] || (i < len(b) && b[i])
	}
	return out
}

// recordIndexProof marks v[index] proven when a fact or a static extent
// bounds it; the backend then elides the check. Every element access comes
// here once, before its index is typed, so this is where its check opens
// (beginIndexAccess).
func (tc *TypeChecker) recordIndexProof(expr *ast.IndexExpression, arr *ArrayType) {
	tc.beginIndexAccess(expr.Token)
	name, isPath := extentContainerPath(expr.Left)
	if !isPath || arr == nil {
		return
	}
	if tc.indexMayBeNegative(expr.Index) {
		return
	}
	if !tc.indexUnder(expr.Index, name, arr) {
		return
	}
	tc.recordCheckedIndexProof(expr.Token, name, arr, "index-in-extent", "Oak.ExtentsRefinement.indexUnder_sound")
}

// indexMayBeNegative reports whether an index may be negative here: it
// reads a binding or field of signed type that no live fact bounds below
// by zero. The extent laws are stated over naturals
// (Oak.ExtentsRefinement.indexUnder_sound quantifies over Nat), so they
// discharge a signed index only once it is known to be non-negative; an
// upper bound alone (`i < 4`) kept i = -1 inside the extent, and the
// unchecked store wrote p.b[-1] over the neighbouring field. A constant
// and a mask by a non-negative constant carry their own bound.
func (tc *TypeChecker) indexMayBeNegative(index ast.Expression) bool {
	if k, isConst := constantIndex(index); isConst {
		return k < 0
	}
	if _, isMasked := maskedIndex(index); isMasked {
		return false
	}
	var paths []string
	if name, _, isOffset := offsetIndex(index); isOffset {
		paths = []string{name}
	} else if name, _, _, isScaled := scaledIndex(index); isScaled {
		paths = []string{name}
	} else if first, _, second, _, _, isScaled2 := scaledIndex2(index); isScaled2 {
		paths = []string{first, second}
	}
	for _, path := range paths {
		if tc.signedPath(path) && !tc.boundedBelowByZero(path) {
			return true
		}
	}
	return false
}

// signedPath reports whether a binding or field path (`i`, `p.idx`) has a
// signed integer type.
func (tc *TypeChecker) signedPath(path string) bool {
	parts := strings.Split(path, ".")
	typ, ok := tc.env.GetType(parts[0])
	if !ok {
		return false
	}
	for _, field := range parts[1:] {
		record, isRecord := typ.(*RecordType)
		if !isRecord {
			return false
		}
		if typ, ok = record.Fields[field]; !ok {
			return false
		}
	}
	primitive, isPrimitive := typ.(*PrimitiveType)
	if !isPrimitive {
		return false
	}
	switch normalizePrimitiveName(primitive.Name) {
	case "i8", "i16", "i32", "i64", "int":
		return true
	}
	return false
}

// boundedBelowByZero reports a live literal lower bound of at least zero on
// a binding (`i >= 0`, or a larger bound).
func (tc *TypeChecker) boundedBelowByZero(path string) bool {
	for _, fact := range tc.extentFacts {
		if !fact.dead && fact.kind == factLowerLit && fact.other == path && fact.bound >= 0 {
			return true
		}
	}
	return false
}

// nonNegativeBound reports whether a binding or field path is unsigned or
// proven non-negative by a live literal lower bound.
func (tc *TypeChecker) nonNegativeBound(path string) bool {
	return !tc.signedPath(path) || tc.boundedBelowByZero(path)
}

// provenBelow reports whether the live facts prove `index < bound` for a
// literal bound: the index laws applied to a virtual container of static
// extent bound and no name (typechecker/refinements.go discharges a
// construction `Name(v)` with it when the predicate is `value < K`).
func (tc *TypeChecker) provenBelow(index ast.Expression, bound int64) bool {
	if bound <= 0 {
		return false
	}
	return tc.indexUnder(index, "", &ArrayType{Length: bound, ElementType: &UnitType{}})
}

// extentMulAdd computes x*k+c in the nonnegative int64 range used for
// proof facts. Oak evaluates machine arithmetic at its source width, but
// the upper bounds used to justify check removal are natural numbers.
func extentMulAdd(x, k, c int64) (int64, bool) {
	if x < 0 || k < 0 || c < 0 {
		return 0, false
	}
	hi, lo := bits.Mul64(uint64(x), uint64(k))
	if hi != 0 || lo > uint64(math.MaxInt64-c) {
		return 0, false
	}
	return int64(lo) + c, true
}

// indexUnder decides whether the live facts prove index < the extent of
// the container name (typed arr), by the laws of Oak.Extents. It is
// maintained as a line-for-line transliteration of
// Oak.ExtentsRefinement.indexUnder (spec/lean/Oak/ExtentsRefinement.lean),
// whose soundness theorem shows the decision below every live fact's
// meaning: shape by shape, the cited law.
func (tc *TypeChecker) indexUnder(indexExpr ast.Expression, name string, arr *ArrayType) bool {
	if inner, isWidened := tc.widenedIndex(indexExpr); isWidened {
		// `free_stack[u32(i)]` under `i < max_pages`: the widening keeps
		// the value and the bound (the OS pilot's u16 counters).
		return tc.indexUnder(inner, name, arr)
	}
	proven := false
	// lengthAtLeast: the container is known to hold at least n elements —
	// its declared static extent, or a live min-length fact.
	lengthAtLeast := func(n int64) bool {
		if arr.Length >= 0 && !arr.IsSlice && !arr.IsSpan && arr.Length >= n {
			return true
		}
		for _, fact := range tc.extentFacts {
			if !fact.dead && fact.kind == factMinLen && fact.container == name && fact.bound >= n {
				return true
			}
		}
		return false
	}
	// Convert an inclusive maximum to a required length only when its
	// successor is representable by the facts.
	lengthAbove := func(maximum int64, exact bool) bool {
		return exact && maximum < math.MaxInt64 && lengthAtLeast(maximum+1)
	}
	// literalUpper: the live literal bound on a binding, if any.
	literalUpper := func(binding string) (int64, bool) {
		bound, found := int64(0), false
		for _, fact := range tc.extentFacts {
			if !fact.dead && fact.kind == factIndexLit && fact.other == binding && (!found || fact.bound < bound) {
				bound, found = fact.bound, true
			}
		}
		return bound, found
	}
	literalLower := func(binding string) (int64, bool) {
		bound, found := int64(0), false
		for _, fact := range tc.extentFacts {
			if !fact.dead && fact.kind == factLowerLit && fact.other == binding && (!found || fact.bound > bound) {
				bound, found = fact.bound, true
			}
		}
		return bound, found
	}
	if _, bound, isRefined := tc.refinedBelow(indexExpr); isRefined {
		// Name(e) with `Name: type = T where value < K` is below K: the
		// construction's guard trapped otherwise (typechecker/refinements.go).
		proven = lengthAtLeast(bound)
	} else if mask, isMasked := maskedIndex(indexExpr); isMasked {
		// e & M < len whenever M < len (Oak.Extents.masked_under_length).
		proven = lengthAbove(mask, true)
	} else if index, scale, offset, isScaled := scaledIndex(indexExpr); isScaled {
		// i * K + j under i < U needs (U - 1) * K + j < len
		// (Oak.Extents.scaled_under_bound).
		if upper, bounded := literalUpper(index); bounded && upper >= 1 {
			proven = lengthAbove(extentMulAdd(upper-1, scale, offset))
		}
		// i * K + j under i < len(c) / K with j < K (Oak.Extents.div_bound_scaled).
		for _, fact := range tc.extentFacts {
			if !fact.dead && fact.kind == factDivIndex && fact.other == index && fact.container == name && fact.bound == scale && offset < scale {
				proven = true
			}
		}
	} else if n1, k1, n2, k2, c, isScaled2 := scaledIndex2(indexExpr); isScaled2 {
		// i * K + j * M + c under i < U1 and j < U2 needs
		// (U1 - 1) * K + (U2 - 1) * M + c < len (Oak.Extents.scaled2_under_bound).
		u1, bounded1 := literalUpper(n1)
		u2, bounded2 := literalUpper(n2)
		if bounded1 && bounded2 && u1 >= 1 && u2 >= 1 {
			if first, exact := extentMulAdd(u1-1, k1, c); exact {
				proven = lengthAbove(extentMulAdd(u2-1, k2, first))
			}
		}
	} else if index, k, isMinus := minusIndex(indexExpr); isMinus {
		// i - K under K <= L <= i and i < U needs U - K <= len
		// (Oak.Extents.subtraction_under_bounds); under i < len(v) it is
		// immediate (subtraction_under_length).
		if lower, bounded := literalLower(index); bounded && lower >= k {
			if upper, hasUpper := literalUpper(index); hasUpper && upper >= k && lengthAtLeast(upper-k) {
				proven = true
			}
			for _, fact := range tc.extentFacts {
				if !fact.dead && fact.kind == factIndexBound && fact.other == index && fact.offset == 0 && fact.container == name {
					proven = true
				}
			}
		}
	} else if constant, isConst := constantIndex(indexExpr); isConst && constant >= 0 {
		if arr.Length >= 0 && !arr.IsSlice && !arr.IsSpan && constant < arr.Length {
			proven = true // static extent (Oak.Extents.static_extent)
		}
		for _, fact := range tc.extentFacts {
			if fact.dead {
				continue
			}
			if fact.kind == factMinLen && fact.container == name && constant < fact.bound {
				proven = true // Oak.Extents.constant_under_min_length
			}
		}
	} else if index, offset, isIndex := offsetIndex(indexExpr); isIndex {
		// i + j under i < K needs K + j <= len (Oak.Extents.literal_bound_under_length).
		if upper, bounded := literalUpper(index); bounded && upper <= math.MaxInt64-offset && lengthAtLeast(upper+offset) {
			proven = true
		}
		// i + j under i < len(c) / K with j < K (Oak.Extents.div_bound_under_length).
		for _, fact := range tc.extentFacts {
			if !fact.dead && fact.kind == factDivIndex && fact.other == index && fact.container == name && offset < fact.bound {
				proven = true
			}
		}
		for _, fact := range tc.extentFacts {
			// i + K < len(c) bounds v[i + j] for every j <= K
			// (Oak.Extents.offset_under_bound).
			if fact.dead || fact.kind != factIndexBound || fact.other != index || offset > fact.offset {
				continue
			}
			if fact.container == name {
				proven = true
				continue
			}
			for _, same := range tc.extentFacts {
				if !same.dead && same.kind == factSameLen && ((same.container == fact.container && same.other == name) || (same.other == fact.container && same.container == name)) {
					proven = true // Oak.Extents.bound_transfers
				}
			}
		}
	}
	if tc.indexDecisionHook != nil {
		var live []extentFact
		for _, fact := range tc.extentFacts {
			if !fact.dead && fact.kind != factConditional && fact.kind != factShadowed {
				live = append(live, fact)
			}
		}
		tc.indexDecisionHook(live, indexExpr, name, arr, proven)
	}
	return proven
}

// declarationFacts derives the fact a local view/span declaration
// establishes for the rest of its block: `s: []T = subslice(v, start, n)`
// with a literal n has exactly n elements, and `s: []T = v[lo:hi]` with
// literal bounds exactly hi - lo, once the (bounds-checked) construction
// succeeds (Oak.Extents.subslice_extent).
func (tc *TypeChecker) declarationFacts(decl *ast.VariableDeclaration) []extentFact {
	if decl == nil || decl.Name == nil || decl.Value == nil || !tc.localBinding(decl.Name.Value) {
		return nil
	}
	// A binding declared at a refinement type carries the refinement's
	// predicate (typechecker/refinements.go). The type is read by name
	// only: re-parsing an arbitrary annotation here would repeat the
	// checks its own site already made.
	if ident, isIdent := decl.Type.(*ast.Identifier); isIdent {
		if _, isRefinement := tc.refinements[ident.Value]; isRefinement {
			if facts := tc.refinementFacts(decl.Name.Value, tc.parseTypeExpression(decl.Type)); len(facts) != 0 {
				return facts
			}
		}
	}
	// A literal integer initializer bounds the binding both ways
	// (docs/spec/50-borrowing.md, lower bound; literal bound): `i: u32 =
	// 16` is `16 <= i` and `i < 17` until the binding is written.
	if k, isConst := constantIndex(decl.Value); isConst && k >= 0 {
		if k == math.MaxInt64 {
			return []extentFact{{kind: factLowerLit, other: decl.Name.Value, bound: k}}
		}
		return []extentFact{
			{kind: factLowerLit, other: decl.Name.Value, bound: k},
			{kind: factIndexLit, other: decl.Name.Value, bound: k + 1},
		}
	}
	// A masked initializer bounds the binding by its mask: `idx: u32 =
	// u32_trunc_u64((va >> 12) & 511)` is `idx < 512` until the binding is
	// written (Oak.Extents.masked_under_length through the narrowing) —
	// the level index of a page-table walk, bound once and used to read
	// the table.
	if mask, isMasked := maskedIndex(decl.Value); isMasked && mask < math.MaxInt64 {
		return []extentFact{{kind: factIndexLit, other: decl.Name.Value, bound: mask + 1}}
	}
	// Source inlining binds a pure helper used as an index to a temporary:
	// `cell(i, j)` becomes `t: u32 = u32(i) * entries + j`. Preserve the
	// caller's two loop bounds through that binding when both scale constants
	// are exact and the complete affine result fits the declared unsigned
	// word. The latter condition proves the fixed-width operations cannot wrap;
	// Oak.Extents.scaled2_binding_upper then gives `t < bound`.
	if bound, ok := tc.scaled2DeclarationBound(decl); ok {
		return []extentFact{{kind: factIndexLit, other: decl.Name.Value, bound: bound}}
	}
	// The midpoint `m = a + (b - a) / K` (K a literal >= 2) under a live
	// `a < b` is below b (Oak.Extents.midpoint_under_bound: the
	// subtraction and the sum are the natural ones because 0 <= a < b), so m
	// inherits b's upper bounds: `m < len(c)` for `b <= len(c)`, `m < B - 1`
	// for `b < B` — the binary-search probe. Signed endpoints must be known
	// non-negative so `b - a` cannot overflow into a positive out-of-range
	// midpoint.
	if low, high, isMidpoint := midpointOf(decl.Value); isMidpoint && tc.localBinding(low) && tc.localBinding(high) &&
		tc.belowLive(low, high) && tc.nonNegativeBound(low) && tc.nonNegativeBound(high) {
		m := decl.Name.Value
		facts := []extentFact{{kind: factBelow, other: m, via: high, indexDirect: true}}
		for _, fact := range tc.extentFacts {
			if fact.dead || fact.other != high {
				continue
			}
			switch fact.kind {
			case factUpperBound:
				facts = append(facts, extentFact{kind: factIndexBound, container: fact.container, other: m, via: high, viaBinding: fact.viaBinding, indexDirect: true})
			case factIndexBound:
				// m < high < len(c) (an offset bound on high needs no
				// weakening: m + K < high + K).
				facts = append(facts, extentFact{kind: factIndexBound, container: fact.container, other: m, offset: fact.offset, via: high, viaBinding: fact.viaBinding, indexDirect: true})
			case factDivUpper, factDivIndex:
				// m < high <= len(c) / K, or m < high < len(c) / K.
				facts = append(facts, extentFact{kind: factDivIndex, container: fact.container, other: m, bound: fact.bound, via: high, viaBinding: fact.viaBinding, indexDirect: true})
			case factIndexLit:
				if fact.bound >= 2 {
					facts = append(facts, extentFact{kind: factIndexLit, other: m, bound: fact.bound - 1})
				}
			}
		}
		return facts
	}
	// `n: u32 = len(v)` binds an upper bound for indices into v: n = len(v)
	// gives n <= len(v), so a later `i < n` proves `i < len(v)`
	// (Oak.Extents.bound_through_upper). This is the canonical strict loop
	// shape (85-discipline.md section 3), where the bound must be a binding.
	// The binding also stands for the length in the conditions that
	// follow — `n >= u32(4)` is `len(src) >= 4` — until either is written
	// (factLenAlias; substitution, no law of its own: the text scanners
	// test a length they took by name).
	if container, isLen := lenOf(decl.Value); isLen && tc.localBinding(container) {
		return []extentFact{
			{kind: factUpperBound, container: container, other: decl.Name.Value},
			{kind: factLenAlias, container: container, other: decl.Name.Value},
		}
	}
	// `limit: u32 = n < len(v) ? n | len(v)` (a minimum spelled as the
	// conditional, either order, `<` or `<=`) is at most each operand: it
	// inherits the upper bounds of both — `limit <= len(v)` from a length
	// operand, `limit < K + 1` from a literal, and a binding operand's own
	// live bounds — so a loop `while i < limit` proves `v[i]`
	// (docs/spec/50-borrowing.md, minimum through a conditional; Zig's
	// bounded slice loop spelled in Oak). It is a minimum only when each
	// operand is one value (singleValue).
	if x, y, isMin := conditionalMin(decl.Value); isMin && tc.singleValue(x) && tc.singleValue(y) {
		var facts []extentFact
		for _, operand := range []ast.Expression{x, y} {
			if container, isLen := lenOf(operand); isLen && tc.localBinding(container) {
				facts = append(facts, extentFact{kind: factUpperBound, container: container, other: decl.Name.Value})
				continue
			}
			if k, isConst := constantIndex(operand); isConst && k >= 0 && k < math.MaxInt64 {
				facts = append(facts, extentFact{kind: factIndexLit, other: decl.Name.Value, bound: k + 1})
				continue
			}
			if name, isPath := pathOf(operand); isPath && tc.localBinding(name) {
				for _, fact := range tc.extentFacts {
					if fact.dead || fact.other != name {
						continue
					}
					switch fact.kind {
					case factUpperBound:
						facts = append(facts, extentFact{kind: factUpperBound, container: fact.container, other: decl.Name.Value, viaBinding: fact.viaBinding})
					case factIndexLit:
						facts = append(facts, extentFact{kind: factIndexLit, other: decl.Name.Value, bound: fact.bound})
					}
				}
			}
		}
		if len(facts) > 0 {
			return facts
		}
	}
	// `pages: u32 = len(v) / K` with a literal K >= 1: pages <= len(v) / K,
	// so a later `i < pages` proves `v[i * K + j]` for every j < K
	// (Oak.Extents.div_bound_scaled) — the page count of a keyed view.
	if quotient, isDiv := decl.Value.(*ast.InfixExpression); isDiv && quotient.Operator == "/" {
		if container, isLen := lenOf(quotient.Left); isLen && tc.localBinding(container) {
			if k, isConst := constantIndex(quotient.Right); isConst && k >= 1 {
				return []extentFact{{kind: factDivUpper, container: container, other: decl.Name.Value, bound: k}}
			}
		}
	}
	// `hi: u32 = pages` copies a binding: the new binding inherits every
	// live bound of the old one (they are equal at this point; a later
	// write to either kills only its own facts).
	if source, isIdent := decl.Value.(*ast.Identifier); isIdent && tc.localBinding(source.Value) {
		var inherited []extentFact
		for _, fact := range tc.extentFacts {
			if fact.dead || fact.other != source.Value {
				continue
			}
			switch fact.kind {
			case factUpperBound, factIndexLit, factLowerLit, factDivUpper, factDivIndex, factIndexBound:
				copied := fact
				copied.other = decl.Name.Value
				inherited = append(inherited, copied)
			}
		}
		return inherited
	}
	var length int64
	switch value := decl.Value.(type) {
	case *ast.InvocationExpression:
		fn, isIdent := value.Function.(*ast.Identifier)
		if !isIdent || fn.Value != "subslice" || len(value.Arguments) != 3 {
			return nil
		}
		n, isConst := constantIndex(value.Arguments[2])
		if !isConst || n < 0 {
			return nil
		}
		length = n
	case *ast.SliceExpression:
		lo, loConst := constantIndex(value.Low)
		hi, hiConst := constantIndex(value.High)
		if !loConst || !hiConst || lo < 0 || hi < lo {
			return nil
		}
		length = hi - lo
	default:
		return nil
	}
	return []extentFact{{kind: factMinLen, container: decl.Name.Value, bound: length}}
}

// scaled2DeclarationBound recognizes the affine initializer left by source
// inlining for a two-dimensional fixed array:
//
//	t: u32 = u32(i) * entries + j
//
// It returns an exclusive literal upper bound for t only when both source
// bindings have live literal bounds, every scale is an exact nonnegative
// constant, and the complete maximum fits the declared unsigned word. That
// last check is essential: Oak integer arithmetic is modular, so the natural
// number inequality is a valid fact about t only when no intermediate sum or
// product can wrap.
func (tc *TypeChecker) scaled2DeclarationBound(decl *ast.VariableDeclaration) (int64, bool) {
	if decl == nil || decl.Type == nil || decl.Value == nil {
		return 0, false
	}
	typeName, isIdent := decl.Type.(*ast.Identifier)
	if !isIdent {
		return 0, false
	}
	fixed := tc.FixedWidthName(typeName.Value)
	if fixed == "" || fixed[0] != 'u' {
		return 0, false
	}
	wordBits := PrimitiveBits(fixed)
	if wordBits == 0 {
		return 0, false
	}

	var addends []ast.Expression
	var flatten func(ast.Expression)
	flatten = func(expr ast.Expression) {
		if infix, ok := expr.(*ast.InfixExpression); ok && infix.Operator == "+" {
			flatten(infix.Left)
			flatten(infix.Right)
			return
		}
		addends = append(addends, expr)
	}
	flatten(decl.Value)

	type affineTerm struct {
		name  string
		scale int64
		bits  int
	}
	terms := make([]affineTerm, 0, 2)
	offset := int64(0)
	for _, addend := range addends {
		if constant, exact := tc.extentConstant(addend); exact {
			if constant < 0 || offset > math.MaxInt64-constant {
				return 0, false
			}
			offset += constant
			continue
		}

		bindingExpr := addend
		scale := int64(1)
		if product, ok := addend.(*ast.InfixExpression); ok && product.Operator == "*" {
			switch {
			case tc.nonnegativeExtentConstant(product.Right, &scale):
				bindingExpr = product.Left
			case tc.nonnegativeExtentConstant(product.Left, &scale):
				bindingExpr = product.Right
			default:
				return 0, false
			}
		}
		name, bits, ok := tc.unsignedExtentBinding(bindingExpr)
		if !ok {
			return 0, false
		}
		terms = append(terms, affineTerm{name: name, scale: scale, bits: bits})
		if len(terms) > 2 {
			return 0, false
		}
	}
	if len(terms) != 2 || terms[0].name == terms[1].name {
		return 0, false
	}

	maximum := offset
	for _, term := range terms {
		upper, ok := tc.literalUpperBound(term.name)
		if !ok || upper <= 0 || !fitsUnsignedExclusive(upper, term.bits) {
			return 0, false
		}
		maximum, ok = extentMulAdd(upper-1, term.scale, maximum)
		if !ok {
			return 0, false
		}
	}
	if maximum == math.MaxInt64 {
		return 0, false
	}
	bound := maximum + 1
	if !fitsUnsignedExclusive(bound, wordBits) {
		return 0, false
	}
	return bound, true
}

// nonnegativeExtentConstant reads one exact scale without letting a failed
// constant parse turn the other product operand into trusted data.
func (tc *TypeChecker) nonnegativeExtentConstant(expr ast.Expression, out *int64) bool {
	value, exact := tc.extentConstant(expr)
	if !exact || value < 0 {
		return false
	}
	*out = value
	return true
}

// unsignedExtentBinding recognizes a local unsigned binding, optionally
// beneath value-preserving unsigned primitive constructors. The type checker
// has already recorded both sides of every accepted constructor; re-reading
// those types here prevents a narrowing cast from manufacturing a bound.
func (tc *TypeChecker) unsignedExtentBinding(expr ast.Expression) (string, int, bool) {
	if ident, ok := expr.(*ast.Identifier); ok && tc.localBinding(ident.Value) {
		tok, positioned := ast.ExpressionToken(ident)
		typ, typed := tc.ExpressionTypeAt(tok)
		prim, primitive := typ.(*PrimitiveType)
		if !positioned || !typed || !primitive {
			return "", 0, false
		}
		fixed := tc.FixedWidthName(prim.Name)
		if fixed == "" || fixed[0] != 'u' {
			return "", 0, false
		}
		return ident.Value, PrimitiveBits(fixed), true
	}
	call, ok := expr.(*ast.InvocationExpression)
	if !ok || len(call.Arguments) != 1 {
		return "", 0, false
	}
	target, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return "", 0, false
	}
	targetFixed := tc.FixedWidthName(target.Value)
	if targetFixed == "" || targetFixed[0] != 'u' {
		return "", 0, false
	}
	argToken, positioned := ast.ExpressionToken(call.Arguments[0])
	argType, typed := tc.ExpressionTypeAt(argToken)
	argPrimitive, primitive := argType.(*PrimitiveType)
	if !positioned || !typed || !primitive {
		return "", 0, false
	}
	sourceFixed := tc.FixedWidthName(argPrimitive.Name)
	if sourceFixed == "" || sourceFixed[0] != 'u' || PrimitiveBits(targetFixed) < PrimitiveBits(sourceFixed) {
		return "", 0, false
	}
	name, _, binding := tc.unsignedExtentBinding(call.Arguments[0])
	if !binding {
		return "", 0, false
	}
	return name, PrimitiveBits(targetFixed), true
}

// literalUpperBound returns the strongest live exclusive literal bound for a
// binding. Dead flow facts never participate in declaration refinement.
func (tc *TypeChecker) literalUpperBound(name string) (int64, bool) {
	upper := int64(math.MaxInt64)
	found := false
	for _, fact := range tc.extentFacts {
		if !fact.dead && fact.kind == factIndexLit && fact.other == name && fact.bound < upper {
			upper = fact.bound
			found = true
		}
	}
	return upper, found
}

func fitsUnsignedExclusive(bound int64, bits int) bool {
	if bound <= 0 || bits <= 0 {
		return false
	}
	if bits >= 64 {
		return true
	}
	return uint64(bound) <= uint64(1)<<uint(bits)
}

// enterDeclarationFacts pushes a declaration's fact when the remaining
// statements of the block never reassign the binding — except that a
// literal lower bound survives a loop whose only write to the binding is
// its trailing increment under an upper bound (lowerBoundsSurviving), the
// increment only raising it.
func (tc *TypeChecker) enterDeclarationFacts(decl *ast.VariableDeclaration, rest []ast.Statement) {
	// A binding that took a narrowed type from its initializer keeps it
	// only where the rest of the block cannot change the binding
	// (narrowing.go).
	tc.widenBindingThatMayChange(decl, rest)
	facts := tc.declarationFacts(decl)
	if len(facts) == 0 {
		return
	}
	flowSensitive := true
	for _, fact := range facts {
		if fact.kind == factMinLen {
			flowSensitive = false
		}
	}
	if flowSensitive {
		// A fact about a binding is killed flow-sensitively by any later
		// write to it — a direct assignment when it is checked, a loop on
		// its entry unless the loop preserves the bound
		// (lowerBoundsSurviving, upperBoundsSurviving) — so it is pushed
		// for the statements before that write.
		tc.pushExtentFacts(facts)
		return
	}
	names := factNames(facts)
	for _, stmt := range rest {
		if assignsAny(stmt, names, false) {
			return
		}
	}
	tc.pushExtentFacts(facts)
}

// A callable body runs at invocation. Its parameters supply the entry
// facts independently of the flow state where the callable was defined.
func (tc *TypeChecker) enterCallableFacts(params []*ast.FunctionParameter, types []Type) []extentFact {
	outer := tc.extentFacts
	tc.extentFacts = nil
	tc.forgetConjunctions()
	for i, param := range params {
		if i < len(types) {
			tc.pushExtentFacts(tc.refinementFacts(param.Name.Value, types[i]))
		}
	}
	return outer
}

type shadowedExtentFact struct {
	index int
	prior extentFact
}

// A pattern or quantifier introduces a new binding even when it names an
// outer scalar, Bool condition, or field-path root. Keep each outer fact
// in its stack slot so writes to its other participants still invalidate
// it, while making the fact unavailable inside the binder's scope.
func (tc *TypeChecker) hideBinderFacts(bindings map[string]*TypeScheme) []shadowedExtentFact {
	if len(bindings) == 0 {
		return nil
	}
	var saved []shadowedExtentFact
	for i := range tc.extentFacts {
		fact := &tc.extentFacts[i]
		if fact.dead {
			continue
		}
		prior := *fact
		hide := func(path string) string {
			root := pathRoot(path)
			if _, shadowed := bindings[root]; !shadowed {
				return path
			}
			fact.kind = factShadowed
			// A call may still write a hidden global. Preserve its name
			// for that invalidation even while the fact is unavailable.
			if tc.globalIndexNames[root] {
				return path
			}
			return ""
		}
		fact.container = hide(fact.container)
		fact.other = hide(fact.other)
		fact.via = hide(fact.via)
		if fact.condition != nil {
			if _, shadowed := bindings[fact.condition.Value]; shadowed {
				fact.kind = factShadowed
				fact.condition = nil
			}
		}
		if *fact != prior {
			saved = append(saved, shadowedExtentFact{i, prior})
		}
	}
	if len(saved) > 0 {
		tc.forgetConjunctions()
	}
	return saved
}

func (tc *TypeChecker) restoreBinderFacts(saved []shadowedExtentFact) {
	if len(saved) > 0 {
		tc.forgetConjunctions()
	}
	for _, entry := range saved {
		fact := &tc.extentFacts[entry.index]
		dead := fact.dead
		*fact = entry.prior
		fact.dead = dead
	}
}

// enterArmFacts gives the TRUE arm of a Bool ?-match the facts its
// condition establishes (the sugar lowers `cond ? a | b` to true/false
// literal arms, so the true arm is the fall-through under the check).
func (tc *TypeChecker) enterArmFacts(match *ast.MatchExpression, arm *ast.MatchArm) int {
	literal, isLiteral := arm.Pattern.(*ast.LiteralPattern)
	if !isLiteral {
		return len(tc.extentFacts)
	}
	flag, isBool := literal.Value.(*ast.Boolean)
	if !isBool || !flag.Value {
		return len(tc.extentFacts)
	}
	return tc.enterFactScope(match.Scrutinee)
}

// lowerBoundsSurviving names the bindings whose literal lower bounds a
// loop keeps alive through its body: the loop's own condition bounds the
// binding above, far enough below the top of its type that the increment
// cannot wrap (incrementFits), and the body's only write to it is the
// trailing `i = i + c` with c a literal, which then only raises it
// (Oak.Extents.increment_keeps_lower_bound, increment_without_wrap). Any
// other write kills the bound on entry like every other fact.
func (tc *TypeChecker) lowerBoundsSurviving(loop *ast.WhileStatement, conditionFacts []extentFact) map[string]bool {
	keep := map[string]bool{}
	if loop == nil || loop.Body == nil || len(loop.Body.Statements) == 0 {
		return keep
	}
	var name string
	var value ast.Expression
	switch last := loop.Body.Statements[len(loop.Body.Statements)-1].(type) {
	case *ast.AssignmentStatement:
		if last.Name == nil {
			return keep
		}
		name, value = last.Name.Value, last.Value
	case *ast.IndexAssignmentStatement:
		if last.Target == nil || !last.Target.Dot {
			return keep
		}
		path, isPath := pathOf(last.Target)
		if !isPath {
			return keep
		}
		name, value = path, last.Value
	default:
		return keep
	}
	increment, isIncrement := value.(*ast.InfixExpression)
	if !isIncrement || increment.Operator != "+" {
		return keep
	}
	var step int64
	incrementOf := func(a, b ast.Expression) bool {
		path, isPath := pathOf(a)
		if !isPath || path != name {
			return false
		}
		c, isConst := constantIndex(b)
		if !isConst || c < 0 {
			return false
		}
		step = c
		return true
	}
	if !incrementOf(increment.Left, increment.Right) && !incrementOf(increment.Right, increment.Left) {
		return keep
	}
	bounded := false
	for _, fact := range conditionFacts {
		if (fact.kind == factIndexLit || fact.kind == factIndexBound) && fact.other == name && fact.offset == 0 {
			bounded = true
		}
	}
	if !bounded || assignsAny(loop.Body, map[string]bool{name: true}, true) || assignsAny(loop.Condition, map[string]bool{name: true}, false) {
		return keep
	}
	if !tc.incrementFits(loop.Condition, name, step) {
		return keep
	}
	keep[name] = true
	return keep
}

// incrementFits reports whether `name = name + step` at the end of an
// iteration cannot wrap: one of the loop condition's own comparisons puts
// name at or below a number, and that number plus step is still a value of
// name's type. This is the hypothesis of Oak.Extents.increment_without_wrap
// (`i < U` and `U + c <= 2^w`; `2^(w-1)` for a signed type), without which
// a lower bound does not survive the increment: `i: u8 = 16` under
// `while i < u8(64)` with `i = i + u8(255)` is 15 after one iteration, and
// `w[i - u8(16)]` is `w[255]` (docs/spec/50-borrowing.md, lower bound and
// subtraction).
//
// The number is read from the condition's syntax and from declared types,
// never from a fact: the condition is evaluated before every iteration and
// the body does not write name before the increment, so it holds there
// whatever else the loop writes.
func (tc *TypeChecker) incrementFits(cond ast.Expression, name string, step int64) bool {
	top, signed, isInteger := tc.integerTop(name)
	if !isInteger || step < 0 {
		return false
	}
	infix, isInfix := cond.(*ast.InfixExpression)
	if !isInfix {
		return false
	}
	if infix.Operator == "&&" {
		// Both conjuncts held when the body was entered: either may bound.
		return tc.incrementFits(infix.Left, name, step) || tc.incrementFits(infix.Right, name, step)
	}
	// Read the comparison as `name < other` or `name <= other`.
	var other ast.Expression
	var inclusive bool
	left, leftIsPath := pathOf(infix.Left)
	right, rightIsPath := pathOf(infix.Right)
	switch {
	case leftIsPath && left == name && (infix.Operator == "<" || infix.Operator == "<="):
		other, inclusive = infix.Right, infix.Operator == "<="
	case rightIsPath && right == name && (infix.Operator == ">" || infix.Operator == ">="):
		other, inclusive = infix.Left, infix.Operator == ">="
	default:
		return false
	}
	// most is the largest value other can have, so name is at most `most`
	// under `<=` and at most `most - 1` under `<`.
	var most uint64
	if k, isConst := tc.extentConstant(other); isConst {
		if k < 0 {
			return false
		}
		most = uint64(k)
	} else if container, isLen := lenOf(other); isLen {
		// A length is a u32 and is compared unsigned.
		if signed {
			return false
		}
		most = tc.lengthTop(container)
	} else if path, isPath := pathOf(other); isPath && path != name {
		otherTop, otherSigned, otherIsInteger := tc.integerTop(path)
		if !otherIsInteger || otherSigned != signed {
			return false
		}
		most = otherTop
	} else {
		return false
	}
	if !inclusive {
		if most == 0 {
			return false
		}
		most--
	}
	return most <= top && uint64(step) <= top-most
}

// pathType is the declared type of a binding or of a field path rooted at
// one (`i`, `t.filled`).
func (tc *TypeChecker) pathType(path string) (Type, bool) {
	parts := strings.Split(path, ".")
	typ, ok := tc.env.GetType(parts[0])
	if !ok {
		return nil, false
	}
	for _, field := range parts[1:] {
		record, isRecord := typ.(*RecordType)
		if !isRecord {
			return nil, false
		}
		if typ, ok = record.Fields[field]; !ok {
			return nil, false
		}
	}
	return typ, typ != nil
}

// integerTop is the largest value a binding or field path of fixed-width
// integer type can hold, and whether the type is signed: 2^w - 1, or
// 2^(w-1) - 1 for a signed type. A type wider than 64 bits has no answer
// here, and neither has anything that is not an integer.
func (tc *TypeChecker) integerTop(path string) (top uint64, signed bool, ok bool) {
	typ, found := tc.pathType(path)
	if !found {
		return 0, false, false
	}
	primitive, isPrimitive := typ.(*PrimitiveType)
	if !isPrimitive {
		return 0, false, false
	}
	fixed := tc.FixedWidthName(primitive.Name)
	width := PrimitiveBits(fixed)
	if fixed == "" || width <= 0 || width > 64 {
		return 0, false, false
	}
	signed = fixed[0] == 'i'
	if signed {
		width--
	}
	if width == 64 {
		return math.MaxUint64, signed, true
	}
	return uint64(1)<<uint(width) - 1, signed, true
}

// lengthTop is the largest value `len(container)` can have: the declared
// extent of an owned array, and otherwise the largest u32, the type the
// checker gives `len` of every container (checkInvocationExpression).
func (tc *TypeChecker) lengthTop(container string) uint64 {
	if typ, found := tc.pathType(container); found {
		if array, isArray := typ.(*ArrayType); isArray && array.Length >= 0 && !array.IsSlice && !array.IsSpan {
			return uint64(array.Length)
		}
	}
	return math.MaxUint32
}

// midpointOf reads `a + (b - a) / K` (either operand order of the sum)
// with K a literal of at least 2, and names a and b.
func midpointOf(expr ast.Expression) (low, high string, ok bool) {
	sum, isInfix := expr.(*ast.InfixExpression)
	if !isInfix || sum.Operator != "+" {
		return "", "", false
	}
	for _, order := range [][2]ast.Expression{{sum.Left, sum.Right}, {sum.Right, sum.Left}} {
		base, isPath := pathOf(order[0])
		div, isDiv := order[1].(*ast.InfixExpression)
		if !isPath || !isDiv || div.Operator != "/" {
			continue
		}
		k, isConst := constantIndex(div.Right)
		diff, isDiff := div.Left.(*ast.InfixExpression)
		if !isConst || k < 2 || !isDiff || diff.Operator != "-" {
			continue
		}
		upper, upperIsPath := pathOf(diff.Left)
		lower, lowerIsPath := pathOf(diff.Right)
		if upperIsPath && lowerIsPath && lower == base {
			return base, upper, true
		}
	}
	return "", "", false
}

// belowLive reports a live `low < high` relation between two bindings.
func (tc *TypeChecker) belowLive(low, high string) bool {
	for _, fact := range tc.extentFacts {
		if !fact.dead && fact.kind == factBelow && fact.other == low && fact.via == high {
			return true
		}
	}
	return false
}

// upperBoundsSurviving names the bindings whose upper bounds a loop keeps
// alive through its body: the body's first statement declares the
// midpoint `m = a + (x - a) / K` under the loop's own guard `a < x`, m is
// never written again, and every write to x in the body is `x = m` —
// which only lowers x (Oak.Extents.midpoint_under_bound,
// decreasing_keeps_upper_bound). This is the binary search: `hi = mid`
// keeps `hi <= len(keys)`, so `keys[mid]` is proven on every iteration.
func (tc *TypeChecker) upperBoundsSurviving(loop *ast.WhileStatement, conditionFacts []extentFact) map[string]bool {
	keep := map[string]bool{}
	if loop == nil || loop.Body == nil || len(loop.Body.Statements) == 0 {
		return keep
	}
	decl, isDecl := loop.Body.Statements[0].(*ast.VariableDeclaration)
	if !isDecl || decl.Name == nil || decl.Value == nil {
		return keep
	}
	low, high, isMidpoint := midpointOf(decl.Value)
	if !isMidpoint || strings.Contains(high, ".") || strings.Contains(low, ".") ||
		!tc.nonNegativeBound(low) || !tc.nonNegativeBound(high) {
		return keep
	}
	below := false
	for _, fact := range conditionFacts {
		if fact.kind == factBelow && !fact.viaBinding && fact.other == low && fact.via == high {
			below = true
		}
	}
	if !below {
		return keep
	}
	m := decl.Name.Value
	rest := &ast.BlockStatement{Statements: loop.Body.Statements[1:]}
	if assignsAny(rest, map[string]bool{m: true}, false) || assignsAny(loop.Condition, map[string]bool{m: true, high: true}, false) {
		return keep
	}
	var writes []ast.Expression
	if !collectAssignments(rest, high, &writes) || len(writes) == 0 {
		return keep
	}
	for _, write := range writes {
		if ident, isIdent := write.(*ast.Identifier); !isIdent || ident.Value != m {
			return keep
		}
	}
	keep[high] = true
	return keep
}

// collectAssignments gathers the values written to a plain binding
// anywhere in the node, declarations included, reporting whether every
// visited AST node kind was recognized.
func collectAssignments(node ast.Node, name string, into *[]ast.Expression) bool {
	return !anyAssignment(node, nil, func(path string, value ast.Expression) bool {
		if path == name {
			*into = append(*into, value)
		}
		return false
	})
}

// killFactsAssignedByExcept kills the facts a loop invalidates, keeping
// the literal lower bounds of the bindings lowerBoundsSurviving names and
// the upper bounds of the bindings upperBoundsSurviving names.
func (tc *TypeChecker) killFactsAssignedByExcept(node ast.Node, keepLower, keepUpper map[string]bool) {
	names := map[string]bool{}
	if !assignedNames(node, names) {
		tc.killAllFacts()
		return
	}
	if len(names) == 0 {
		return
	}
	for i := range tc.extentFacts {
		fact := &tc.extentFacts[i]
		if fact.kind == factLowerLit && keepLower[fact.other] {
			continue
		}
		switch fact.kind {
		case factUpperBound, factIndexLit, factDivUpper, factDivIndex, factIndexBound:
			if keepUpper[fact.other] {
				continue
			}
		}
		if !fact.dead && fact.dependsOn(names) {
			fact.dead = true
			tc.forgetConjunctions()
		}
	}
}

// loopExitFact is the lower bound a loop leaves behind: `while i < K` (a
// bare comparison with a literal, no break in the body) exits with K <= i
// (Oak.Extents.loop_exit_lower_bound); `i <= K` exits with K + 1 <= i.
func (tc *TypeChecker) loopExitFact(loop *ast.WhileStatement) []extentFact {
	infix, ok := loop.Condition.(*ast.InfixExpression)
	if !ok || containsBreak(loop.Body) {
		return nil
	}
	index, offset, isIndex := offsetIndex(infix.Left)
	if !isIndex || offset != 0 || !tc.localBinding(index) {
		return nil
	}
	if _, isConst := constantIndex(infix.Left); isConst {
		return nil
	}
	k, isConst := constantIndex(infix.Right)
	if !isConst || k < 0 {
		return nil
	}
	switch infix.Operator {
	case "<":
		return []extentFact{{kind: factLowerLit, other: index, bound: k}}
	case "<=":
		if k < math.MaxInt64 {
			return []extentFact{{kind: factLowerLit, other: index, bound: k + 1}}
		}
	}
	return nil
}

// containsBreak reports whether a loop body can leave the loop early: a
// break anywhere in it outside nested loops (whose breaks are their own).
func containsBreak(node ast.Node) bool {
	switch n := node.(type) {
	case nil:
		return false
	case *ast.BreakStatement:
		return true
	case *ast.BlockStatement:
		for _, stmt := range n.Statements {
			if containsBreak(stmt) {
				return true
			}
		}
	case *ast.BlockExpression:
		return containsBreak(n.Block)
	case *ast.UnsafeBlock:
		return containsBreak(n.Body)
	case *ast.ExpressionStatement:
		return containsBreak(n.Expression)
	case *ast.MatchExpression:
		for _, arm := range n.Arms {
			if containsBreak(arm.Body) {
				return true
			}
		}
	case *ast.IfStatement:
		return true // conservative: the branches are not walked here
	}
	return false
}

// recordVectorAccessProof marks `simd.load_E(v, index)` or
// `simd.store_E(s, index, x)` proven when the live facts cover every one
// of its L lanes, `index .. index + L - 1`: a constant index under a
// min-length fact of at least `index + L` (Oak.Extents.vector_under_min_length),
// `i + j` under an offset bound `i + K < len` with `j + L - 1 <= K`
// (vector_under_offset_bound), or `i + j` under a literal bound `i < U`
// with the length known to be at least `U - 1 + j + L`
// (vector_under_literal_bound). The backend then emits the access without
// its trap check. Anything else stays checked (docs/spec/93-simd.md
// section 1.2: a load past the end traps, never reads).
func (tc *TypeChecker) recordVectorAccessProof(call *ast.InvocationExpression, member string) {
	splitAt := strings.LastIndex(member, "_")
	if splitAt <= 0 || call == nil || len(call.Arguments) < 2 {
		return
	}
	op, suffix := member[:splitAt], member[splitAt+1:]
	if op != "load" && op != "store" {
		return
	}
	tc.beginIndexAccess(call.Token)
	var lanes int64
	for _, shape := range SimdShapes {
		if shape.Suffix == suffix {
			lanes = int64(shape.Lanes)
		}
	}
	name, isPath := pathOf(call.Arguments[0])
	if lanes == 0 || !isPath || !tc.localBinding(name) {
		return
	}
	lengthAtLeast := func(n int64) bool {
		for _, fact := range tc.extentFacts {
			if !fact.dead && fact.kind == factMinLen && fact.container == name && fact.bound >= n {
				return true
			}
		}
		return false
	}
	proven := false
	if constant, isConst := constantIndex(call.Arguments[1]); isConst && constant >= 0 {
		proven = lengthAtLeast(constant + lanes)
	} else if index, offset, isIndex := offsetIndex(call.Arguments[1]); isIndex {
		for _, fact := range tc.extentFacts {
			if fact.dead || fact.other != index {
				continue
			}
			if fact.kind == factIndexBound && fact.container == name && offset+lanes-1 <= fact.offset {
				proven = true
			}
			if fact.kind == factIndexLit && fact.bound >= 1 && lengthAtLeast(fact.bound-1+offset+lanes) {
				proven = true
			}
		}
	}
	if !proven {
		return
	}
	tc.recordCheckedIndexProof(call.Token, name, nil, "index-window-in-extent", "Oak.ExtentsRefinement.indexUnder_sound", "lanes="+strconv.FormatInt(lanes, 10))
}

// singleValue reports whether an operand of a minimum yields the same value
// each time it is evaluated, and has no effect: a literal or a top-level
// integer no statement writes, a local binding or a field path rooted at
// one, or the length of a local binding or of a top-level owned array.
// `x < y ? x | y` evaluates the operand it yields twice, once in the
// condition and once in the arm, so it is the smaller of the two only for
// such operands. A call, an atomic load, a global variable (which a call
// may write) and any expression that holds one are refused:
// `next() < len(v) ? next() | len(v)` is whatever the second call returns,
// and `limit <= len(v)` taken from its length operand let a loop under
// `i < limit` read past v (docs/spec/50-borrowing.md, minimum through a
// conditional).
func (tc *TypeChecker) singleValue(operand ast.Expression) bool {
	if _, isConst := tc.extentConstant(operand); isConst {
		return true
	}
	if container, isLen := lenOf(operand); isLen {
		return tc.localBinding(container) || tc.globalStaticArray(container)
	}
	name, isPath := pathOf(operand)
	return isPath && tc.localBinding(name)
}

// conditionalMin reads a minimum spelled as a Bool conditional: `a < b ? a
// | b`, `a <= b ? a | b`, `a > b ? b | a`, `a >= b ? b | a` (the taken arm
// is the smaller operand). It returns the two operands; the declaration
// rule accepts them only when each is one value (singleValue).
func conditionalMin(expr ast.Expression) (x, y ast.Expression, ok bool) {
	match, isMatch := expr.(*ast.MatchExpression)
	if !isMatch || match.Scrutinee == nil || len(match.Arms) != 2 {
		return nil, nil, false
	}
	var whenTrue, whenFalse ast.Expression
	for i, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			lit, isBool := pattern.Value.(*ast.Boolean)
			if !isBool {
				return nil, nil, false
			}
			if lit.Value {
				whenTrue = arm.Body
			} else {
				whenFalse = arm.Body
			}
		case *ast.WildcardPattern:
			if i != 1 {
				return nil, nil, false
			}
			if whenTrue == nil {
				whenTrue = arm.Body
			} else {
				whenFalse = arm.Body
			}
		default:
			return nil, nil, false
		}
	}
	cond, isInfix := match.Scrutinee.(*ast.InfixExpression)
	if !isInfix || whenTrue == nil || whenFalse == nil {
		return nil, nil, false
	}
	same := func(a, b ast.Expression) bool { return a != nil && b != nil && a.String() == b.String() }
	switch cond.Operator {
	case "<", "<=":
		// the left operand when it is the smaller
		if same(whenTrue, cond.Left) && same(whenFalse, cond.Right) {
			return cond.Left, cond.Right, true
		}
	case ">", ">=":
		if same(whenTrue, cond.Right) && same(whenFalse, cond.Left) {
			return cond.Left, cond.Right, true
		}
	}
	return nil, nil, false
}
