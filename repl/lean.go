package repl

// Lean statements for a session's obligations (docs/spec/83-modules.md
// section 10, docs/spec/85-discipline.md). The compiler records what it
// could not discharge; this file states each open record as a named proposition over
// the formal models in spec/lean so the programmer proves it there:
//
//   - OAK-D0103 (unbounded loop): the loop is translated into Oak.Loops —
//     guard, variable representations, and the body as one simultaneous
//     assignment obtained by symbolic execution — and its termination from
//     every start is the statement. Loops outside the translatable fragment
//     are reported, never approximated.
//   - OAK-D0102 (tail cycle): the cycle's call edges are stated over
//     Oak.Discipline.Ranked, and the compiler's own rank certificate
//     discharges them, so the theorem is emitted proved.
//   - OAK-B0110 (unsafe disjointness): the two writable regions are stated
//     over Oak.Regions.Disjoint; known regions decide (an admitted
//     assumption that is false fails to elaborate), symbolic ones become
//     variables.
//
// The REPL emits the file; Lean checks it. The compiler proves nothing here.

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/borrowchecker"
	leancg "github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/modules"
)

// LeanObligations renders every open obligation of the session as a Lean
// file importing the governing models. The result elaborates under the
// repository's `lake build`; theorems whose discharge needs a programmer's
// argument are Prop-valued definitions, not admitted proofs. The explicit
// OAK-OBLIGATION marker keeps them visible as open in :lean check.
func (s *Session) LeanObligations() (string, error) {
	model, err := s.compilation(s.Source()).SemanticModel().Get()
	if err != nil {
		return "", err
	}
	var out strings.Builder
	out.WriteString("import Oak.Loops\nimport Oak.Discipline\nimport Oak.Regions\n\n")
	out.WriteString("/-! Obligations of an Oak REPL session, stated by `:lean`. Each open Prop definition\nnames a recorded assumption; it supplies no proof. Prove it separately, or refute\nthe claim and justify a corrected scope. Generated — regenerate the statements. -/\n\n")
	out.WriteString("namespace Oak.Session\n\n")
	count := 0

	// OAK-D0103: loops without a statically evident bound.
	for index, unbounded := range discipline.UnboundedLoopsWithTypes(model.Tree.Root, model.TypeChecker) {
		count++
		name := fmt.Sprintf("loop_%s_%d", identifierPart(unbounded.Function), index+1)
		line := unbounded.Loop.Token.Line
		translation, reason := translateLoop(unbounded.Loop, unbounded.Function, model.Tree.Root)
		fmt.Fprintf(&out, "/-- OAK-D0103: the loop in `%s` at repl.oak:%d has no statically evident bound. -/\n", unbounded.Function, line)
		if translation == nil {
			fmt.Fprintf(&out, "-- OAK-OBLIGATION %s_terminates: unsupported\n", name)
			fmt.Fprintf(&out, "-- Not translatable into Oak.Loops: %s.\n-- State the loop's termination by hand over Oak.Loops or Oak.BoundedLoop.\n\n", reason)
			continue
		}
		fmt.Fprintf(&out, "-- variables: %s\n", legend(translation.variables))
		if len(translation.arrays) != 0 {
			fmt.Fprintf(&out, "-- arrays: %s\n", legend(translation.arrays))
		}
		if len(translation.functions) != 0 {
			fmt.Fprintf(&out, "-- uninterpreted functions (constrain F with hypotheses): %s\n", legend(translation.functions))
		}
		fmt.Fprintf(&out, "def %s : Oak.Loops.Loop :=\n  { guard := %s,\n    body := [%s],\n    writes := [%s] }\n\n", name, translation.guard, strings.Join(translation.assigns, ",\n            "), strings.Join(translation.writes, ",\n              "))
		fmt.Fprintf(&out, "-- OAK-OBLIGATION %s_terminates: open\ndef %s_terminates : Prop :=\n  ∀ (F : Oak.Loops.Funs) (s : Oak.Loops.State), Oak.Loops.Terminates F %s s\n", name, name, name)
		fmt.Fprintf(&out, "-- Possible discharge in a separate theorem: intro F; exact Oak.Loops.ranking_terminates F %s (fun s => <rank>) (by intro s h; <decrease>)\n", name)
		out.WriteString("\n")
	}

	// OAK-D0102: tail-only cycles, discharged by the recorded certificate.
	analysis := discipline.AnalyzeProgramWithTypes(model.Tree.Root, model.TypeChecker)
	for index, cycle := range analysis.TailCycles {
		count++
		members := map[string]int{}
		for i, member := range cycle.Members {
			members[member] = i
		}
		edges := make([]string, 0, len(cycle.Edges))
		for _, edge := range cycle.Edges {
			edges = append(edges, fmt.Sprintf("(%d, %d)", members[edge.Caller], members[edge.Callee]))
		}
		sort.Strings(edges)
		name := fmt.Sprintf("cycle_%d", index+1)
		legend := make([]string, 0, len(cycle.Members))
		for i, member := range cycle.Members {
			legend = append(legend, fmt.Sprintf("%d ↦ `%s`", i, modules.DemangleText(member)))
		}
		fmt.Fprintf(&out, "/-- OAK-D0102: tail recursion through %s relies on tail-call elimination.\nFunctions: %s. Every internal call is a tail call, so the constant rank\ncertificate the compiler computed satisfies Oak.Discipline.Ranked. -/\n", strings.Join(demangleAll(cycle.Members), ", "), strings.Join(legend, ", "))
		fmt.Fprintf(&out, "theorem %s_ranked : ∃ rank : Nat → Nat, Oak.Discipline.Ranked [] [%s] rank :=\n  ⟨fun _ => 0, by simp [Oak.Discipline.Ranked]⟩\n\n", name, strings.Join(edges, ", "))
	}

	// OAK-B0110: admitted writable-disjointness assumptions.
	index := 0
	for _, d := range model.Diagnostics {
		if d == nil || d.Code != string(borrowchecker.CodeUnsafeAssumption) {
			continue
		}
		data, ok := d.Data.(borrowchecker.UnsafeAssumptionData)
		if !ok {
			continue
		}
		index++
		count++
		name := fmt.Sprintf("unsafe_%d", index)
		fmt.Fprintf(&out, "/-- OAK-B0110 at repl.oak:%d: %s -/\n", d.Range.Start.Line+1, strings.ReplaceAll(d.Title, "-/", "- /"))
		switch {
		case data.Requested.Known && data.Existing.Known:
			requested := fmt.Sprintf("⟨%d, %d⟩", data.Requested.Lo, data.Requested.Hi)
			existing := fmt.Sprintf("⟨%d, %d⟩", data.Existing.Lo, data.Existing.Hi)
			if regionsDisjoint(data.Requested, data.Existing) {
				fmt.Fprintf(&out, "theorem %s_disjoint : Oak.Regions.Disjoint %s %s := by decide\n\n", name, requested, existing)
			} else {
				fmt.Fprintf(&out, "-- The regions overlap: the admitted assumption is false.\ntheorem %s_overlaps : ¬ Oak.Regions.Disjoint %s %s := by decide\n\n", name, requested, existing)
			}
		default:
			fmt.Fprintf(&out, "-- `%s` is %s, `%s` is %s; constrain the symbolic region(s) and prove.\n", data.RequestedName, describeFact(data.Requested), data.ExistingName, describeFact(data.Existing))
			fmt.Fprintf(&out, "-- OAK-OBLIGATION %s_disjoint: open\ndef %s_disjoint : Prop :=\n  ∀ (requested existing : Oak.Regions.Region)%s,\n    Oak.Regions.Disjoint requested existing\n\n", name, name, factHypotheses(data))
		}
	}

	count += writeOperatorLaws(&out, model)

	if count == 0 {
		out.WriteString("-- No recorded assumptions: every check in the session is discharged statically or trapped at runtime.\n\n")
	}
	out.WriteString("end Oak.Session\n")
	return out.String(), nil
}

// writeOperatorLaws states each declared operator law (docs/spec/10-syntax.md
// section 14a) as a theorem over the extracted definition of the operator's
// function (docs/spec/95-extraction.md), so the author's claim can be proved
// rather than repeated. The functions the laws name are extracted once into
// the nested namespace `Defs`; a function outside the extracted subset gets
// its statement in a comment instead. Returns the number of laws stated.
func writeOperatorLaws(out *strings.Builder, model *compiler.SemanticModel) int {
	if model == nil || model.TypeChecker == nil {
		return 0
	}
	laws := model.TypeChecker.OperatorLaws()
	if len(laws) == 0 {
		return 0
	}
	roots := map[string]bool{}
	for _, law := range laws {
		roots[law.Function] = true
		// An identity element is part of the proposition even when the
		// operator body never calls it. Extract its definition as well.
		if law.Law == "identity" {
			switch element := law.Argument.(type) {
			case *ast.Identifier:
				roots[element.Value] = true
			case *ast.InvocationExpression:
				if fn, ok := element.Function.(*ast.Identifier); ok && len(element.Arguments) == 0 {
					roots[fn.Value] = true
				}
			}
		}
	}
	extracted, err := leancg.Emit(model.Tree.Root, model.TypeChecker, "Defs", roots)
	out.WriteString("/-! Declared operator laws: each is the author's claim, stated here over the\nextracted definition so it can be proved. A regrouping backend relies on the\nlaw; an open proposition supplies no proof and leaves that grouping trusted. -/\n\n")
	if err != nil {
		fmt.Fprintf(out, "-- The operator functions are outside the extracted subset (%s); the laws are\n-- stated informally.\n\n", err)
	} else {
		out.WriteString(extracted)
		out.WriteString("\n")
	}
	stated := 0
	for _, law := range laws {
		fn := identifierPart(modules.DemangleText(law.Function))
		typ := identifierPart(modules.DemangleText(law.Type))
		name := fmt.Sprintf("law_%s_%s", fn, law.Law)
		declared := law.Law
		if law.Argument != nil {
			declared = fmt.Sprintf("%s(%s)", law.Law, law.Argument.String())
		}
		if law.Symbol != "" {
			fmt.Fprintf(out, "/-- `operator(%s) %s` on `%s` declares `%s`. -/\n", law.Symbol, fn, typ, declared)
		} else {
			fmt.Fprintf(out, "/-- `%s` on `%s` declares `%s`. -/\n", fn, typ, declared)
		}
		// The informal statements spell an operator infix and a plain
		// function applied.
		app := func(a, b string) string {
			if law.Symbol != "" {
				return a + " " + law.Symbol + " " + b
			}
			return fn + " " + a + " " + b
		}
		// The identity element in Lean: a nullary function `zero()` (or its
		// bare name) is `Defs.zero fuel`, an Option like every extracted
		// definition; any other element is stated informally.
		element, elementOK := "", false
		if law.Law == "identity" {
			element, elementOK = leanElement(law.Argument)
		}
		if err != nil || (law.Law == "identity" && !elementOK) {
			if law.Law == "identity" {
				fmt.Fprintf(out, "-- OAK-OBLIGATION %s_left: unsupported\n-- OAK-OBLIGATION %s_right: unsupported\n", name, name)
			} else {
				fmt.Fprintf(out, "-- OAK-OBLIGATION %s: unsupported\n", name)
			}
		}
		// Infer operand types from the extracted function applications. A
		// source scalar name such as u32 is not a declaration in Defs.
		switch {
		case err != nil && law.Law == "associative":
			fmt.Fprintf(out, "-- theorem %s : ∀ a b c, %s = %s\n\n", name, app("("+app("a", "b")+")", "c"), app("a", "("+app("b", "c")+")"))
		case err != nil && law.Law == "commutative":
			fmt.Fprintf(out, "-- theorem %s : ∀ a b, %s = %s\n\n", name, app("a", "b"), app("b", "a"))
		case err != nil && law.Law == "idempotent":
			fmt.Fprintf(out, "-- theorem %s : ∀ a, %s = a\n\n", name, app("a", "a"))
		case err != nil || (law.Law == "identity" && !elementOK):
			element := law.Argument.String()
			fmt.Fprintf(out, "-- theorem %s_left : ∀ a, %s = a\n-- theorem %s_right : ∀ a, %s = a\n\n", name, app(element, "a"), name, app("a", element))
		case law.Law == "associative":
			fmt.Fprintf(out, "-- OAK-OBLIGATION %s: open\ndef %s : Prop :=\n  ∀ (a b c : _) (fuel : Nat),\n    (Defs.%s a b fuel >>= fun ab => Defs.%s ab c fuel) = (Defs.%s b c fuel >>= fun bc => Defs.%s a bc fuel)\n\n", name, name, fn, fn, fn, fn)
		case law.Law == "commutative":
			fmt.Fprintf(out, "-- OAK-OBLIGATION %s: open\ndef %s : Prop :=\n  ∀ (a b : _) (fuel : Nat),\n    Defs.%s a b fuel = Defs.%s b a fuel\n\n", name, name, fn, fn)
		case law.Law == "idempotent":
			fmt.Fprintf(out, "-- OAK-OBLIGATION %s: open\ndef %s : Prop :=\n  ∀ (a : _) (fuel : Nat),\n    Defs.%s a a fuel = some a\n\n", name, name, fn)
		default: // identity, with an extracted element
			fmt.Fprintf(out, "-- OAK-OBLIGATION %s_left: open\ndef %s_left : Prop :=\n  ∀ (a : _) (fuel : Nat),\n    (Defs.%s fuel >>= fun e => Defs.%s e a fuel) = some a\n\n", name, name, element, fn)
			fmt.Fprintf(out, "-- OAK-OBLIGATION %s_right: open\ndef %s_right : Prop :=\n  ∀ (a : _) (fuel : Nat),\n    (Defs.%s fuel >>= fun e => Defs.%s a e fuel) = some a\n\n", name, name, element, fn)
			stated++
		}
		stated++
	}
	return stated
}

// leanElement names the extracted definition an identity element refers
// to: `zero()` or `zero` is `Defs.zero`. Other expressions are not stated.
func leanElement(e ast.Expression) (string, bool) {
	switch n := e.(type) {
	case *ast.Identifier:
		return identifierPart(modules.DemangleText(n.Value)), true
	case *ast.InvocationExpression:
		if fn, ok := n.Function.(*ast.Identifier); ok && len(n.Arguments) == 0 {
			return identifierPart(modules.DemangleText(fn.Value)), true
		}
	}
	return "", false
}

func regionsDisjoint(a, b borrowchecker.RegionFact) bool {
	return a.Hi <= b.Lo || b.Hi <= a.Lo || a.Hi <= a.Lo || b.Hi <= b.Lo
}

func describeFact(fact borrowchecker.RegionFact) string {
	if fact.Known {
		return fmt.Sprintf("[%d, %d)", fact.Lo, fact.Hi)
	}
	return "a symbolic region"
}

func factHypotheses(data borrowchecker.UnsafeAssumptionData) string {
	var parts []string
	if data.Requested.Known {
		parts = append(parts, fmt.Sprintf(" (hr : requested = ⟨%d, %d⟩)", data.Requested.Lo, data.Requested.Hi))
	}
	if data.Existing.Known {
		parts = append(parts, fmt.Sprintf(" (he : existing = ⟨%d, %d⟩)", data.Existing.Lo, data.Existing.Hi))
	}
	return strings.Join(parts, "")
}

func demangleAll(names []string) []string {
	out := make([]string, 0, len(names))
	for _, name := range names {
		out = append(out, "`"+modules.DemangleText(name)+"`")
	}
	return out
}

func identifierPart(name string) string {
	if name == "" {
		return "toplevel"
	}
	var b strings.Builder
	for _, r := range modules.DemangleText(name) {
		switch {
		case r >= 'a' && r <= 'z', r >= 'A' && r <= 'Z', r >= '0' && r <= '9':
			b.WriteRune(r)
		default:
			b.WriteByte('_')
		}
	}
	return b.String()
}

// loopTranslation is a loop rendered in Oak.Loops terms.
type loopTranslation struct {
	guard     string
	assigns   []string
	writes    []string
	variables []string // variable index -> source name
	arrays    []string // array index -> source name
	functions []string // uninterpreted function index -> source name
}

func legend(names []string) string {
	parts := make([]string, 0, len(names))
	for i, name := range names {
		parts = append(parts, fmt.Sprintf("%d ↦ `%s`", i, modules.DemangleText(name)))
	}
	return strings.Join(parts, ", ")
}

// translator symbolically executes a loop body over the fragment Oak.Loops
// models. Variables and arrays are indices; the symbolic state maps each
// assigned variable to the Lean expression of its value in terms of the
// pre-iteration state, and each written array to its pending writes.
type translator struct {
	program   *ast.Program
	function  string
	names     map[string]int
	variables []string
	arrayIDs  map[string]int
	arrays    []string
	funcIDs   map[string]int
	functions []string
	types     map[string]string // Lean Ty per variable, "" unknown
	elements  map[string]string // Lean Ty per array element, "" unknown
	inlining  map[string]bool   // callees on the inlining stack
	shapes    map[string][]recordField
	err       string
}

// symbolicState is the in-iteration view: variable values as the program
// stored them (wrapped), loop-local declarations, and pending array writes
// in program order.
type symbolicState struct {
	vars    map[string]string
	locals  map[string]string // loop-local declaration -> Lean type
	records map[string]string // loop-local record declaration -> record type
	writes  map[string][]pendingWrite
}

type pendingWrite struct {
	index, value, ty string
}

func newSymbolicState() *symbolicState {
	return &symbolicState{vars: map[string]string{}, locals: map[string]string{}, records: map[string]string{}, writes: map[string][]pendingWrite{}}
}

func (st *symbolicState) clone() *symbolicState {
	copy := newSymbolicState()
	for k, v := range st.vars {
		copy.vars[k] = v
	}
	for k, v := range st.locals {
		copy.locals[k] = v
	}
	for k, v := range st.records {
		copy.records[k] = v
	}
	for k, v := range st.writes {
		copy.writes[k] = append([]pendingWrite(nil), v...)
	}
	return copy
}

// results collects what a body (or an arm) assigned: the unwrapped final
// value of each variable in order, and the writes it performed.
type results struct {
	order    []string
	assigned map[string]string
	writes   []string
}

func newResults() *results { return &results{assigned: map[string]string{}} }

// translateLoop returns the translation or the reason none exists.
func translateLoop(loop *ast.WhileStatement, function string, program *ast.Program) (*loopTranslation, string) {
	t := &translator{program: program, function: function, names: map[string]int{}, arrayIDs: map[string]int{}, funcIDs: map[string]int{}, types: map[string]string{}, elements: map[string]string{}, inlining: map[string]bool{}, shapes: map[string][]recordField{}}
	guard, _ := t.expr(loop.Condition, newSymbolicState())
	if t.err != "" {
		return nil, t.err
	}
	state, out := newSymbolicState(), newResults()
	t.block(loop.Body, state, out)
	if t.err != "" {
		return nil, t.err
	}
	translation := &loopTranslation{guard: guard, writes: out.writes}
	for _, name := range out.order {
		translation.assigns = append(translation.assigns, fmt.Sprintf("{ var := %d, ty := %s, value := %s }", t.names[name], t.typeOf(name), out.assigned[name]))
	}
	translation.variables, translation.arrays, translation.functions = t.variables, t.arrays, t.functions
	return translation, ""
}

func (t *translator) fail(format string, args ...interface{}) string {
	if t.err == "" {
		t.err = fmt.Sprintf(format, args...)
	}
	return "sorry"
}

func (t *translator) index(name string) int {
	if i, ok := t.names[name]; ok {
		return i
	}
	t.names[name] = len(t.variables)
	t.variables = append(t.variables, name)
	return t.names[name]
}

func (t *translator) arrayIndex(name string) int {
	if i, ok := t.arrayIDs[name]; ok {
		return i
	}
	t.arrayIDs[name] = len(t.arrays)
	t.arrays = append(t.arrays, name)
	return t.arrayIDs[name]
}

func (t *translator) functionIndex(name string) int {
	if i, ok := t.funcIDs[name]; ok {
		return i
	}
	t.funcIDs[name] = len(t.functions)
	t.functions = append(t.functions, name)
	return t.funcIDs[name]
}

// block executes statements sequentially, threading the symbolic state.
func (t *translator) block(block *ast.BlockStatement, state *symbolicState, out *results) {
	if block == nil {
		return
	}
	for _, stmt := range block.Statements {
		t.statement(stmt, state, out)
		if t.err != "" {
			return
		}
	}
}

// assign records a variable's new symbolic value. Later reads in the same
// iteration see the value as the program stored it, wrapped to the
// variable's representation; the emitted assignment carries the unwrapped
// expression, which Loop.step wraps.
func (t *translator) assign(name, value string, state *symbolicState, out *results) {
	if _, local := state.locals[name]; local {
		t.fail("the loop-local `%s` is reassigned; loop-local declarations are single-assignment in the fragment", name)
		return
	}
	ty := t.typeOf(name)
	if ty == "" {
		t.fail("the representation of `%s` is not evident (declare it with an integer or Bool type)", name)
		return
	}
	t.index(name)
	if _, seen := out.assigned[name]; !seen {
		out.order = append(out.order, name)
	}
	state.vars[name] = fmt.Sprintf("(.wrap %s %s)", ty, value)
	out.assigned[name] = value
}

func (t *translator) statement(stmt ast.Statement, state *symbolicState, out *results) {
	switch s := stmt.(type) {
	case *ast.AssignmentStatement:
		if s.Name == nil {
			t.fail("an assignment without a target")
			return
		}
		if record := t.recordOf(s.Name.Value, state); record != "" {
			t.assignRecord(place{name: s.Name.Value, record: record}, record, s.Value, state, out)
			return
		}
		t.index(s.Name.Value)
		value, _ := t.expr(s.Value, state)
		t.assign(s.Name.Value, value, state, out)
	case *ast.VariableDeclaration:
		// A loop-local declaration is substituted where it is read; it is
		// never part of the loop's state. A record-typed local is one
		// local per leaf.
		if s.Name == nil {
			t.fail("a declaration without a name")
			return
		}
		record := ""
		if id, ok := s.Type.(*ast.Identifier); ok && t.recordShape(id.Value) != nil {
			record = id.Value
		} else if literal, ok := s.Value.(*ast.RecordLiteral); ok && literal.TypeName != nil && t.recordShape(literal.TypeName.Value) != nil {
			record = literal.TypeName.Value
		} else if call, ok := s.Value.(*ast.InvocationExpression); ok {
			if typeName, variant := t.constructorOf(call.Function); variant != nil {
				record = typeName
			}
		} else if typeName, variant := t.constructorOf(s.Value); variant != nil {
			record = typeName
		} else if ve, ok := s.Value.(*ast.VariantExpression); ok && ve.TypeName != nil && t.adtVariants(ve.TypeName.Value) != nil {
			record = ve.TypeName.Value
		}
		if record != "" {
			values := t.recordValue(s.Value, record, state)
			if t.err != "" {
				return
			}
			state.records[s.Name.Value] = record
			for _, leaf := range t.recordShape(record) {
				name := s.Name.Value + "." + leaf.path
				state.locals[name] = leaf.ty
				state.vars[name] = fmt.Sprintf("(.wrap %s %s)", leaf.ty, values[leaf.path])
			}
			return
		}
		value, inferred := t.expr(s.Value, state)
		ty := leanType(s.Type)
		if ty == "" {
			ty = inferred
		}
		if ty == "" {
			t.fail("the representation of the loop-local `%s` is not evident (annotate it)", s.Name.Value)
			return
		}
		state.locals[s.Name.Value] = ty
		state.vars[s.Name.Value] = fmt.Sprintf("(.wrap %s %s)", ty, value)
	case *ast.IndexAssignmentStatement:
		t.store(s, state, out)
	case *ast.ExpressionStatement:
		match, isMatch := s.Expression.(*ast.MatchExpression)
		if !isMatch {
			t.fail("the body contains a statement outside the fragment (%T)", s.Expression)
			return
		}
		if boolArms(match) == nil {
			t.sumConditional(match, state, out)
			return
		}
		t.conditional(match, state, out)
	case *ast.BlockStatement:
		t.block(s, state, out)
	case *ast.WhileStatement:
		t.fail("the body contains a nested loop")
	default:
		t.fail("the body contains a statement outside the fragment (%T)", stmt)
	}
}

// store executes `arr[index] = value`: the write joins the iteration's
// writes, and later reads of the array in the same iteration see it.
func (t *translator) store(s *ast.IndexAssignmentStatement, state *symbolicState, out *results) {
	if s.Target == nil {
		t.fail("a store without a target")
		return
	}
	place := t.place(s.Target, state)
	if t.err != "" {
		return
	}
	if place.record != "" {
		// A whole-record store assigns every field.
		t.assignRecord(place, place.record, s.Value, state, out)
		return
	}
	if place.array == "" {
		// A field store is an assignment to the flattened variable.
		value, _ := t.expr(s.Value, state)
		t.assign(place.name, value, state, out)
		return
	}
	ty := t.elementType(place.array)
	if ty == "" {
		t.fail("the element representation of `%s` is not evident (declare it as [N]T with an integer, Bool, or record element type)", place.array)
		return
	}
	id := t.arrayIndex(place.array)
	value, _ := t.expr(s.Value, state)
	if t.err != "" {
		return
	}
	write := pendingWrite{index: place.index, value: value, ty: ty}
	state.writes[place.array] = append(state.writes[place.array], write)
	out.writes = append(out.writes, fmt.Sprintf("{ arr := %d, ty := %s, index := %s, value := %s }", id, ty, place.index, value))
}

// place is a resolved lvalue or rvalue path: a (flattened) variable
// `name`, an element `array[index]` of a (flattened) array, or a whole
// record of type `record` rooted at `name`.
type place struct {
	name   string
	array  string
	index  string
	record string
}

// place resolves `root.f.g`, `root[i]`, `root[i].f.g`, or a bare record
// variable. Records are flattened: a field path is a variable or array named
// by the path (docs/spec/83-modules.md section 10).
func (t *translator) place(expr ast.Expression, state *symbolicState) place {
	var fields []string
	var root *ast.Identifier
	var indexExpr ast.Expression
	current := expr
	for root == nil {
		switch e := current.(type) {
		case *ast.Identifier:
			root = e
		case *ast.IndexExpression:
			if e.Dot {
				field, ok := e.Index.(*ast.Identifier)
				if !ok {
					t.fail("field access `%s` is outside the fragment", e.String())
					return place{}
				}
				fields = append([]string{field.Value}, fields...)
				current = e.Left
				continue
			}
			if indexExpr != nil {
				t.fail("nested indexing `%s` is outside the fragment", e.String())
				return place{}
			}
			indexExpr = e.Index
			current = e.Left
		default:
			t.fail("`%s` is not a variable, field, or element in the fragment", expr.String())
			return place{}
		}
	}
	if strings.Contains(root.Value, ".") {
		t.fail("`%s` is a qualified name; only locals are in the fragment", root.Value)
		return place{}
	}
	path := strings.Join(append([]string{root.Value}, fields...), ".")
	if indexExpr != nil {
		index, _ := t.expr(indexExpr, state)
		if t.elementType(path) == "" {
			if shape := t.elementRecord(path); shape != "" {
				t.fail("`%s` is a whole record element; read or store one of its fields", expr.String())
				return place{}
			}
			t.fail("the element representation of `%s` is not evident", path)
			return place{}
		}
		return place{array: path, index: index}
	}
	if record := t.recordOf(path, state); record != "" {
		return place{name: path, record: record}
	}
	if t.typeOf(path) == "" && state.locals[path] == "" {
		t.fail("the representation of `%s` is not evident", path)
		return place{}
	}
	return place{name: path}
}

// variable renders a (flattened) variable's current value.
func (t *translator) variable(name string, state *symbolicState) string {
	if value, ok := state.vars[name]; ok {
		return value
	}
	return fmt.Sprintf("(.var %d)", t.index(name))
}

// assignRecord assigns every field of the record `record` rooted at
// place.name from a record literal or another record variable.
func (t *translator) assignRecord(place place, record string, value ast.Expression, state *symbolicState, out *results) {
	fields := t.recordValue(value, record, state)
	if t.err != "" {
		return
	}
	for _, field := range t.recordShape(record) {
		t.assign(place.name+"."+field.path, fields[field.path], state, out)
	}
}

// recordField is one scalar leaf of a flattened record: its dotted path
// below the record and its representation.
type recordField struct {
	path string
	ty   string
}

// tagType is the representation of a sum type's tag leaf.
const tagType = "(.u 8)"

// adtVariant is one constructor of a sum type: its tag (declaration
// order) and its payload — a scalar representation, a record/sum type
// name, or nothing.
type adtVariant struct {
	name    string
	tag     int
	payload string // Lean type of a scalar payload, "" otherwise
	nested  string // aggregate type name of a record or sum payload
}

// recordShape flattens an aggregate declaration into its scalar leaves. A
// struct contributes its fields (nested aggregates under the field's name);
// a sum type contributes a `tag` leaf and, per constructor with a payload,
// the payload's leaves under the constructor's name. It returns nil for a
// type that is not a translatable aggregate.
func (t *translator) recordShape(typeName string) []recordField {
	if shape, done := t.shapes[typeName]; done {
		return shape
	}
	t.shapes[typeName] = nil // guards recursive shapes
	var shape []recordField
	adt := t.adtNamed(typeName)
	if adt == nil {
		return nil
	}
	if literal := structLiteral(adt); literal != nil {
		if literal.Extension != nil {
			return nil
		}
		for _, field := range literal.FieldOrder {
			leaves := t.leavesOf(field.Value)
			if leaves == nil {
				return nil
			}
			for _, leaf := range leaves {
				shape = append(shape, recordField{path: joinPath(field.Name, leaf.path), ty: leaf.ty})
			}
		}
	} else {
		variants := t.adtVariants(typeName)
		if variants == nil {
			return nil
		}
		shape = append(shape, recordField{path: "tag", ty: tagType})
		for _, variant := range variants {
			switch {
			case variant.payload != "":
				shape = append(shape, recordField{path: variant.name, ty: variant.payload})
			case variant.nested != "":
				inner := t.recordShape(variant.nested)
				if inner == nil {
					return nil
				}
				for _, leaf := range inner {
					shape = append(shape, recordField{path: variant.name + "." + leaf.path, ty: leaf.ty})
				}
			}
		}
	}
	t.shapes[typeName] = shape
	return shape
}

// leavesOf renders a type expression's leaves: a scalar is one leaf with
// an empty path; an aggregate contributes its shape.
func (t *translator) leavesOf(typeExpr ast.Expression) []recordField {
	if ty := leanType(typeExpr); ty != "" {
		return []recordField{{path: "", ty: ty}}
	}
	id, ok := typeExpr.(*ast.Identifier)
	if !ok {
		return nil
	}
	return t.recordShape(id.Value)
}

func joinPath(prefix, path string) string {
	if path == "" {
		return prefix
	}
	return prefix + "." + path
}

func (t *translator) adtNamed(typeName string) *ast.ADTType {
	for _, stmt := range t.program.Statements {
		if adt, ok := stmt.(*ast.ADTType); ok && adt.Name != nil && adt.Name.Value == typeName && len(adt.Variants) != 0 {
			return adt
		}
	}
	return nil
}

// structLiteral returns the record shape of a struct declaration, or nil
// for a sum type.
func structLiteral(adt *ast.ADTType) *ast.RecordLiteral {
	if len(adt.Variants) != 1 || adt.Variants[0] == nil {
		return nil
	}
	literal, ok := adt.Variants[0].Literal.(*ast.RecordLiteral)
	if !ok {
		return nil
	}
	return literal
}

// adtVariants lists a sum type's constructors, or nil when the type is a
// struct or a constructor's payload is outside the fragment.
func (t *translator) adtVariants(typeName string) []adtVariant {
	adt := t.adtNamed(typeName)
	if adt == nil || structLiteral(adt) != nil {
		return nil
	}
	var variants []adtVariant
	for i, variant := range adt.Variants {
		if variant == nil || variant.Name == nil || variant.Literal != nil {
			return nil
		}
		v := adtVariant{name: variant.Name.Value, tag: i}
		if variant.Payload != nil {
			if ty := leanType(variant.Payload); ty != "" {
				v.payload = ty
			} else if id, ok := variant.Payload.(*ast.Identifier); ok && t.recordShape(id.Value) != nil {
				v.nested = id.Value
			} else {
				return nil
			}
		}
		variants = append(variants, v)
	}
	return variants
}

// variantNamed finds a constructor of a sum type.
func (t *translator) variantNamed(typeName, name string) *adtVariant {
	for _, variant := range t.adtVariants(typeName) {
		if variant.name == name {
			v := variant
			return &v
		}
	}
	return nil
}

// recordOf returns the record type a variable path denotes, or "" for a
// scalar or unknown path: the root's declared type followed through the
// field path.
func (t *translator) recordOf(path string, state *symbolicState) string {
	parts := strings.Split(path, ".")
	typeName := t.declaredRecord(parts[0], state)
	for _, field := range parts[1:] {
		if typeName == "" {
			return ""
		}
		typeName = t.fieldRecord(typeName, field)
	}
	return typeName
}

// fieldRecord returns the aggregate type of a field of a record type (or of
// a constructor's payload of a sum type), or "".
func (t *translator) fieldRecord(typeName, field string) string {
	adt := t.adtNamed(typeName)
	if adt == nil {
		return ""
	}
	if literal := structLiteral(adt); literal != nil {
		for _, f := range literal.FieldOrder {
			if f.Name == field {
				if id, ok := f.Value.(*ast.Identifier); ok && t.recordShape(id.Value) != nil {
					return id.Value
				}
				return ""
			}
		}
		return ""
	}
	if variant := t.variantNamed(typeName, field); variant != nil {
		return variant.nested
	}
	return ""
}

// declaredRecord returns the record type a root variable was declared with
// (a parameter or local of the enclosing function, or a loop-local), or "".
func (t *translator) declaredRecord(name string, state *symbolicState) string {
	if record, local := state.records[name]; local {
		return record
	}
	typeExpr := t.declaredType(name)
	if typeExpr == nil {
		return ""
	}
	id, ok := typeExpr.(*ast.Identifier)
	if !ok || t.recordShape(id.Value) == nil {
		return ""
	}
	return id.Value
}

// declaredType finds the declared type expression of a root variable: a
// parameter, or a local declaration (its annotation, or the type name of
// its record literal).
func (t *translator) declaredType(name string) ast.Expression {
	fn := t.functionNamed(t.function)
	if fn == nil {
		return nil
	}
	for _, parameter := range fn.Parameters {
		if parameter != nil && parameter.Name != nil && parameter.Name.Value == name {
			return parameter.Type
		}
	}
	var found ast.Expression
	forEachDeclaration(fn.Body, func(decl *ast.VariableDeclaration) {
		if decl.Name == nil || decl.Name.Value != name || found != nil {
			return
		}
		found = decl.Type
		if found == nil {
			if literal, ok := decl.Value.(*ast.RecordLiteral); ok && literal.TypeName != nil {
				found = literal.TypeName
			}
		}
	})
	return found
}

// elementRecord returns the record element type of an array path, or "".
func (t *translator) elementRecord(path string) string {
	parts := strings.Split(path, ".")
	typeExpr := t.declaredType(parts[0])
	index, ok := typeExpr.(*ast.IndexExpression)
	if !ok {
		return ""
	}
	element, ok := index.Left.(*ast.Identifier)
	if !ok || t.recordShape(element.Value) == nil {
		return ""
	}
	typeName := element.Value
	for _, field := range parts[1:] {
		typeName = t.fieldRecord(typeName, field)
		if typeName == "" {
			return ""
		}
	}
	return typeName
}

// recordValue renders every leaf of a record-typed expression: a record
// literal (fields by name, nested literals or record variables inside) or
// a record variable (its current leaves).
func (t *translator) recordValue(expr ast.Expression, typeName string, state *symbolicState) map[string]string {
	values := map[string]string{}
	switch e := expr.(type) {
	case *ast.RecordLiteral:
		if e.TypeName != nil && e.TypeName.Value != typeName {
			t.fail("record literal of type %s where %s is expected", e.TypeName.Value, typeName)
			return values
		}
		for _, field := range e.FieldOrder {
			if nested := t.fieldRecord(typeName, field.Name); nested != "" {
				for path, value := range t.recordValue(field.Value, nested, state) {
					values[field.Name+"."+path] = value
				}
				continue
			}
			value, _ := t.expr(field.Value, state)
			values[field.Name] = value
		}
		for _, leaf := range t.recordShape(typeName) {
			if _, ok := values[leaf.path]; !ok {
				t.fail("record literal of %s leaves field %s unset", typeName, leaf.path)
			}
		}
	case *ast.VariantExpression:
		// The elaborated form of `Type.Variant(payload)` / `Type.Variant`.
		if e.Variant == nil {
			t.fail("a variant expression without a constructor")
			return values
		}
		if e.TypeName != nil && e.TypeName.Value != typeName {
			t.fail("`%s` is not a constructor of %s", e.String(), typeName)
			return values
		}
		variant := t.variantNamed(typeName, e.Variant.Value)
		if variant == nil {
			t.fail("`%s` is not a constructor of %s", e.Variant.Value, typeName)
			return values
		}
		return t.constructed(typeName, variant, e.Payload, state)
	case *ast.InvocationExpression:
		// `Type.Variant(payload)`: the constructor's tag and payload; other
		// constructors' payloads are unobservable and read as 0.
		typeName2, variant := t.constructorOf(e.Function)
		if variant == nil || typeName2 != typeName || len(e.Arguments) != 1 {
			t.fail("`%s` is not a constructor of %s", e.Function.String(), typeName)
			return values
		}
		return t.constructed(typeName, variant, e.Arguments[0], state)
	case *ast.IndexExpression:
		if typeName2, variant := t.constructorOf(e); variant != nil {
			if typeName2 != typeName {
				t.fail("`%s` is not a constructor of %s", e.String(), typeName)
				return values
			}
			return t.constructed(typeName, variant, nil, state)
		}
		return t.copiedAggregate(e, typeName, state)
	case *ast.Identifier:
		return t.copiedAggregate(e, typeName, state)
	case *ast.MatchExpression:
		// A Boolean conditional with aggregate arms: each leaf is the
		// conditional over the two arms' leaves.
		if bools := boolArms(e); bools != nil && bools[0] != nil && bools[1] != nil {
			condition, _ := t.expr(e.Scrutinee, state)
			yes := t.recordValue(bools[0], typeName, state)
			no := t.recordValue(bools[1], typeName, state)
			if t.err != "" {
				return values
			}
			for _, leaf := range t.recordShape(typeName) {
				values[leaf.path] = fmt.Sprintf("(.cond %s %s %s)", condition, yes[leaf.path], no[leaf.path])
			}
			return values
		}
		// A sum-valued match: every leaf is the conditional over the arms.
		arms := t.matchArms(e, state)
		if t.err != "" {
			return values
		}
		branches := make([]map[string]string, len(arms))
		for i, arm := range arms {
			branches[i] = t.recordValue(arm.body, typeName, arm.scope)
			if t.err != "" {
				return values
			}
		}
		for _, leaf := range t.recordShape(typeName) {
			value := branches[len(arms)-1][leaf.path]
			for i := len(arms) - 2; i >= 0; i-- {
				value = fmt.Sprintf("(.cond %s %s %s)", arms[i].condition, branches[i][leaf.path], value)
			}
			values[leaf.path] = value
		}
	default:
		t.fail("aggregate-valued expression %T is outside the fragment", expr)
	}
	return values
}

// copiedAggregate renders the leaves of an aggregate variable or field path.
func (t *translator) copiedAggregate(expr ast.Expression, typeName string, state *symbolicState) map[string]string {
	values := map[string]string{}
	source := t.place(expr, state)
	if t.err != "" {
		return values
	}
	if source.record != typeName {
		t.fail("`%s` is not a value of type %s", expr.String(), typeName)
		return values
	}
	for _, leaf := range t.recordShape(typeName) {
		values[leaf.path] = t.variable(source.name+"."+leaf.path, state)
	}
	return values
}

// constructorOf recognizes `Type.Variant` and returns the sum type and the
// constructor, or nil.
func (t *translator) constructorOf(expr ast.Expression) (string, *adtVariant) {
	access, ok := expr.(*ast.IndexExpression)
	if !ok || !access.Dot {
		return "", nil
	}
	typeName, ok := access.Left.(*ast.Identifier)
	if !ok {
		return "", nil
	}
	name, ok := access.Index.(*ast.Identifier)
	if !ok || t.adtVariants(typeName.Value) == nil {
		return "", nil
	}
	return typeName.Value, t.variantNamed(typeName.Value, name.Value)
}

// constructed renders the leaves of `Type.Variant(payload)`.
func (t *translator) constructed(typeName string, variant *adtVariant, payload ast.Expression, state *symbolicState) map[string]string {
	values := map[string]string{}
	for _, leaf := range t.recordShape(typeName) {
		values[leaf.path] = "(.lit 0)"
	}
	values["tag"] = literal(int64(variant.tag))
	switch {
	case variant.payload != "":
		if payload == nil {
			t.fail("constructor %s.%s needs a payload", typeName, variant.name)
			return values
		}
		value, _ := t.expr(payload, state)
		values[variant.name] = value
	case variant.nested != "":
		if payload == nil {
			t.fail("constructor %s.%s needs a payload", typeName, variant.name)
			return values
		}
		for path, value := range t.recordValue(payload, variant.nested, state) {
			values[variant.name+"."+path] = value
		}
	default:
		if payload != nil {
			t.fail("constructor %s.%s takes no payload", typeName, variant.name)
		}
	}
	return values
}

// matchArm is one arm of a sum-type match prepared for translation: the
// tag condition (empty for the final, default arm), the arm's body, and
// the scope in which the payload binding is a local.
type matchArm struct {
	condition string
	body      ast.Expression
	scope     *symbolicState
}

// matchArms prepares a match over a sum-typed scrutinee. Arms are tried in
// order; the last arm is the default, so the checker's exhaustiveness makes
// the translation total. Payload bindings become locals over the
// scrutinee's payload leaves.
func (t *translator) matchArms(match *ast.MatchExpression, state *symbolicState) []matchArm {
	source := t.place(match.Scrutinee, state)
	if t.err != "" {
		return nil
	}
	if source.record == "" || t.adtVariants(source.record) == nil {
		t.fail("`%s` is matched but is not a sum-typed variable in the fragment", match.Scrutinee.String())
		return nil
	}
	typeName := source.record
	tag := t.variable(source.name+".tag", state)
	arms := make([]matchArm, 0, len(match.Arms))
	for i, arm := range match.Arms {
		scope := state.clone()
		condition := ""
		switch pattern := arm.Pattern.(type) {
		case *ast.VariantPattern:
			if pattern.Variant == nil {
				t.fail("a variant pattern without a name")
				return nil
			}
			variant := t.variantNamed(typeName, pattern.Variant.Value)
			if variant == nil {
				t.fail("`%s` is not a constructor of %s", pattern.Variant.Value, typeName)
				return nil
			}
			if i != len(match.Arms)-1 {
				condition = fmt.Sprintf("(.bin .eq %s %s)", tag, literal(int64(variant.tag)))
			}
			if binding, ok := pattern.Payload.(*ast.BindingPattern); ok && binding.Name != nil {
				leafRoot := source.name + "." + variant.name
				switch {
				case variant.payload != "":
					scope.locals[binding.Name.Value] = variant.payload
					scope.vars[binding.Name.Value] = t.variable(leafRoot, state)
				case variant.nested != "":
					scope.records[binding.Name.Value] = variant.nested
					for _, leaf := range t.recordShape(variant.nested) {
						scope.locals[binding.Name.Value+"."+leaf.path] = leaf.ty
						scope.vars[binding.Name.Value+"."+leaf.path] = t.variable(leafRoot+"."+leaf.path, state)
					}
				default:
					t.fail("constructor %s has no payload to bind", variant.name)
					return nil
				}
			} else if pattern.Payload != nil {
				if _, wildcard := pattern.Payload.(*ast.WildcardPattern); !wildcard {
					t.fail("payload pattern %T is outside the fragment", pattern.Payload)
					return nil
				}
			}
		case *ast.WildcardPattern:
			if i != len(match.Arms)-1 {
				t.fail("a wildcard arm must be last")
				return nil
			}
		default:
			t.fail("pattern %T is outside the fragment", arm.Pattern)
			return nil
		}
		arms = append(arms, matchArm{condition: condition, body: arm.Body, scope: scope})
	}
	return arms
}

// conditional executes `c ? { A } | { B }`: both arms run from the current
// state; each assigned variable becomes cond(c, A-value, B-value) and each
// arm's writes are conditioned on c (a write the arm does not perform is a
// write of the cell's own value).
func (t *translator) conditional(match *ast.MatchExpression, state *symbolicState, out *results) {
	arms := boolArms(match)
	if arms == nil {
		t.fail("the body contains a match that is not a Boolean conditional")
		return
	}
	condition, _ := t.expr(match.Scrutinee, state)
	branch := func(body ast.Expression) (*symbolicState, *results) {
		copy, results := state.clone(), newResults()
		if body == nil {
			return copy, results
		}
		block, isBlock := body.(*ast.BlockExpression)
		if !isBlock {
			t.fail("a conditional arm in statement position is not a block")
			return copy, results
		}
		t.block(block.Block, copy, results)
		return copy, results
	}
	yesState, yes := branch(arms[0])
	noState, no := branch(arms[1])
	if t.err != "" {
		return
	}
	names := map[string]bool{}
	for name := range yes.assigned {
		names[name] = true
	}
	for name := range no.assigned {
		names[name] = true
	}
	sorted := make([]string, 0, len(names))
	for name := range names {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)
	for _, name := range sorted {
		// A variable one arm leaves alone keeps its current (already
		// wrapped) value; wrapping it again is the identity.
		before, had := state.vars[name]
		if !had {
			before = fmt.Sprintf("(.var %d)", t.index(name))
		}
		whenTrue, whenFalse := before, before
		if v, ok := yes.assigned[name]; ok {
			whenTrue = v
		}
		if v, ok := no.assigned[name]; ok {
			whenFalse = v
		}
		if whenTrue == whenFalse {
			t.assign(name, whenTrue, state, out)
			continue
		}
		t.assign(name, fmt.Sprintf("(.cond %s %s %s)", condition, whenTrue, whenFalse), state, out)
	}
	// Writes: an arm's writes happen only when its condition holds. A write
	// under a false condition stores the cell's current value back, which
	// is the identity on memory.
	conditionWrites := func(from *symbolicState, guardTrue bool, arm *results) {
		for _, write := range arm.writes {
			_ = write
		}
		for array, pending := range from.writes {
			already := len(state.writes[array])
			for _, w := range pending[already:] {
				cell := fmt.Sprintf("(.index %d %s)", t.arrayIndex(array), w.index)
				value := fmt.Sprintf("(.cond %s %s %s)", condition, w.value, cell)
				if !guardTrue {
					value = fmt.Sprintf("(.cond %s %s %s)", condition, cell, w.value)
				}
				state.writes[array] = append(state.writes[array], pendingWrite{index: w.index, value: value, ty: w.ty})
				out.writes = append(out.writes, fmt.Sprintf("{ arr := %d, ty := %s, index := %s, value := %s }", t.arrayIndex(array), w.ty, w.index, value))
			}
		}
	}
	conditionWrites(yesState, true, yes)
	conditionWrites(noState, false, no)
}

// sumConditional executes a statement-level match over a sum type with
// block arms: every arm runs from the current state in its own scope, and
// each assigned variable becomes the nested conditional over the tag.
func (t *translator) sumConditional(match *ast.MatchExpression, state *symbolicState, out *results) {
	arms := t.matchArms(match, state)
	if t.err != "" {
		return
	}
	type outcome struct {
		state   *symbolicState
		results *results
	}
	outcomes := make([]outcome, len(arms))
	for i, arm := range arms {
		results := newResults()
		if arm.body != nil {
			block, isBlock := arm.body.(*ast.BlockExpression)
			if !isBlock {
				t.fail("a match arm in statement position is not a block")
				return
			}
			t.block(block.Block, arm.scope, results)
			if t.err != "" {
				return
			}
		}
		outcomes[i] = outcome{state: arm.scope, results: results}
	}
	names := map[string]bool{}
	for _, o := range outcomes {
		for name := range o.results.assigned {
			names[name] = true
		}
		if len(o.results.writes) != 0 {
			t.fail("array stores inside a sum-type match are outside the fragment")
			return
		}
	}
	sorted := make([]string, 0, len(names))
	for name := range names {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)
	for _, name := range sorted {
		before, had := state.vars[name]
		if !had {
			before = fmt.Sprintf("(.var %d)", t.index(name))
		}
		branch := func(i int) string {
			if v, ok := outcomes[i].results.assigned[name]; ok {
				return v
			}
			return before
		}
		value := branch(len(arms) - 1)
		for i := len(arms) - 2; i >= 0; i-- {
			value = fmt.Sprintf("(.cond %s %s %s)", arms[i].condition, branch(i), value)
		}
		t.assign(name, value, state, out)
	}
}

// boolArms returns the true and false arm bodies of a Boolean conditional
// (`c ? a | b` desugars to literal true/false arms), or nil.
func boolArms(match *ast.MatchExpression) []ast.Expression {
	if match == nil || len(match.Arms) != 2 {
		return nil
	}
	arms := make([]ast.Expression, 2)
	for _, arm := range match.Arms {
		literal, ok := arm.Pattern.(*ast.LiteralPattern)
		if !ok {
			return nil
		}
		boolean, ok := literal.Value.(*ast.Boolean)
		if !ok {
			return nil
		}
		if boolean.Value {
			arms[0] = arm.Body
		} else {
			arms[1] = arm.Body
		}
	}
	if arms[0] == nil && arms[1] == nil {
		return nil
	}
	return arms
}

var arithmeticOps = map[string]string{"+": ".add", "-": ".sub", "*": ".mul", "/": ".div", "%": ".rem"}

var comparisonOps = map[string]string{
	"<": ".lt", "<=": ".le", ">": ".gt", ">=": ".ge", "==": ".eq", "!=": ".ne",
	"&&": ".and", "||": ".or",
}

// expr renders an expression and its representation ("" when not evident);
// state supplies the symbolic value of variables assigned earlier in the
// body and the pending writes reads must see. Arithmetic wraps to its
// representation, as Oak's total fixed-width arithmetic does.
func (t *translator) expr(expr ast.Expression, state *symbolicState) (string, string) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return literal(e.Value), ""
	case *ast.Boolean:
		if e.Value {
			return "(.lit 1)", ".b"
		}
		return "(.lit 0)", ".b"
	case *ast.Identifier:
		if strings.Contains(e.Value, ".") {
			return t.fail("`%s` is a qualified name; only locals are in the fragment", e.Value), ""
		}
		if ty, local := state.locals[e.Value]; local {
			return state.vars[e.Value], ty
		}
		if value, assigned := state.vars[e.Value]; assigned {
			return value, t.typeOf(e.Value)
		}
		return fmt.Sprintf("(.var %d)", t.index(e.Value)), t.typeOf(e.Value)
	case *ast.InfixExpression:
		left, leftTy := t.expr(e.Left, state)
		right, rightTy := t.expr(e.Right, state)
		if op, ok := arithmeticOps[e.Operator]; ok {
			ty := leftTy
			if ty == "" {
				ty = rightTy
			}
			if ty == "" {
				return t.fail("the representation of `%s` is not evident", e.String()), ""
			}
			return fmt.Sprintf("(.wrap %s (.bin %s %s %s))", ty, op, left, right), ty
		}
		if op, ok := comparisonOps[e.Operator]; ok {
			return fmt.Sprintf("(.bin %s %s %s)", op, left, right), ".b"
		}
		return t.fail("operator `%s` is outside the fragment", e.Operator), ""
	case *ast.PrefixExpression:
		operand, ty := t.expr(e.Right, state)
		switch e.Operator {
		case "!":
			return fmt.Sprintf("(.not %s)", operand), ".b"
		case "-":
			if ty == "" {
				return t.fail("the representation of `%s` is not evident", e.String()), ""
			}
			return fmt.Sprintf("(.wrap %s (.neg %s))", ty, operand), ty
		}
		return t.fail("prefix operator `%s` is outside the fragment", e.Operator), ""
	case *ast.IndexExpression:
		place := t.place(e, state)
		if t.err != "" {
			return "sorry", ""
		}
		if place.record != "" {
			return t.fail("`%s` is a whole record; read one of its fields", e.String()), ""
		}
		if place.array == "" {
			ty := state.locals[place.name]
			if ty == "" {
				ty = t.typeOf(place.name)
			}
			return t.variable(place.name, state), ty
		}
		return t.read(place.array, place.index, state), t.elementType(place.array)
	case *ast.InvocationExpression:
		return t.call(e, state)
	case *ast.MatchExpression:
		arms := boolArms(e)
		if arms == nil || arms[0] == nil || arms[1] == nil {
			// A scalar-valued match over a sum type: nested conditionals on
			// the tag, the last arm the default.
			prepared := t.matchArms(e, state)
			if t.err != "" {
				return "sorry", ""
			}
			value, ty := t.expr(prepared[len(prepared)-1].body, prepared[len(prepared)-1].scope)
			for i := len(prepared) - 2; i >= 0; i-- {
				branch, branchTy := t.expr(prepared[i].body, prepared[i].scope)
				if ty == "" {
					ty = branchTy
				}
				value = fmt.Sprintf("(.cond %s %s %s)", prepared[i].condition, branch, value)
			}
			return value, ty
		}
		condition, _ := t.expr(e.Scrutinee, state)
		yes, yesTy := t.expr(arms[0], state)
		no, noTy := t.expr(arms[1], state)
		ty := yesTy
		if ty == "" {
			ty = noTy
		}
		return fmt.Sprintf("(.cond %s %s %s)", condition, yes, no), ty
	case *ast.BlockExpression:
		if e.Block != nil && len(e.Block.Statements) == 1 {
			if inner, ok := e.Block.Statements[0].(*ast.ExpressionStatement); ok {
				return t.expr(inner.Expression, state)
			}
		}
		return t.fail("a block expression with statements is outside the fragment"), ""
	}
	return t.fail("expression %T is outside the fragment", expr), ""
}

// read renders `arr[index]` seeing the iteration's pending writes to the
// array, latest first.
func (t *translator) read(array, index string, state *symbolicState) string {
	value := fmt.Sprintf("(.index %d %s)", t.arrayIndex(array), index)
	pending := state.writes[array]
	for i := len(pending) - 1; i >= 0; i-- {
		w := pending[i]
		value = fmt.Sprintf("(.cond (.bin .eq %s %s) (.wrap %s %s) %s)", index, w.index, w.ty, w.value, value)
	}
	return value
}

// call renders a call: `T(literal)` is the constant; an expression-bodied,
// non-recursive, non-generic function of the program whose body is in the
// fragment is inlined with its arguments substituted; any other callee is
// an uninterpreted function of the statement.
func (t *translator) call(e *ast.InvocationExpression, state *symbolicState) (string, string) {
	name, ok := e.Function.(*ast.Identifier)
	if !ok {
		return t.fail("calling an expression that is not a function name is outside the fragment"), ""
	}
	// A conversion is the builtin's where the checker bound the call to
	// it (builtinCallee): the construction of a refinement declared under
	// a builtin type's name is checked, and no wrap
	// (docs/spec/20-types.md section 12).
	builtin, _ := builtinCallee(e)
	if ty := integerTypes[builtin]; ty != "" && len(e.Arguments) == 1 {
		// An integer conversion: the value at the target representation.
		if lit, ok := e.Arguments[0].(*ast.IntegerLiteral); ok {
			return literal(lit.Value), ty
		}
		operand, _ := t.expr(e.Arguments[0], state)
		return fmt.Sprintf("(.wrap %s %s)", ty, operand), ty
	}
	// Explicit narrowing (docs/spec/20-types.md section 11.1): `T_trunc_S(x)`
	// wraps to T and `T_bits_S(x)` reinterprets same-width bits, which is
	// the same wrap in two's complement; saturating and checked forms are
	// outside the fragment.
	if target, ok := conversionTarget(builtin); ok && len(e.Arguments) == 1 {
		operand, _ := t.expr(e.Arguments[0], state)
		return fmt.Sprintf("(.wrap %s %s)", target, operand), target
	}
	if builtin == "Bool" && len(e.Arguments) == 1 {
		operand, _ := t.expr(e.Arguments[0], state)
		return fmt.Sprintf("(.wrap .b %s)", operand), ".b"
	}
	callee := t.functionNamed(name.Value)
	if callee == nil {
		return t.fail("`%s` is not a function of the program", name.Value), ""
	}
	if len(callee.Parameters) != len(e.Arguments) {
		return t.fail("call to `%s` passes %d arguments for %d parameters", name.Value, len(e.Arguments), len(callee.Parameters)), ""
	}
	// Arguments: scalars as values, records as their leaves in shape order.
	var args []string
	var scope []map[string]string
	for i, argument := range e.Arguments {
		parameter := callee.Parameters[i]
		if parameter != nil {
			if id, ok := parameter.Type.(*ast.Identifier); ok && t.recordShape(id.Value) != nil {
				leaves := t.recordValue(argument, id.Value, state)
				binding := map[string]string{}
				for _, leaf := range t.recordShape(id.Value) {
					args = append(args, leaves[leaf.path])
					binding[leaf.path] = leaves[leaf.path]
				}
				scope = append(scope, binding)
				continue
			}
		}
		value, _ := t.expr(argument, state)
		args = append(args, value)
		scope = append(scope, map[string]string{"": value})
	}
	if t.err != "" {
		return "sorry", ""
	}
	returnTy := leanType(callee.ReturnType)
	if inlined, ok := t.inline(callee, scope); ok {
		return inlined, returnTy
	}
	if returnTy == "" {
		return t.fail("the result representation of `%s` is not evident", name.Value), ""
	}
	return fmt.Sprintf("(.call %d [%s])", t.functionIndex(name.Value), strings.Join(args, ", ")), returnTy
}

// conversionTarget recognizes `T_trunc_S` and `T_bits_S` and returns T's
// representation.
func conversionTarget(name string) (string, bool) {
	for _, op := range []string{"_trunc_", "_bits_"} {
		if i := strings.Index(name, op); i > 0 {
			target, source := name[:i], name[i+len(op):]
			if integerTypes[target] != "" && integerTypes[source] != "" {
				return integerTypes[target], true
			}
		}
	}
	return "", false
}

// inline substitutes the arguments into an expression-bodied callee whose
// body is in the fragment. Recursion and generics are not inlined.
func (t *translator) inline(callee *ast.FunctionStatement, args []map[string]string) (string, bool) {
	if callee.Name == nil || callee.Receiver != nil || len(callee.TypeParams) != 0 || t.inlining[callee.Name.Value] {
		return "", false
	}
	body := callee.Body
	if block, isBlock := body.(*ast.BlockExpression); isBlock {
		if block.Block == nil || len(block.Block.Statements) != 1 {
			return "", false
		}
		inner, ok := block.Block.Statements[0].(*ast.ExpressionStatement)
		if !ok {
			return "", false
		}
		body = inner.Expression
	}
	// Parameters are loop-locals of the callee's own scope.
	scope := newSymbolicState()
	for i, parameter := range callee.Parameters {
		if parameter == nil || parameter.Name == nil {
			return "", false
		}
		if id, ok := parameter.Type.(*ast.Identifier); ok && t.recordShape(id.Value) != nil {
			scope.records[parameter.Name.Value] = id.Value
			for _, leaf := range t.recordShape(id.Value) {
				name := parameter.Name.Value + "." + leaf.path
				scope.locals[name] = leaf.ty
				scope.vars[name] = args[i][leaf.path]
			}
			continue
		}
		ty := leanType(parameter.Type)
		if ty == "" {
			return "", false
		}
		scope.locals[parameter.Name.Value] = ty
		scope.vars[parameter.Name.Value] = args[i][""]
	}
	saved := t.err
	t.inlining[callee.Name.Value] = true
	value, _ := t.expr(body, scope)
	delete(t.inlining, callee.Name.Value)
	if t.err != saved {
		// The body left the fragment: fall back to an uninterpreted call.
		t.err = saved
		return "", false
	}
	return value, true
}

func (t *translator) functionNamed(name string) *ast.FunctionStatement {
	for _, stmt := range t.program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil && fn.Name.Value == name {
			return fn
		}
	}
	return nil
}

func literal(v int64) string {
	if v < 0 {
		return fmt.Sprintf("(.lit (%d))", v)
	}
	return fmt.Sprintf("(.lit %d)", v)
}

// integerTypes maps Oak integer type names to their Oak.Loops
// representation (platform-sized names at 64 bits).
var integerTypes = map[string]string{
	"u8": "(.u 8)", "u16": "(.u 16)", "u32": "(.u 32)", "u64": "(.u 64)",
	"i8": "(.s 8)", "i16": "(.s 16)", "i32": "(.s 32)", "i64": "(.s 64)",
	"uint": "(.u 64)", "uptr": "(.u 64)", "int": "(.s 64)", "byte": "(.u 8)", "rune": "(.s 32)",
}

// typeOf finds the declared representation of a variable: a parameter or
// local declaration with an integer or Bool annotation in the enclosing
// function, or an initializer whose representation is evident.
func (t *translator) typeOf(name string) string {
	if ty, done := t.types[name]; done {
		return ty
	}
	ty := ""
	if root, field, isField := strings.Cut(name, "."); isField {
		// A flattened record field: the leaf's representation.
		if id, ok := t.declaredType(root).(*ast.Identifier); ok {
			for _, leaf := range t.recordShape(id.Value) {
				if leaf.path == field {
					ty = leaf.ty
				}
			}
		}
		t.types[name] = ty
		return ty
	}
	if fn := t.functionNamed(t.function); fn != nil {
		for _, parameter := range fn.Parameters {
			if parameter != nil && parameter.Name != nil && parameter.Name.Value == name {
				ty = leanType(parameter.Type)
			}
		}
		if ty == "" {
			forEachDeclaration(fn.Body, func(decl *ast.VariableDeclaration) {
				if decl.Name != nil && decl.Name.Value == name && ty == "" {
					ty = leanType(decl.Type)
					if ty == "" {
						ty = evidentType(decl.Value)
					}
				}
			})
		}
	}
	t.types[name] = ty
	return ty
}

// elementType finds the element representation of an array variable from
// its `[N]T` (or `[]T`, `[*]T`) declaration in the enclosing function.
func (t *translator) elementType(name string) string {
	if ty, done := t.elements[name]; done {
		return ty
	}
	ty := ""
	if root, field, isField := strings.Cut(name, "."); isField {
		// An array of records flattened by field: the leaf's representation.
		if index, ok := t.declaredType(root).(*ast.IndexExpression); ok {
			if element, ok := index.Left.(*ast.Identifier); ok {
				for _, leaf := range t.recordShape(element.Value) {
					if leaf.path == field {
						ty = leaf.ty
					}
				}
			}
		}
		t.elements[name] = ty
		return ty
	}
	if fn := t.functionNamed(t.function); fn != nil {
		for _, parameter := range fn.Parameters {
			if parameter != nil && parameter.Name != nil && parameter.Name.Value == name {
				ty = elementLeanType(parameter.Type)
			}
		}
		if ty == "" {
			forEachDeclaration(fn.Body, func(decl *ast.VariableDeclaration) {
				if decl.Name != nil && decl.Name.Value == name && ty == "" {
					ty = elementLeanType(decl.Type)
				}
			})
		}
	}
	t.elements[name] = ty
	return ty
}

func leanType(expr ast.Expression) string {
	id, ok := expr.(*ast.Identifier)
	if !ok {
		return ""
	}
	if id.Value == "Bool" {
		return ".b"
	}
	return integerTypes[id.Value]
}

// elementLeanType reads the element representation off an array type: the
// parser spells `[N]T` as an index of the element type by the length.
func elementLeanType(expr ast.Expression) string {
	switch e := expr.(type) {
	case *ast.IndexExpression:
		return leanType(e.Left)
	case *ast.PrefixExpression:
		return elementLeanType(e.Right)
	}
	return ""
}

// evidentType reads the representation off an initializer: a Boolean
// literal, a comparison, or a `T(literal)` constructor.
func evidentType(expr ast.Expression) string {
	switch e := expr.(type) {
	case *ast.Boolean:
		return ".b"
	case *ast.InfixExpression:
		switch e.Operator {
		case "<", "<=", ">", ">=", "==", "!=", "&&", "||":
			return ".b"
		}
	case *ast.InvocationExpression:
		if name, ok := builtinCallee(e); ok && len(e.Arguments) == 1 {
			return integerTypes[name]
		}
	}
	return ""
}

// builtinCallee returns the name of the compiler builtin a call is a call
// of, as the type checker bound it (ast.CallIntrinsic), and for a call
// that carries nothing of the checker's the name it is spelled with. A
// call of a declaration of the program is no builtin's, whatever it is
// spelled like (docs/spec/83-modules.md section 3.4): the statements of
// `:lean` gave the construction of `u8: type = u16 where value > 5` as
// the builtin's wrap to eight bits.
func builtinCallee(call *ast.InvocationExpression) (string, bool) {
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return "", false
	}
	if call.CheckedBinding == ast.CallIntrinsic || call.CheckedBinding == ast.CallUnresolved && call.ResolvedMethod == "" {
		return callee.Value, true
	}
	return "", false
}

// forEachDeclaration visits variable declarations under an expression
// (function bodies are block expressions).
func forEachDeclaration(expr ast.Expression, visit func(*ast.VariableDeclaration)) {
	var walkStmt func(ast.Statement)
	var walkExpr func(ast.Expression)
	walkStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			visit(s)
		case *ast.WhileStatement:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				walkStmt(inner)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		}
	}
	walkExpr = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.BlockExpression:
			if e.Block != nil {
				for _, inner := range e.Block.Statements {
					walkStmt(inner)
				}
			}
		case *ast.MatchExpression:
			for _, arm := range e.Arms {
				walkExpr(arm.Body)
			}
		}
	}
	walkExpr(expr)
}
