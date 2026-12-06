package compiler

// TLA+ projection of a protocol declaration (docs/spec/112-protocols.md):
// one VARIABLE per data field plus the control state, one action per step
// name — the disjunction of its lines, each `state = From /\ guard /\ state'
// = To /\ effects /\ UNCHANGED rest` — Next with payloads quantified over
// declared constant domains, TypeOK, Init from the declared initial data,
// and Spec. Guards and effects translate from the Oak subset a protocol
// line may use (field reads, the payload, literals, conversions, arithmetic,
// comparisons, Boolean connectives, field assignment); anything else stops
// the export with a message naming the line. The module is complete for
// what the declaration says; a scenario extends it for liveness and
// environment assumptions, so regeneration never overwrites them.

import (
	"fmt"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"github.com/SCKelemen/oak/ast"
)

// ProtocolTLA renders the TLA+ module of one declaration, or the shape
// diagnostics that stop it.
func ProtocolTLA(decl *ast.ProtocolDeclaration, origin string) (string, error) {
	return ProtocolTLAWithRecords(decl, origin, nil)
}

// tlaEnv carries what expression translation needs beyond the expression:
// the step's payload name, the lengths of array data fields (for
// quantifier bounds), the program's record declarations (for element
// records), and whether Cardinality was used (EXTENDS FiniteSets).
type tlaEnv struct {
	payload string
	initial bool
	// dataRoot is the identifier data paths are rooted at: `data` in a
	// declaration, the theorem's data parameter in an invariant; stateVar
	// is an invariant's state parameter, read as `state`; bound are the
	// invariant's loop counters, read as the bound variables they become.
	dataRoot  string
	stateVar  string
	boundVars map[string]bool
	// binders maps a predicate form's bound element to the TLA+ term it
	// stands for (`p` -> `peers[k]`).
	binders map[string]string
	// bound counts the enclosing function constructors of an init value,
	// so a nested array (a record's array field inside an array of
	// records) binds k, k1, k2 rather than shadowing k.
	bound   int
	lengths map[string]int64
	records map[string]*ast.RecordLiteral
	// finiteSets is shared by every derived env: set when Cardinality is
	// emitted anywhere in the module.
	finiteSets bool
	root       *tlaEnv
}

func (env *tlaEnv) with(payload string, initial bool) *tlaEnv {
	root := env.root
	if root == nil {
		root = env
	}
	return &tlaEnv{payload: payload, initial: initial, bound: env.bound, dataRoot: env.dataRoot, stateVar: env.stateVar, boundVars: env.boundVars, binders: env.binders, lengths: env.lengths, records: env.records, root: root}
}

// withBinder is env with one more bound element name.
func (env *tlaEnv) withBinder(name, term string) *tlaEnv {
	inner := env.with(env.payload, env.initial)
	inner.binders = map[string]string{}
	for k, v := range env.binders {
		inner.binders[k] = v
	}
	inner.binders[name] = term
	return inner
}

// deeper is env inside one more function constructor.
func (env *tlaEnv) deeper() *tlaEnv {
	inner := env.with(env.payload, env.initial)
	inner.bound = env.bound + 1
	return inner
}

// boundVar names the bound variable at a nesting depth: k, k1, k2, ...
func boundVar(depth int) string {
	if depth == 0 {
		return "k"
	}
	return fmt.Sprintf("k%d", depth)
}

func (env *tlaEnv) useFiniteSets() {
	if env.root != nil {
		env.root.finiteSets = true
	}
	env.finiteSets = true
}

// ProtocolTLAWithRecords renders the module with the program's record
// declarations available for array-of-records data fields.
func ProtocolTLAWithRecords(decl *ast.ProtocolDeclaration, origin string, records map[string]*ast.RecordLiteral) (string, error) {
	return ProtocolTLADeclared(decl, origin, ProtocolDeclarations{Records: records}, nil)
}

// refinementRanges are the TLA+ ranges of the refinable base scalars. Wide
// endpoints are expressions of TLC-representable literals: TLC rejects the
// equivalent 4294967295 and -2147483648 literals while loading a module, even
// when only the conservative TLCTypeOK is selected for model checking.
var refinementRanges = map[string]string{"u8": "0..255", "u16": "0..65535", "u32": "0..(2147483647 + 2147483647 + 1)", "i8": "-128..127", "i16": "-32768..32767", "i32": "-(2147483647 + 1)..2147483647"}

// refinementSet renders a refinement's domain as the set its predicate
// carves from the base range: `Name == {value \in 0..255 : (value < 2)}`.
// The predicate translates like a guard with `value` as its one variable.
func refinementSet(name string, decl *ast.ADTType, env *tlaEnv) (string, error) {
	base := refinementBase(decl)
	span, known := refinementRanges[base]
	if !known {
		return "", fmt.Errorf("refinement %s: base %s has no model range", name, base)
	}
	pred, err := tlaExpr(decl.Refinement, env.with("value", false))
	if err != nil {
		return "", fmt.Errorf("refinement %s: predicate: %v", name, err)
	}
	return fmt.Sprintf("%s == {value \\in %s : %s}", name, span, pred), nil
}

// ProtocolTLAFull renders the module with the program's record declarations
// and its invariant theorems over the protocol (InvariantTheorems): each
// theorem in the invariant subset becomes `Invariant_<name>`, which the
// configuration lists as an INVARIANT (docs/spec/112-protocols.md section 4).
func ProtocolTLAFull(decl *ast.ProtocolDeclaration, origin string, records map[string]*ast.RecordLiteral, theorems []*ast.FunctionStatement) (string, error) {
	return ProtocolTLADeclared(decl, origin, ProtocolDeclarations{Records: records}, theorems)
}

// ProtocolTLAWithDeclarations is ProtocolTLAWithRecords with the program's
// refinement types as well: a refined payload's or field's domain is a
// defined set, not a constant the configuration assigns.
func ProtocolTLAWithDeclarations(decl *ast.ProtocolDeclaration, origin string, decls ProtocolDeclarations) (string, error) {
	return ProtocolTLADeclared(decl, origin, decls, nil)
}

// ProtocolTLADeclared renders the module from the declaration, the
// program's records and refinements, and its invariant theorems: the form
// the `oak protocol` command uses.
func ProtocolTLADeclared(decl *ast.ProtocolDeclaration, origin string, decls ProtocolDeclarations, theorems []*ast.FunctionStatement) (string, error) {
	decl, decls, theorems = asSpelled(decl, decls, theorems)
	var problems []string
	m, ok := analyzeProtocolDecls(decl, decls, func(code string, node ast.Node, format string, args ...interface{}) {
		problems = append(problems, fmt.Sprintf(format, args...))
	})
	if !ok {
		return "", fmt.Errorf("protocol %s: %s", decl.Name.Value, strings.Join(problems, "; "))
	}
	var fields []ast.RecordField
	if decl.Data != nil {
		fields = decl.Data.FieldOrder
	}
	signed := false
	for _, f := range fields {
		element := ""
		if id, isIdent := f.Value.(*ast.Identifier); isIdent {
			element = id.Value
		} else if _, e, ok := arrayShape(f.Value); ok {
			element = e
		}
		if strings.HasPrefix(element, "i") {
			signed = true
		}
	}
	env := &tlaEnv{lengths: map[string]int64{}, records: m.records}
	for _, f := range fields {
		if length, _, ok := arrayShape(f.Value); ok {
			env.lengths[f.Name] = length
		}
	}
	var b strings.Builder
	var constants []string
	var domains []string
	seen := map[string]bool{}
	namer := newPayloadDomainNamer(stepPayloads(m.steps))
	for _, step := range m.steps {
		if step.payload != nil {
			domain := namer.domain(step.payload)
			if seen[domain] {
				continue
			}
			seen[domain] = true
			if fields, isRecord := payloadRecordFields(step.payload.Type, m.records); isRecord {
				// A record payload's domain is the record set of its
				// fields' domains, each a constant the configuration
				// assigns (TLC's configuration reads no record sets) — or,
				// for a refined field, the set its predicate defines.
				var pairs []string
				for _, field := range fields {
					fieldDomain := domain + fieldConstant(field.Name)
					if fieldType, isIdent := field.Value.(*ast.Identifier); isIdent {
						if refinement, refined := declaredRefinement(m.refinements, fieldType.Value); refined {
							set, err := refinementSet(fieldDomain, refinement, env)
							if err != nil {
								return "", fmt.Errorf("protocol %s: %s", m.name, err)
							}
							domains = append(domains, set)
							pairs = append(pairs, fmt.Sprintf("%s: %s", field.Name, fieldDomain))
							continue
						}
					}
					constants = append(constants, fieldDomain)
					pairs = append(pairs, fmt.Sprintf("%s: %s", field.Name, fieldDomain))
				}
				domains = append(domains, fmt.Sprintf("%s == [%s]", domain, strings.Join(pairs, ", ")))
				continue
			}
			if payloadType, isIdent := step.payload.Type.(*ast.Identifier); isIdent {
				if refinement, refined := declaredRefinement(m.refinements, payloadType.Value); refined {
					// A refined payload's domain is the set its predicate
					// defines; the configuration assigns nothing.
					set, err := refinementSet(domain, refinement, env)
					if err != nil {
						return "", fmt.Errorf("protocol %s: %s", m.name, err)
					}
					domains = append(domains, set)
					continue
				}
			}
			constants = append(constants, domain)
		}
	}
	if len(constants) > 0 {
		fmt.Fprintf(&b, "CONSTANTS %s\n\n", strings.Join(constants, ", "))
	}
	for _, domain := range domains {
		fmt.Fprintf(&b, "%s\n\n", domain)
	}
	vars := []string{"state"}
	for _, f := range fields {
		vars = append(vars, f.Name)
	}
	fmt.Fprintf(&b, "VARIABLES %s\n\n", strings.Join(vars, ", "))
	fmt.Fprintf(&b, "vars == <<%s>>\n\n", strings.Join(vars, ", "))
	quoted := make([]string, len(m.states))
	for i, st := range m.states {
		quoted[i] = fmt.Sprintf("%q", st)
	}
	fmt.Fprintf(&b, "States == {%s}\n\n", strings.Join(quoted, ", "))
	initTerms := []string{fmt.Sprintf("state = %q", m.initial)}
	if decl.Init != nil {
		for _, f := range fields {
			value, err := tlaInitValue(decl.Init.Fields[f.Name], f.Value, env)
			if err != nil {
				return "", fmt.Errorf("protocol %s: init %s: %v", m.name, f.Name, err)
			}
			initTerms = append(initTerms, fmt.Sprintf("%s = %s", f.Name, value))
		}
	}
	fmt.Fprintf(&b, "Init ==\n    %s\n\n", strings.Join(initTerms, "\n    /\\ "))
	var nextTerms []string
	// The effective guards (index bounds conjoined) are built with a
	// synth whose tokens never reach the module text.
	guardSynth := newSynth(helperContext(decl.Name.Token.SemanticContext, m.name+"TLA"), generatedFor(decl.Name, "protocol %s", m.name))
	for _, step := range m.steps {
		head := variantName(step.name)
		payload := ""
		if step.payload != nil {
			payload = step.payload.Name.Value
			head = fmt.Sprintf("%s(%s)", variantName(step.name), payload)
			nextTerms = append(nextTerms, fmt.Sprintf("(\\E %s \\in %s : %s)", payload, namer.domain(step.payload), head))
		} else {
			nextTerms = append(nextTerms, variantName(step.name))
		}
		fmt.Fprintf(&b, "%s ==\n", head)
		for i, line := range step.lines {
			terms := []string{fmt.Sprintf("state = %q", line.From.Value)}
			if effective := m.lineGuard(guardSynth, line); effective != nil {
				guard, err := tlaExpr(effective, env.with(payload, false))
				if err != nil {
					return "", fmt.Errorf("protocol %s: %s from %s: guard: %v", m.name, step.name, line.From.Value, err)
				}
				terms = append(terms, guard)
			}
			terms = append(terms, fmt.Sprintf("state' = %q", line.To.Value))
			assigned := map[string]bool{}
			if line.Effects != nil {
				// Whole-field stores become `field' = value`; element stores
				// on one array field fold into one `[field EXCEPT ![i] = v, ...]`.
				var fieldOrder []string
				excepts := map[string][]string{}
				for _, stmt := range line.Effects.Statements {
					store, isStore := stmt.(*ast.IndexAssignmentStatement)
					if !isStore {
						return "", fmt.Errorf("protocol %s: %s from %s: effects: only `data.field = expr` and `data.field[i] = expr` translate", m.name, step.name, line.From.Value)
					}
					value, err := tlaExpr(store.Value, env.with(payload, false))
					if err != nil {
						return "", fmt.Errorf("protocol %s: %s from %s: effect: %v", m.name, step.name, line.From.Value, err)
					}
					field, selector, err := tlaDataPath(store.Target, env.with(payload, false))
					if err != nil {
						return "", fmt.Errorf("protocol %s: %s from %s: effects: %v", m.name, step.name, line.From.Value, err)
					}
					if selector == "" {
						if assigned[field] {
							return "", fmt.Errorf("protocol %s: %s from %s: effects assign %s twice", m.name, step.name, line.From.Value, field)
						}
						terms = append(terms, fmt.Sprintf("%s' = %s", field, value))
						assigned[field] = true
						continue
					}
					// A store below the field — data.f[i], data.f[i].sub,
					// data.f.sub[j], any depth — folds into one EXCEPT on
					// the field with the path as its selector.
					if _, seen := excepts[field]; !seen {
						fieldOrder = append(fieldOrder, field)
					}
					excepts[field] = append(excepts[field], fmt.Sprintf("!%s = %s", selector, value))
					continue
				}
				for _, field := range fieldOrder {
					if assigned[field] {
						return "", fmt.Errorf("protocol %s: %s from %s: effects assign %s whole and by element", m.name, step.name, line.From.Value, field)
					}
					terms = append(terms, fmt.Sprintf("%s' = [%s EXCEPT %s]", field, field, strings.Join(excepts[field], ", ")))
					assigned[field] = true
				}
			}
			var unchanged []string
			for _, f := range fields {
				if !assigned[f.Name] {
					unchanged = append(unchanged, f.Name)
				}
			}
			if len(unchanged) > 0 {
				terms = append(terms, fmt.Sprintf("UNCHANGED <<%s>>", strings.Join(unchanged, ", ")))
			}
			connector := "    "
			if len(step.lines) > 1 {
				connector = "    \\/ "
			}
			_ = i
			fmt.Fprintf(&b, "%s%s\n", connector, strings.Join(terms, " /\\ "))
		}
		b.WriteString("\n")
	}
	fmt.Fprintf(&b, "Next ==\n    %s\n\n", strings.Join(nextTerms, "\n    \\/ "))
	typeTerms := []string{"state \\in States"}
	tlcTypeTerms := []string{"state \\in States"}
	for _, f := range fields {
		typeTerms = append(typeTerms, fmt.Sprintf("%s \\in %s", f.Name, tlaDomainWith(f.Value, env.records)))
		tlcTypeTerms = append(tlcTypeTerms, fmt.Sprintf("%s \\in %s", f.Name, tlaTLCDomainWith(f.Value, env.records)))
	}
	fmt.Fprintf(&b, "TypeOK ==\n    %s\n\n", strings.Join(typeTerms, "\n    /\\ "))
	// TLC represents integers with a signed machine-sized bound and cannot
	// execute the exact u32/i32 intervals above. TLCTypeOK conservatively
	// widens those domains while TypeOK remains the source-width statement.
	fmt.Fprintf(&b, "TLCTypeOK ==\n    %s\n\n", strings.Join(tlcTypeTerms, "\n    /\\ "))
	for _, theorem := range theorems {
		body, err := tlaInvariant(theorem, env)
		if err != nil {
			fmt.Fprintf(&b, "\\* theorem %s is outside the invariant subset (%v); `oak prove` decides it alone.\n\n", theorem.Name.Value, err)
			continue
		}
		fmt.Fprintf(&b, "Invariant_%s ==\n    %s\n\n", theorem.Name.Value, body)
	}
	// Declared fairness joins the specification: weak or strong fairness
	// on each named step, its payload quantified; declared liveness is the
	// `Liveness` property, `<>` for a target alone and `~>` (leads to) for
	// a from -> target pair (docs/spec/112-protocols.md section 4).
	spec := []string{"Init", "[][Next]_vars"}
	for _, f := range decl.Fairness {
		action := variantName(f.Step.Value)
		for _, step := range m.steps {
			if step.name == f.Step.Value && step.payload != nil {
				payload := step.payload.Name.Value
				action = fmt.Sprintf("\\E %s \\in %s : %s(%s)", payload, namer.domain(step.payload), action, payload)
			}
		}
		form := "WF"
		if f.Strong {
			form = "SF"
		}
		spec = append(spec, fmt.Sprintf("%s_vars(%s)", form, action))
	}
	fmt.Fprintf(&b, "Spec == %s\n", strings.Join(spec, " /\\ "))
	if len(decl.Liveness) > 0 {
		term := func(side ast.Expression) (string, error) {
			if state, isState := livenessState(side); isState {
				return fmt.Sprintf("state = %q", state), nil
			}
			return tlaExpr(side, env.with("", false))
		}
		var terms []string
		for _, l := range decl.Liveness {
			target, err := term(l.Target)
			if err != nil {
				return "", fmt.Errorf("protocol %s: eventually: %v", m.name, err)
			}
			if l.From == nil {
				terms = append(terms, fmt.Sprintf("<>(%s)", target))
				continue
			}
			from, err := term(l.From)
			if err != nil {
				return "", fmt.Errorf("protocol %s: eventually: %v", m.name, err)
			}
			terms = append(terms, fmt.Sprintf("((%s) ~> (%s))", from, target))
		}
		fmt.Fprintf(&b, "\nLiveness ==\n    %s\n", strings.Join(terms, "\n    /\\ "))
	}
	b.WriteString(strings.Repeat("=", 77) + "\n")
	var head strings.Builder
	title := fmt.Sprintf(" MODULE %s ", m.name)
	pad := (77 - len(title)) / 2
	head.WriteString(strings.Repeat("-", pad) + title + strings.Repeat("-", 77-pad-len(title)) + "\n")
	fmt.Fprintf(&head, "\\* Generated by `oak protocol --tla %s` from %s. Do not edit: extend\n", m.name, origin)
	head.WriteString("\\* this module for environment assumptions beyond the declared fairness,\n\\* and regenerate.\n")
	extends := "Naturals"
	if signed {
		extends = "Integers"
	}
	if env.finiteSets {
		extends += ", FiniteSets"
	}
	fmt.Fprintf(&head, "EXTENDS %s\n\n", extends)
	return head.String() + b.String(), nil
}

// ProtocolTLCConfig is the TLC configuration for the module ProtocolTLA
// renders: the specification, the type invariant, the declared liveness
// property when there is one, and a small domain for each payload constant
// (Bool's two values; four values for a scalar) that a model widens as it
// needs.
func ProtocolTLCConfig(decl *ast.ProtocolDeclaration) string {
	return ProtocolTLCConfigWith(decl, nil)
}

// payloadDomain is the small model domain of a scalar payload or field:
// both Booleans, or the integers from zero through one past the largest
// literal the declaration's guards and effects mention (at least 0..3),
// clipped to the type's range — so every boundary a guard tests and the
// value beyond it are explored (docs/spec/112-protocols.md section 4).
func payloadDomain(typ ast.Expression, ceiling int64) string {
	typeName, isIdent := typ.(*ast.Identifier)
	if isIdent && typeName.Value == "Bool" {
		return "{TRUE, FALSE}"
	}
	top := int64(3)
	if ceiling+1 > top {
		top = ceiling + 1
	}
	if isIdent && typeName.Value == "u8" && top > 255 {
		top = 255
	}
	if isIdent && typeName.Value == "u16" && top > 65535 {
		top = 65535
	}
	values := make([]string, 0, top+1)
	for v := int64(0); v <= top; v++ {
		values = append(values, strconv.FormatInt(v, 10))
	}
	return "{" + strings.Join(values, ", ") + "}"
}

// literalCeiling is the largest integer literal in the declaration's
// guards and effects, -1 when there is none.
func literalCeiling(decl *ast.ProtocolDeclaration) int64 {
	ceiling := int64(-1)
	for _, t := range decl.Transitions {
		for _, node := range []ast.Node{t.Guard, t.Effects} {
			if node == nil {
				continue
			}
			rewriteExpressions(node, func(e ast.Expression) ast.Expression {
				if lit, isLiteral := e.(*ast.IntegerLiteral); isLiteral && lit.Value > ceiling {
					ceiling = lit.Value
				}
				return nil
			})
		}
	}
	return ceiling
}

// payloadRecordFields is the field list of a record payload type.
func payloadRecordFields(typ ast.Expression, records map[string]*ast.RecordLiteral) ([]ast.RecordField, bool) {
	typeName, isIdent := typ.(*ast.Identifier)
	if !isIdent {
		return nil, false
	}
	record, isRecord := declaredRecord(records, typeName.Value)
	if !isRecord {
		return nil, false
	}
	return record.FieldOrder, true
}

// fieldConstant names a record payload field's domain constant: Cmd + Slot.
func fieldConstant(field string) string {
	if field == "" {
		return ""
	}
	return strings.ToUpper(field[:1]) + field[1:]
}

// ProtocolTLCConfigWith is ProtocolTLCConfig with the program's record
// declarations, so a record payload's domain is the record set of its
// fields' domains.
func ProtocolTLCConfigWith(decl *ast.ProtocolDeclaration, records map[string]*ast.RecordLiteral) string {
	return ProtocolTLCConfigDeclared(decl, ProtocolDeclarations{Records: records}, nil)
}

// ProtocolTLCConfigFull is ProtocolTLCConfigWith plus an INVARIANT line for
// every theorem the module states (ProtocolTLAFull).
func ProtocolTLCConfigFull(decl *ast.ProtocolDeclaration, records map[string]*ast.RecordLiteral, theorems []*ast.FunctionStatement) string {
	return ProtocolTLCConfigDeclared(decl, ProtocolDeclarations{Records: records}, theorems)
}

// ProtocolTLCConfigWithDeclarations is ProtocolTLCConfigWith with the
// program's refinement types: a refined payload or field has its domain
// defined in the module and gets no constant here.
func ProtocolTLCConfigWithDeclarations(decl *ast.ProtocolDeclaration, decls ProtocolDeclarations) string {
	return ProtocolTLCConfigDeclared(decl, decls, nil)
}

// ProtocolTLCConfigDeclared is the configuration for ProtocolTLADeclared:
// the specification, TypeOK, an INVARIANT per stated theorem, the liveness
// property, and a constant per unrefined payload domain.
func ProtocolTLCConfigDeclared(decl *ast.ProtocolDeclaration, decls ProtocolDeclarations, theorems []*ast.FunctionStatement) string {
	decl, decls, theorems = asSpelled(decl, decls, theorems)
	records := decls.Records
	refined := func(typ ast.Expression) bool {
		id, isIdent := typ.(*ast.Identifier)
		if !isIdent || decls.Refinements == nil {
			return false
		}
		_, is := declaredRefinement(decls.Refinements, id.Value)
		return is
	}
	var b strings.Builder
	b.WriteString("SPECIFICATION Spec\nINVARIANT TLCTypeOK\n")
	env := &tlaEnv{lengths: map[string]int64{}, records: records}
	for _, theorem := range theorems {
		if _, err := tlaInvariant(theorem, env); err == nil {
			fmt.Fprintf(&b, "INVARIANT Invariant_%s\n", theorem.Name.Value)
		}
	}
	if len(decl.Liveness) > 0 {
		b.WriteString("PROPERTY Liveness\n")
	}
	seen := map[string]bool{}
	var constants []string
	ceiling := literalCeiling(decl)
	namer := newPayloadDomainNamer(transitionPayloads(decl))
	for _, t := range decl.Transitions {
		if t.Param == nil {
			continue
		}
		domain := namer.domain(t.Param)
		if seen[domain] {
			continue
		}
		seen[domain] = true
		if fields, isRecord := payloadRecordFields(t.Param.Type, records); isRecord {
			for _, field := range fields {
				if refined(field.Value) {
					continue
				}
				constants = append(constants, fmt.Sprintf("    %s%s = %s", domain, fieldConstant(field.Name), payloadDomain(field.Value, ceiling)))
			}
			continue
		}
		if refined(t.Param.Type) {
			continue
		}
		constants = append(constants, fmt.Sprintf("    %s = %s", domain, payloadDomain(t.Param.Type, ceiling)))
	}
	if len(constants) > 0 {
		b.WriteString("CONSTANTS\n" + strings.Join(constants, "\n") + "\n")
	}
	return b.String()
}

// payloadDomainNamer names each step payload's domain. The domain is
// keyed by the parameter name, as the module always spelled it (`cmd` ->
// `Cmd`), unless one name carries payloads of different types across
// steps — four steps with record payloads of different types all named `c`
// used to collide into one `C` (the dbs pilot's round-five finding 2) —
// when the type is appended: `C_Request`, `C_Reply`, `N_u8`, `N_u32`. The
// type alone is not the key because a record payload is naturally named
// after its step (`prepare(p: Prepare)`), and `Prepare` is the action.
// Every site that spells a domain — CONSTANTS, the record-set definitions,
// the Next quantifiers, liveness, the TLC configuration — goes through one
// namer so they agree.
type payloadDomainNamer struct {
	conflicted map[string]bool
}

func newPayloadDomainNamer(params []*ast.FunctionParameter) *payloadDomainNamer {
	namer := &payloadDomainNamer{conflicted: map[string]bool{}}
	types := map[string]map[string]bool{}
	for _, param := range params {
		if param == nil || param.Name == nil {
			continue
		}
		name := param.Name.Value
		if types[name] == nil {
			types[name] = map[string]bool{}
		}
		types[name][typeSpelling(param.Type)] = true
	}
	for name, spellings := range types {
		if len(spellings) > 1 {
			namer.conflicted[name] = true
		}
	}
	return namer
}

// domain is the constant (or defined set) naming the payload's domain.
func (n *payloadDomainNamer) domain(param *ast.FunctionParameter) string {
	if param == nil || param.Name == nil {
		return domainName("")
	}
	if n.conflicted[param.Name.Value] {
		return domainName(param.Name.Value) + "_" + typeSpelling(param.Type)
	}
	return domainName(param.Name.Value)
}

// typeSpelling is a payload type's text as an identifier fragment.
func typeSpelling(typ ast.Expression) string {
	if typ == nil {
		return "Payload"
	}
	var b strings.Builder
	for _, r := range typ.String() {
		if unicode.IsLetter(r) || unicode.IsDigit(r) || r == '_' {
			b.WriteRune(r)
		}
	}
	return b.String()
}

// stepPayloads lists the payload parameters of a machine's steps.
func stepPayloads(steps []*protocolStep) []*ast.FunctionParameter {
	var params []*ast.FunctionParameter
	for _, step := range steps {
		if step.payload != nil {
			params = append(params, step.payload)
		}
	}
	return params
}

// transitionPayloads lists the payload parameters of a declaration's transitions.
func transitionPayloads(decl *ast.ProtocolDeclaration) []*ast.FunctionParameter {
	var params []*ast.FunctionParameter
	for _, t := range decl.Transitions {
		if t.Param != nil {
			params = append(params, t.Param)
		}
	}
	return params
}

// domainName is the constant naming a payload's domain: compare -> Compare.
func domainName(param string) string {
	if param == "" {
		return "Payload"
	}
	return strings.ToUpper(param[:1]) + param[1:]
}

// tlaDomain maps a field's Oak type to its TLA+ set; an `[N]T` field is a
// function from 0..N-1 into T's set.
func tlaDomain(typ ast.Expression) string {
	return tlaDomainWith(typ, nil)
}

// tlaDomainWith is tlaDomain with the program's record declarations: an
// element record R becomes the record set [f1: D1, f2: D2].
func tlaDomainWith(typ ast.Expression, records map[string]*ast.RecordLiteral) string {
	return tlaDomainWithMode(typ, records, false)
}

// tlaTLCDomainWith is the executable model-checker domain. TLC cannot
// represent the complete u32/i32 intervals, so those two widths use the
// conservative domains Nat and Int. The exact TypeOK remains available in
// the generated module for semantic consumers.
func tlaTLCDomainWith(typ ast.Expression, records map[string]*ast.RecordLiteral) string {
	return tlaDomainWithMode(typ, records, true)
}

func tlaDomainWithMode(typ ast.Expression, records map[string]*ast.RecordLiteral, executable bool) string {
	if length, element, ok := arrayShape(typ); ok {
		return fmt.Sprintf("[0..%d -> %s]", length-1, tlaDomainWithMode(&ast.Identifier{Value: element}, records, executable))
	}
	id, ok := typ.(*ast.Identifier)
	if !ok {
		return "Nat"
	}
	if record, isRecord := declaredRecord(records, id.Value); isRecord {
		var fields []string
		for _, f := range record.FieldOrder {
			fields = append(fields, fmt.Sprintf("%s: %s", f.Name, tlaDomainWithMode(f.Value, records, executable)))
		}
		return "[" + strings.Join(fields, ", ") + "]"
	}
	if executable {
		switch id.Value {
		case "u32", "u64":
			return "Nat"
		case "i32", "i64":
			return "Int"
		}
	}
	// A fixed-width field's domain is its range, so TypeOK states the width
	// the projection stores (docs/spec/112-protocols.md section 4).
	if span, fixed := refinementRanges[id.Value]; fixed {
		return span
	}
	switch id.Value {
	case "Bool":
		return "BOOLEAN"
	case "i64":
		return "Int"
	default:
		return "Nat"
	}
}

// dataField recognizes `data.field`.
func dataField(target *ast.IndexExpression) (string, bool) {
	return dataFieldOf(target, "data")
}

// dataFieldOf recognizes `root.field` for the given data root.
func dataFieldOf(target *ast.IndexExpression, root string) (string, bool) {
	if target == nil || !target.Dot {
		return "", false
	}
	base, okBase := target.Left.(*ast.Identifier)
	field, okField := target.Index.(*ast.Identifier)
	if !okBase || !okField || base.Value != root {
		return "", false
	}
	return field.Value, true
}

// tlaDataPath reads a data path of any depth rooted at `data.field`: the
// field, and the TLA+ selector below it (`[i]`, `.sub`, `[i].log[j]`), as
// EXCEPT spells it and as a read spells it after the variable.
func tlaDataPath(target *ast.IndexExpression, env *tlaEnv) (field, selector string, err error) {
	if target == nil {
		return "", "", fmt.Errorf("only data.field paths translate")
	}
	root := env.dataRoot
	if root == "" {
		root = "data"
	}
	if name, ok := dataFieldOf(target, root); ok {
		return name, "", nil
	}
	inner, ok := target.Left.(*ast.IndexExpression)
	if !ok {
		return "", "", fmt.Errorf("only data.field paths translate, not %s", target.String())
	}
	field, prefix, err := tlaDataPath(inner, env)
	if err != nil {
		return "", "", err
	}
	if target.Dot {
		sub, isIdent := target.Index.(*ast.Identifier)
		if !isIdent {
			return "", "", fmt.Errorf("a field selector names a field, not %s", target.Index.String())
		}
		return field, prefix + "." + sub.Value, nil
	}
	index, err := tlaExpr(target.Index, env)
	if err != nil {
		return "", "", err
	}
	return field, prefix + "[" + index + "]", nil
}

// payloadField recognizes `payload.field`, a read of a record payload.
func payloadField(target *ast.IndexExpression, payload string) (string, bool) {
	if target == nil || !target.Dot || payload == "" {
		return "", false
	}
	base, okBase := target.Left.(*ast.Identifier)
	field, okField := target.Index.(*ast.Identifier)
	if !okBase || !okField || base.Value != payload {
		return "", false
	}
	return field.Value, true
}

// arrayShape reads `[N]T` (an index expression over the element type).
func arrayShape(typ ast.Expression) (length int64, element string, ok bool) {
	idx, isIdx := typ.(*ast.IndexExpression)
	if !isIdx || idx.Dot {
		return 0, "", false
	}
	n, isLen := idx.Index.(*ast.IntegerLiteral)
	elem, isElem := idx.Left.(*ast.Identifier)
	if !isLen || !isElem {
		return 0, "", false
	}
	return n.Value, elem.Value, true
}

// tlaInitValue renders an init value: a scalar, or an array literal as a
// function over 0..N-1 (one arrow when every element is the same).
func tlaInitValue(value ast.Expression, typ ast.Expression, env *tlaEnv) (string, error) {
	if lit, isArray := value.(*ast.ArrayLiteral); isArray {
		length, _, ok := arrayShape(typ)
		if !ok {
			return "", fmt.Errorf("array init for a non-array field")
		}
		if int64(len(lit.Elements)) != length {
			return "", fmt.Errorf("array init has %d elements, the field %d", len(lit.Elements), length)
		}
		var rendered []string
		same := true
		inner := env.with("", true).deeper()
		for _, e := range lit.Elements {
			v, err := tlaExpr(e, inner)
			if err != nil {
				return "", err
			}
			rendered = append(rendered, v)
			if v != rendered[0] {
				same = false
			}
		}
		k := boundVar(env.bound)
		if same {
			return fmt.Sprintf("[%s \\in 0..%d |-> %s]", k, length-1, rendered[0]), nil
		}
		var cases []string
		for i, v := range rendered {
			cases = append(cases, fmt.Sprintf("%s = %d -> %s", k, i, v))
		}
		return fmt.Sprintf("[%s \\in 0..%d |-> CASE %s]", k, length-1, strings.Join(cases, " [] ")), nil
	}
	return tlaExpr(value, env.with("", true))
}

var tlaOperators = map[string]string{
	"&&": "/\\", "||": "\\/", "==": "=", "!=": "#", "<": "<", "<=": "<=", ">": ">", ">=": ">=",
	"+": "+", "-": "-", "*": "*", "/": "\\div", "%": "%",
}

var conversionNames = map[string]bool{"u8": true, "u16": true, "u32": true, "u64": true, "i8": true, "i16": true, "i32": true, "i64": true}

// conversionCallee reports a callee that the lowering of a protocol takes
// for a width conversion: one of conversionNames, as the program spelled
// it. The lowering tells a conversion by the spelling of its callee and
// looks nothing up: the index `data.acks[u32(1)]` is a constant one, a
// predicate form may apply `u32(p.term)`, and the table of a machine
// without data evaluates `u32(x)` of a payload (evalPayloadGuard). The
// checker reads the same call by what the name is bound to, and beside a
// refinement of the root under `u32` it constructs the refinement
// (docs/spec/20-types.md section 12): the callee then stands in the tree
// under the spelling the declaration gave its name up for
// (ast.GivenUpName). Asked by that spelling, a predicate form that one
// file accepts was refused ("the predicate calls u32; only width
// conversions apply inside it"), a constant index was bounded like a
// computed one, and a machine that one file builds as a table was built
// as a tree of branches that constructs the refinement.
func conversionCallee(name string) bool {
	return conversionNames[writtenName(name)]
}

// asSpelled is a protocol as the program spelled it, for the module's
// writer: the declaration, the records and the refinements it is read
// with, and its theorems, in which a name stands under the spelling the
// program wrote where the tree holds it under the one a declaration of
// the root gave its name up for (ast.GivenUpName). The writer prints the
// names of a protocol: a payload and the constant of its domain, a
// record's fields; and it reads a type, a conversion and a quantifier
// form by their spellings. A payload `any` beside a generic record `any`
// of the root is a binder the root's reading renames with its uses, and
// the module said `CONSTANTS 0own_any` and `\E 0own_any \in 0own_any :
// Go(0own_any)`; the module of a guard that converts beside a refinement
// under the conversion's name was not written. Read as the program
// spelled it, the protocol is the one a file has in which no declaration
// gives a name up, and the module is that file's.
//
// Where no name of the three stands under such a spelling they are
// returned as they are: nothing is copied.
func asSpelled(decl *ast.ProtocolDeclaration, decls ProtocolDeclarations, theorems []*ast.FunctionStatement) (*ast.ProtocolDeclaration, ProtocolDeclarations, []*ast.FunctionStatement) {
	internal := false
	each := func(node any, visit func(*ast.Identifier)) {
		walkSyntax(reflect.ValueOf(node), func(node any) bool {
			if id, isName := node.(*ast.Identifier); isName {
				visit(id)
			}
			return true
		})
	}
	seen := func(id *ast.Identifier) {
		if _, givenUp := ast.GivenUp(id.Value); givenUp {
			internal = true
		}
	}
	each(decl, seen)
	for name, record := range decls.Records {
		if _, givenUp := ast.GivenUp(name); givenUp {
			internal = true
		}
		each(record, seen)
	}
	for name, refinement := range decls.Refinements {
		if _, givenUp := ast.GivenUp(name); givenUp {
			internal = true
		}
		each(refinement, seen)
	}
	for _, theorem := range theorems {
		each(theorem, seen)
	}
	if !internal {
		return decl, decls, theorems
	}
	written := func(id *ast.Identifier) { id.Value = writtenName(id.Value) }
	spelled := ProtocolDeclarations{}
	decl = cloneSyntax(reflect.ValueOf(decl)).Interface().(*ast.ProtocolDeclaration)
	each(decl, written)
	if decls.Records != nil {
		spelled.Records = map[string]*ast.RecordLiteral{}
		for name, record := range decls.Records {
			record = cloneSyntax(reflect.ValueOf(record)).Interface().(*ast.RecordLiteral)
			each(record, written)
			spelled.Records[writtenName(name)] = record
		}
	}
	if decls.Refinements != nil {
		spelled.Refinements = map[string]*ast.ADTType{}
		for name, refinement := range decls.Refinements {
			refinement = cloneSyntax(reflect.ValueOf(refinement)).Interface().(*ast.ADTType)
			each(refinement, written)
			spelled.Refinements[writtenName(name)] = refinement
		}
	}
	theorems = append([]*ast.FunctionStatement(nil), theorems...)
	for i, theorem := range theorems {
		theorem = cloneSyntax(reflect.ValueOf(theorem)).Interface().(*ast.FunctionStatement)
		each(theorem, written)
		theorems[i] = theorem
	}
	return decl, spelled, theorems
}

// tlaExpr translates the guard/effect expression subset. `payload` is the
// step's parameter name (or ""); `initial` marks init values, where only
// literals and conversions of literals are meaningful.
func tlaExpr(e ast.Expression, env *tlaEnv) (string, error) {
	payload := env.payload
	switch n := e.(type) {
	case *ast.RecordLiteral:
		// A record element value (init of an array of records); an array
		// field of the record is a function, by the declared field type.
		var declared *ast.RecordLiteral
		if n.TypeName != nil && env.records != nil {
			declared = env.records[n.TypeName.Value]
		}
		var fields []string
		for _, f := range n.FieldOrder {
			var v string
			var err error
			if _, isArray := f.Value.(*ast.ArrayLiteral); isArray && declared != nil {
				v, err = tlaInitValue(f.Value, declared.Fields[f.Name], env)
			} else {
				v, err = tlaExpr(f.Value, env)
			}
			if err != nil {
				return "", err
			}
			fields = append(fields, fmt.Sprintf("%s |-> %s", f.Name, v))
		}
		return "[" + strings.Join(fields, ", ") + "]", nil
	case *ast.IntegerLiteral:
		return fmt.Sprintf("%d", n.Value), nil
	case *ast.Boolean:
		if n.Value {
			return "TRUE", nil
		}
		return "FALSE", nil
	case *ast.Identifier:
		if term, isBinder := env.binders[n.Value]; isBinder {
			return term, nil
		}
		if n.Value == payload && payload != "" {
			return n.Value, nil
		}
		if env.stateVar != "" && n.Value == env.stateVar {
			return "state", nil
		}
		if env.boundVars[n.Value] {
			return n.Value, nil
		}
		return "", fmt.Errorf("identifier %s is not the payload or a data field", n.Value)
	case *ast.VariantExpression:
		// A state named as a variant (`s == .Locked`) is its string.
		if n.Payload == nil && n.Variant != nil {
			return fmt.Sprintf("%q", n.Variant.Value), nil
		}
		return "", fmt.Errorf("variant %s does not translate", n.String())
	case *ast.IndexExpression:
		if field, ok := payloadField(n, payload); ok {
			// A record payload's field reads as the TLA+ record field.
			return payload + "." + field, nil
		}
		if term, ok, err := tlaBinderPath(n, env); ok || err != nil {
			// A path over a predicate form's bound element: peers[k].view.
			return term, err
		}
		// A data path of any depth — data.f, data.f[i], data.f[i].sub,
		// data.f.sub[j] — reads as the same path over the variable.
		field, selector, err := tlaDataPath(n, env)
		if err != nil {
			return "", err
		}
		return field + selector, nil
	case *ast.InvocationExpression:
		fn, ok := n.Function.(*ast.Identifier)
		if ok && conversionNames[fn.Value] && len(n.Arguments) == 1 {
			return tlaExpr(n.Arguments[0], env)
		}
		if form, field, sub, binder, pred, isQuantifier := quantifierCallFull(n); isQuantifier && field != "" {
			// count/all/any/none over an array field: Cardinality of the
			// true slots, or a bounded quantifier (112-protocols.md section 4).
			length, known := env.lengths[field]
			if !known {
				return "", fmt.Errorf("%s over data.%s, which is not an array field", form, field)
			}
			element := fmt.Sprintf("%s[k]", field)
			if sub != "" {
				element += "." + sub
			}
			if pred != nil {
				// The predicate form: the predicate over the element at k.
				translated, err := tlaExpr(pred, env.withBinder(binder, element))
				if err != nil {
					return "", err
				}
				element = translated
			}
			bound := fmt.Sprintf("k \\in 0..%d", length-1)
			switch form {
			case "count":
				env.useFiniteSets()
				return fmt.Sprintf("Cardinality({%s : %s})", bound, element), nil
			case "all":
				return fmt.Sprintf("(\\A %s : %s)", bound, element), nil
			case "any":
				return fmt.Sprintf("(\\E %s : %s)", bound, element), nil
			case "none":
				return fmt.Sprintf("(\\A %s : ~%s)", bound, element), nil
			}
		}
		return "", fmt.Errorf("calls other than width conversions and count/all/any/none do not translate")
	case *ast.PrefixExpression:
		inner, err := tlaExpr(n.Right, env)
		if err != nil {
			return "", err
		}
		switch n.Operator {
		case "!":
			return "~(" + inner + ")", nil
		case "-":
			return "-(" + inner + ")", nil
		}
		return "", fmt.Errorf("prefix operator %s does not translate", n.Operator)
	case *ast.InfixExpression:
		op, ok := tlaOperators[n.Operator]
		if !ok {
			return "", fmt.Errorf("operator %s does not translate", n.Operator)
		}
		left, err := tlaExpr(n.Left, env)
		if err != nil {
			return "", err
		}
		right, err := tlaExpr(n.Right, env)
		if err != nil {
			return "", err
		}
		return "(" + left + " " + op + " " + right + ")", nil
	}
	return "", fmt.Errorf("expression %T does not translate", e)
}

// sortedFieldNames is a deterministic helper for diagnostics.
func sortedFieldNames(fields map[string]ast.Expression) []string {
	names := make([]string, 0, len(fields))
	for name := range fields {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// tlaBinderPath reads a path rooted at a predicate form's bound element —
// p.acked, p.log[i] — as the same path over the element's term.
func tlaBinderPath(target *ast.IndexExpression, env *tlaEnv) (string, bool, error) {
	if target == nil || len(env.binders) == 0 {
		return "", false, nil
	}
	var selectors []string
	node := target
	for {
		if node.Dot {
			sub, isIdent := node.Index.(*ast.Identifier)
			if !isIdent {
				return "", false, nil
			}
			selectors = append([]string{"." + sub.Value}, selectors...)
		} else {
			index, err := tlaExpr(node.Index, env)
			if err != nil {
				return "", true, err
			}
			selectors = append([]string{"[" + index + "]"}, selectors...)
		}
		switch left := node.Left.(type) {
		case *ast.Identifier:
			term, isBinder := env.binders[left.Value]
			if !isBinder {
				return "", false, nil
			}
			return term + strings.Join(selectors, ""), true, nil
		case *ast.IndexExpression:
			node = left
		default:
			return "", false, nil
		}
	}
}
