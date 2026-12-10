package explore

import (
	"errors"
	"fmt"
	"math"
	"math/bits"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// protocolSpec holds the analyzed protocol metadata, finite step domain, and
// canonical bit-packed state layout derived from a checked SemanticModel.
type protocolSpec struct {
	Decl         *ast.ProtocolDeclaration
	Name         string
	Prefix       string
	WithData     bool
	StateType    string
	StepType     string
	DataType     string
	States       []string
	StateIndex   map[string]int
	StepVariants []stepVariantSpec
	// AllowedByState[si] lists step variant indices with at least one transition
	// leaving States[si], in ascending variant index order.
	AllowedByState [][]int
	Actions        []actionSpec
	// Pack layout: bit 0..StateBits-1 holds the control state tag (0 bits if len(States)<=1),
	// followed by all flattened leaf fields of NameData.
	StateBits     int
	PackFields    []packField
	TotalBits     int
	WordsPerState int
	// Invariant candidates declared as theorems over (NameState[, NameData]).
	InvariantCandidates []string
}

type stepVariantSpec struct {
	Index           int    // 0-based variant index in NameStep (matches derive.test_encode Kind)
	VariantName     string // Pascal-leading variant name (e.g. "Receives_vote")
	StepName        string // Original transition name (e.g. "receives_vote")
	PayloadType     typechecker.Type
	PayloadTypeName string
	StartRank       int
	Count           int
	// PayloadDims decomposes PayloadType into sequential finite dimensions
	// (last dimension varies fastest, matching prove/domains.go rank order).
	PayloadDims []domainDim
	IsRecord    bool
	RecordName  string
	FieldNames  []string
}

type domainDimKind int

const (
	dimUnit domainDimKind = iota
	dimBool
	dimInt
	dimEnum
)

type domainDim struct {
	Kind       domainDimKind
	FieldName  string   // empty for non-record payloads
	TypeName   string   // Oak type spelling (may be refined type name)
	BaseType   string   // u8, i8, u16, i16, Bool, etc.
	Refinement string   // refinement name if refined
	IntValues  []int64  // admitted integer values for dimInt
	Contiguous bool     // true if IntValues == [Start, Start+1, ..., Start+len-1]
	Start      int64    // first value when Contiguous
	Variants   []string // variant names for dimEnum
	Count      int
}

type actionSpec struct {
	Rank           int
	VariantIndex   int
	VariantName    string
	StepName       string
	StepObj        object.Object
	PayloadDisplay string
	Args           map[string]string
	Command        ReplayCommand
}

type packKind int

const (
	packBool packKind = iota
	packU8
	packI8
	packU16
	packI16
	packU32
	packI32
	packU64
	packI64
	packF32
	packF64
	packEnum
)

type packField struct {
	Path       string // Oak expression rooted at data var `d`, e.g. "d.stages[u32(0)]"
	Kind       packKind
	Bits       int
	BitOffset  int
	Refinement string   // non-empty if the Oak leaf type is a refinement
	EnumType   string   // ADT type name for packEnum
	Variants   []string // variant names for packEnum
}

// loadModelEnvironment evaluates top-level declarations of a checked model in
// an isolated interpreter environment (mirroring prove/environment.go).
func loadModelEnvironment(model *compiler.SemanticModel) (*object.Environment, error) {
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil {
		return nil, fmt.Errorf("explore: nil semantic model")
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	loaded := &object.NaNs{}
	env.TrackDerivedGlobals()
	env.SetEvaluation(object.Evaluation{NaNs: loaded})
	defer func() {
		if loaded.Yielded() == 0 && loaded.Observed() == 0 {
			env.SetEvaluation(object.Evaluation{})
		}
	}()
	var variable map[string]bool
	unavailable := map[*object.Error]bool{}
	for _, stmt := range model.Tree.Root.Statements {
		decl, global := stmt.(*ast.VariableDeclaration)
		if global && decl.Name != nil {
			if variable == nil {
				variable = codegen.VariableGlobalValues(model.Tree.Root)
			}
			_, target := typechecker.TargetConstantCall(decl.Value)
			checked := model.TypeChecker.Env().CheckedDeclarationType(decl)
			isSpan := false
			if arr, ok := checked.(*typechecker.ArrayType); ok && arr.IsSpan {
				isSpan = true
			}
			if variable[decl.Name.Value] || decl.Measured != nil || target || decl.Section != "" || decl.Threadgroup ||
				typechecker.ContainsAtomicStorage(checked) || isSpan {
				problem := &object.Error{Message: fmt.Sprintf("package state %s is not constant", decl.Name.Value)}
				unavailable[problem] = true
				env.Set(decl.Name.Value, problem)
				continue
			}
		}
		if fn, ok := stmt.(*ast.FunctionStatement); ok && len(fn.Dispatch) > 0 {
			copied := *fn
			copied.Dispatch = nil
			stmt = &copied
		}
		name := ""
		if global && decl.Name != nil {
			name = decl.Name.Value
		}
		before := loaded.Observed()
		result, stopped := evaluator.GuardSomeNaN(loaded, func() object.Object {
			return evaluator.Eval(stmt, env)
		})
		if name != "" && loaded.Observed() != before {
			env.MarkDerivedGlobal(name)
		}
		if problem, failed := result.(*object.Error); failed {
			if name != "" && (stopped || unavailable[problem]) {
				unavailable[problem] = true
				env.Set(name, problem)
				continue
			}
			return nil, errors.New(problem.Message)
		}
	}
	return env, nil
}

// selectProtocol finds the requested protocol declaration in model.
func selectProtocol(model *compiler.SemanticModel, protocolName string) (*ast.ProtocolDeclaration, error) {
	if model == nil || model.Tree == nil {
		return nil, fmt.Errorf("explore: nil semantic model")
	}
	decls := compiler.Protocols(model.Tree)
	if len(decls) == 0 {
		return nil, fmt.Errorf("explore: model declares no protocol")
	}
	if protocolName == "" {
		return decls[0], nil
	}
	for _, d := range decls {
		if d.Name != nil && d.Name.Value == protocolName {
			return d, nil
		}
	}
	names := make([]string, 0, len(decls))
	for _, d := range decls {
		if d.Name != nil {
			names = append(names, d.Name.Value)
		}
	}
	return nil, fmt.Errorf("explore: protocol %q not found (available: %s)", protocolName, strings.Join(names, ", "))
}

// stepVariantName mirrors compiler/protocols.go's variantName spelling.
func stepVariantName(transition string) string {
	if transition == "" {
		return transition
	}
	return strings.ToUpper(transition[:1]) + transition[1:]
}

// analyzeProtocolSpec inspects a checked model and protocol declaration to
// build its complete step domain, action rank table, and packed state layout.
func analyzeProtocolSpec(model *compiler.SemanticModel, env *object.Environment, decl *ast.ProtocolDeclaration, maxStepDomain int) (*protocolSpec, error) {
	if maxStepDomain <= 0 {
		maxStepDomain = DefaultMaxStepDomain
	}
	tc := model.TypeChecker
	name := decl.Name.Value
	prefix := compiler.ProtocolPrefix(name)
	stateType := name + "State"
	stepType := name + "Step"
	dataType := name + "Data"

	stateVariants, ok := tc.ADTVariants(stateType)
	if !ok || len(stateVariants) == 0 {
		return nil, fmt.Errorf("explore: protocol %s state type %s did not resolve", name, stateType)
	}
	states := make([]string, len(stateVariants))
	stateIndex := make(map[string]int, len(stateVariants))
	for i, v := range stateVariants {
		states[i] = v.Name
		stateIndex[v.Name] = i
	}

	// Map variant name -> original transition name, and allowed variants per source state.
	variantToStep := make(map[string]string)
	allowedSet := make([]map[string]bool, len(states))
	for i := range allowedSet {
		allowedSet[i] = make(map[string]bool)
	}
	for _, tr := range decl.Transitions {
		if tr == nil || tr.Name == nil || tr.From == nil {
			continue
		}
		vn := stepVariantName(tr.Name.Value)
		if _, exists := variantToStep[vn]; !exists {
			variantToStep[vn] = tr.Name.Value
		}
		if si, ok := stateIndex[tr.From.Value]; ok {
			allowedSet[si][vn] = true
		}
	}

	stepADTVariants, ok := tc.ADTVariants(stepType)
	if !ok || len(stepADTVariants) == 0 {
		return nil, fmt.Errorf("explore: protocol %s step type %s did not resolve", name, stepType)
	}

	enum := newDomainEnumerator(tc, env)
	spec := &protocolSpec{
		Decl:           decl,
		Name:           name,
		Prefix:         prefix,
		WithData:       decl.Data != nil,
		StateType:      stateType,
		StepType:       stepType,
		DataType:       dataType,
		States:         states,
		StateIndex:     stateIndex,
		AllowedByState: make([][]int, len(states)),
	}

	totalRanks := 0
	for vi, v := range stepADTVariants {
		stepName := variantToStep[v.Name]
		if stepName == "" {
			stepName = strings.ToLower(v.Name[:1]) + v.Name[1:]
		}
		sv := stepVariantSpec{
			Index:       vi,
			VariantName: v.Name,
			StepName:    stepName,
			PayloadType: v.Payload,
			StartRank:   totalRanks,
		}
		if v.Payload == nil {
			sv.Count = 1
			if totalRanks+1 > maxStepDomain {
				return nil, fmt.Errorf("explore: step domain exceeds max step domain %d", maxStepDomain)
			}
			spec.Actions = append(spec.Actions, actionSpec{
				Rank:         totalRanks,
				VariantIndex: vi,
				VariantName:  v.Name,
				StepName:     stepName,
				StepObj:      &object.ADTValue{TypeName: stepType, Variant: v.Name},
				Command:      ReplayCommand{Kind: uint32(vi)},
			})
			totalRanks++
		} else {
			sv.PayloadTypeName = tc.SourceSpelling(v.Payload)
			dims, isRec, recName, fieldNames, err := enum.decomposePayload(v.Payload)
			if err != nil {
				return nil, fmt.Errorf("explore: %s.%s payload: %w", stepType, v.Name, err)
			}
			sv.PayloadDims = dims
			sv.IsRecord = isRec
			sv.RecordName = recName
			sv.FieldNames = fieldNames
			prod := int64(1)
			for _, d := range dims {
				if d.Count == 0 {
					prod = 0
					break
				}
				if prod > int64(maxStepDomain)/int64(d.Count) {
					return nil, fmt.Errorf("explore: %s.%s step values exceed max step domain %d (refine payload types)", stepType, v.Name, maxStepDomain)
				}
				prod *= int64(d.Count)
			}
			if int64(totalRanks)+prod > int64(maxStepDomain) {
				return nil, fmt.Errorf("explore: total step values exceed max step domain %d (refine payload types)", maxStepDomain)
			}
			sv.Count = int(prod)
			for localRank := 0; localRank < sv.Count; localRank++ {
				payloadObj, display, args, words := materializePayload(dims, isRec, recName, fieldNames, localRank)
				spec.Actions = append(spec.Actions, actionSpec{
					Rank:           totalRanks,
					VariantIndex:   vi,
					VariantName:    v.Name,
					StepName:       stepName,
					StepObj:        &object.ADTValue{TypeName: stepType, Variant: v.Name, Value: payloadObj},
					PayloadDisplay: display,
					Args:           args,
					Command:        ReplayCommand{Kind: uint32(vi), Target: words[0], Value: words[1]},
				})
				totalRanks++
			}
		}
		spec.StepVariants = append(spec.StepVariants, sv)
		for si := range states {
			if allowedSet[si][v.Name] {
				spec.AllowedByState[si] = append(spec.AllowedByState[si], vi)
			}
		}
	}

	// Build bit-packed state layout.
	if len(states) > 1 {
		spec.StateBits = bits.Len(uint(len(states) - 1))
	}
	bitOffset := spec.StateBits
	if spec.WithData {
		dataTyp := tc.ParseTypeExpression(&ast.Identifier{Value: dataType})
		if dataTyp == nil {
			return nil, fmt.Errorf("explore: protocol %s data type %s did not resolve", name, dataType)
		}
		fields, nextBit, err := flattenPackFields(tc, dataTyp, "d", bitOffset)
		if err != nil {
			return nil, fmt.Errorf("explore: packing %s: %w", dataType, err)
		}
		spec.PackFields = fields
		bitOffset = nextBit
	}
	spec.TotalBits = bitOffset
	if spec.TotalBits == 0 {
		spec.WordsPerState = 1
	} else {
		spec.WordsPerState = (spec.TotalBits + 63) / 64
	}

	// Discover explicit invariants targeting this protocol. A plain
	// theorem is universal and is not an invariant, whatever its parameter
	// types are named (docs/spec/125-verification.md section 2a).
	for _, stmt := range model.Tree.Root.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || !fn.Invariant || fn.Name == nil || fn.ProtocolProof != nil {
			continue
		}
		if matchesProtocolInvariant(fn, spec) {
			spec.InvariantCandidates = append(spec.InvariantCandidates, fn.Name.Value)
		}
	}

	return spec, nil
}

// matchesProtocolInvariant reports whether fn is an explicit invariant of the
// protocol (docs/spec/125-verification.md section 2a). A plain theorem is
// universal and is not an invariant, whatever its parameter types are named.
func matchesProtocolInvariant(fn *ast.FunctionStatement, spec *protocolSpec) bool {
	if fn == nil || !fn.Invariant || len(fn.TypeParams) != 0 {
		return false
	}
	_, ok := compiler.InvariantParameterRoles(fn, spec.Decl)
	return ok
}

// matchesProtocolPredicateSignature reports whether fn is a state predicate
// over the protocol's projected (state[, data]) types. Reachability, terminal
// and liveness predicates may be plain functions or theorems; only invariants
// carry reachable-state semantics.
func matchesProtocolPredicateSignature(fn *ast.FunctionStatement, spec *protocolSpec) bool {
	if fn == nil || len(fn.TypeParams) != 0 {
		return false
	}
	wantParams := 1
	if spec.WithData {
		wantParams = 2
	}
	if len(fn.Parameters) != wantParams {
		return false
	}
	p0, ok := fn.Parameters[0].Type.(*ast.Identifier)
	if !ok || p0.Value != spec.StateType {
		return false
	}
	if spec.WithData {
		p1, ok := fn.Parameters[1].Type.(*ast.Identifier)
		if !ok || p1.Value != spec.DataType {
			return false
		}
	}
	return true
}

// domainEnumerator enumerates finite domains matching prove/domains.go exactly.
type domainEnumerator struct {
	tc      *typechecker.TypeChecker
	env     *object.Environment
	refined map[string][]int64
}

func newDomainEnumerator(tc *typechecker.TypeChecker, env *object.Environment) *domainEnumerator {
	return &domainEnumerator{
		tc:      tc,
		env:     env,
		refined: make(map[string][]int64),
	}
}

func enumerableIntRange(name string) (int64, int64, bool) {
	switch name {
	case "u8", "byte":
		return 0, math.MaxUint8, true
	case "i8":
		return math.MinInt8, math.MaxInt8, true
	case "u16":
		return 0, math.MaxUint16, true
	case "i16":
		return math.MinInt16, math.MaxInt16, true
	}
	return 0, 0, false
}

func (e *domainEnumerator) refinedIntValues(refName, baseName string) ([]int64, error) {
	if cached, ok := e.refined[refName]; ok {
		return cached, nil
	}
	low, high, ok := enumerableIntRange(baseName)
	if !ok {
		return nil, fmt.Errorf("refinement %s over %s is not enumerable", refName, baseName)
	}
	_, predicate, found := e.tc.Refinement(refName)
	if !found {
		return nil, fmt.Errorf("refinement %s is unknown", refName)
	}
	scope := object.NewEnclosedEnvironment(e.env)
	defer object.ReleaseEnvironment(scope)
	nans := &object.NaNs{}
	scope.SetEvaluation(object.Evaluation{NaNs: nans})
	var vals []int64
	for n := low; n <= high; n++ {
		scope.Set("value", &object.Integer{Value: n})
		res, _ := evaluator.GuardSomeNaN(nans, func() object.Object {
			return evaluator.Eval(predicate, scope)
		})
		if nans.Observed() != 0 {
			return nil, fmt.Errorf("refinement %s at %d observed NaN bits", refName, n)
		}
		switch v := res.(type) {
		case *object.Boolean:
			if v.Value {
				vals = append(vals, n)
			}
		case *object.Error:
			return nil, fmt.Errorf("refinement %s at %d: %s", refName, n, v.Message)
		default:
			return nil, fmt.Errorf("refinement %s at %d did not return Bool", refName, n)
		}
	}
	e.refined[refName] = vals
	return vals, nil
}

func (e *domainEnumerator) scalarDim(typ typechecker.Type, fieldName string) (domainDim, error) {
	switch t := typ.(type) {
	case *typechecker.UnitType:
		return domainDim{Kind: dimUnit, FieldName: fieldName, TypeName: "()", Count: 1}, nil
	case *typechecker.BoolType:
		return domainDim{Kind: dimBool, FieldName: fieldName, TypeName: "Bool", BaseType: "Bool", Count: 2}, nil
	case *typechecker.PrimitiveType:
		low, high, ok := enumerableIntRange(t.Name)
		if !ok {
			return domainDim{}, fmt.Errorf("%s is not a finite enumerable scalar", typ.String())
		}
		base := normalizeScalarBase(t.Name)
		if t.Refinement == "" {
			n := int(high - low + 1)
			vals := make([]int64, n)
			for i := 0; i < n; i++ {
				vals[i] = low + int64(i)
			}
			return domainDim{
				Kind:       dimInt,
				FieldName:  fieldName,
				TypeName:   base,
				BaseType:   base,
				IntValues:  vals,
				Contiguous: true,
				Start:      low,
				Count:      n,
			}, nil
		}
		vals, err := e.refinedIntValues(t.Refinement, base)
		if err != nil {
			return domainDim{}, err
		}
		contig := len(vals) > 0
		var start int64
		if len(vals) > 0 {
			start = vals[0]
			for i, v := range vals {
				if v != start+int64(i) {
					contig = false
					break
				}
			}
		}
		return domainDim{
			Kind:       dimInt,
			FieldName:  fieldName,
			TypeName:   t.Refinement,
			BaseType:   base,
			Refinement: t.Refinement,
			IntValues:  vals,
			Contiguous: contig,
			Start:      start,
			Count:      len(vals),
		}, nil
	case *typechecker.ADTType:
		variants, ok := e.tc.ADTVariants(t.Name)
		if !ok || len(variants) == 0 {
			return domainDim{}, fmt.Errorf("%s is unknown or empty", t.Name)
		}
		names := make([]string, len(variants))
		for i, v := range variants {
			if v.Payload != nil {
				return domainDim{}, fmt.Errorf("ADT payload %s.%s with nested payload is unsupported", t.Name, v.Name)
			}
			names[i] = v.Name
		}
		return domainDim{
			Kind:      dimEnum,
			FieldName: fieldName,
			TypeName:  t.Name,
			BaseType:  t.Name,
			Variants:  names,
			Count:     len(names),
		}, nil
	}
	return domainDim{}, fmt.Errorf("unsupported payload dimension type %s", typ.String())
}

func (e *domainEnumerator) decomposePayload(typ typechecker.Type) (dims []domainDim, isRecord bool, recordName string, fieldNames []string, err error) {
	if rec, ok := typ.(*typechecker.RecordType); ok {
		if rec.Name == "" {
			return nil, false, "", nil, fmt.Errorf("anonymous record payload is unsupported")
		}
		order, fields, ok := e.tc.RecordFields(rec.Name)
		if !ok {
			return nil, false, "", nil, fmt.Errorf("record %s is unknown", rec.Name)
		}
		dims = make([]domainDim, 0, len(order))
		for _, fname := range order {
			d, err := e.scalarDim(fields[fname], fname)
			if err != nil {
				return nil, false, "", nil, fmt.Errorf("field %s: %w", fname, err)
			}
			dims = append(dims, d)
		}
		return dims, true, rec.Name, order, nil
	}
	d, err := e.scalarDim(typ, "")
	if err != nil {
		return nil, false, "", nil, err
	}
	return []domainDim{d}, false, "", nil, nil
}

func materializePayload(dims []domainDim, isRecord bool, recordName string, fieldNames []string, localRank int) (object.Object, string, map[string]string, [2]uint32) {
	// Last dimension varies fastest (exact match with prove/domains.go).
	indices := make([]int, len(dims))
	rem := localRank
	for i := len(dims) - 1; i >= 0; i-- {
		indices[i] = rem % dims[i].Count
		rem /= dims[i].Count
	}
	var words [2]uint32
	if !isRecord {
		obj, text, w := dimValueObject(dims[0], indices[0])
		words[0] = w
		args := map[string]string{"value": text}
		return obj, text, args, words
	}
	recFields := make(map[string]object.Object, len(dims))
	args := make(map[string]string, len(dims))
	parts := make([]string, len(dims))
	for i, d := range dims {
		obj, text, w := dimValueObject(d, indices[i])
		recFields[fieldNames[i]] = obj
		args[fieldNames[i]] = text
		parts[i] = fieldNames[i] + ": " + text
		if i < 2 {
			words[i] = w
		}
	}
	rec := &object.Record{Fields: recFields, Order: fieldNames}
	return rec, "{" + strings.Join(parts, ", ") + "}", args, words
}

func dimValueObject(d domainDim, idx int) (object.Object, string, uint32) {
	switch d.Kind {
	case dimUnit:
		return evaluator.NULL, "()", 0
	case dimBool:
		b := idx == 1
		w := uint32(0)
		if b {
			w = 1
		}
		return evaluator.Bool(b), strconv.FormatBool(b), w
	case dimInt:
		v := d.IntValues[idx]
		var w uint32
		switch d.BaseType {
		case "i8":
			w = uint32(uint8(int8(v)))
		case "i16":
			w = uint32(uint16(int16(v)))
		default:
			w = uint32(v)
		}
		return &object.Integer{Value: v}, strconv.FormatInt(v, 10), w
	case dimEnum:
		vname := d.Variants[idx]
		return &object.ADTValue{TypeName: d.TypeName, Variant: vname}, vname, uint32(idx)
	default:
		return evaluator.NULL, "()", 0
	}
}

func normalizeScalarBase(name string) string {
	switch name {
	case "byte":
		return "u8"
	case "rune":
		return "u32"
	default:
		return name
	}
}

func flattenPackFields(tc *typechecker.TypeChecker, typ typechecker.Type, path string, bitOffset int) ([]packField, int, error) {
	switch t := typ.(type) {
	case *typechecker.BoolType:
		return []packField{{Path: path, Kind: packBool, Bits: 1, BitOffset: bitOffset}}, bitOffset + 1, nil
	case *typechecker.PrimitiveType:
		base := normalizeScalarBase(t.Name)
		if base == "int" {
			if tc.GetIntSize() == 4 {
				base = "i32"
			} else {
				base = "i64"
			}
		} else if base == "uint" {
			if tc.GetIntSize() == 4 {
				base = "u32"
			} else {
				base = "u64"
			}
		}
		var kind packKind
		var width int
		switch base {
		case "u8":
			kind, width = packU8, 8
		case "i8":
			kind, width = packI8, 8
		case "u16":
			kind, width = packU16, 16
		case "i16":
			kind, width = packI16, 16
		case "u32":
			kind, width = packU32, 32
		case "i32":
			kind, width = packI32, 32
		case "u64":
			kind, width = packU64, 64
		case "i64":
			kind, width = packI64, 64
		case "f32":
			kind, width = packF32, 32
		case "f64":
			kind, width = packF64, 64
		default:
			return nil, 0, fmt.Errorf("unsupported primitive data field %s of type %s", path, typ.String())
		}
		return []packField{{
			Path:       path,
			Kind:       kind,
			Bits:       width,
			BitOffset:  bitOffset,
			Refinement: t.Refinement,
		}}, bitOffset + width, nil
	case *typechecker.ArrayType:
		if t.IsSpan || t.IsSlice || t.Length < 0 {
			return nil, 0, fmt.Errorf("non-fixed array field %s of type %s cannot be bit-packed", path, typ.String())
		}
		var out []packField
		cur := bitOffset
		for i := int64(0); i < t.Length; i++ {
			sub, next, err := flattenPackFields(tc, t.ElementType, fmt.Sprintf("%s[u32(%d)]", path, i), cur)
			if err != nil {
				return nil, 0, err
			}
			out = append(out, sub...)
			cur = next
		}
		return out, cur, nil
	case *typechecker.RecordType:
		if t.Name == "" {
			return nil, 0, fmt.Errorf("anonymous record field %s cannot be bit-packed", path)
		}
		order, fields, ok := tc.RecordFields(t.Name)
		if !ok {
			return nil, 0, fmt.Errorf("record %s at %s did not resolve", t.Name, path)
		}
		var out []packField
		cur := bitOffset
		for _, fname := range order {
			sub, next, err := flattenPackFields(tc, fields[fname], path+"."+fname, cur)
			if err != nil {
				return nil, 0, err
			}
			out = append(out, sub...)
			cur = next
		}
		return out, cur, nil
	case *typechecker.ADTType:
		variants, ok := tc.ADTVariants(t.Name)
		if !ok || len(variants) == 0 {
			return nil, 0, fmt.Errorf("ADT field %s of type %s did not resolve", path, t.Name)
		}
		names := make([]string, len(variants))
		for i, v := range variants {
			if v.Payload != nil {
				return nil, 0, fmt.Errorf("ADT field %s (%s.%s) with payload is not yet supported in packed state", path, t.Name, v.Name)
			}
			names[i] = v.Name
		}
		width := 0
		if len(names) > 1 {
			width = bits.Len(uint(len(names) - 1))
		}
		return []packField{{
			Path:      path,
			Kind:      packEnum,
			Bits:      width,
			BitOffset: bitOffset,
			EnumType:  t.Name,
			Variants:  names,
		}}, bitOffset + width, nil
	default:
		return nil, 0, fmt.Errorf("unsupported data field %s of type %s", path, typ.String())
	}
}

// formatObjectCanonical renders an interpreter object deterministically
// (matching prove/liveness.go's canonicalKey formatting).
func formatObjectCanonical(value object.Object) string {
	switch v := value.(type) {
	case *object.Record:
		names := make([]string, 0, len(v.Fields))
		for name := range v.Fields {
			names = append(names, name)
		}
		sort.Strings(names)
		parts := make([]string, len(names))
		for i, name := range names {
			parts[i] = name + ": " + formatObjectCanonical(v.Fields[name])
		}
		return "{" + strings.Join(parts, ", ") + "}"
	case *object.Array:
		parts := make([]string, len(v.Elements))
		for i, el := range v.Elements {
			parts[i] = formatObjectCanonical(el)
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case *object.ADTValue:
		if v.Value != nil {
			return v.Variant + "(" + formatObjectCanonical(v.Value) + ")"
		}
		return v.Variant
	case nil:
		return "()"
	default:
		return value.Inspect()
	}
}

func stateSummaryFromObjects(st, data object.Object) StateSummary {
	ctrl := formatObjectCanonical(st)
	summary := StateSummary{
		Control: ctrl,
		Text:    ctrl,
	}
	if data != nil {
		if rec, ok := data.(*object.Record); ok {
			fields := make(map[string]string, len(rec.Fields))
			for k, v := range rec.Fields {
				fields[k] = formatObjectCanonical(v)
			}
			summary.Data = fields
		}
		summary.Text = ctrl + " with " + formatObjectCanonical(data)
	}
	return summary
}

func deepCopyObject(value object.Object) object.Object {
	switch v := value.(type) {
	case *object.Record:
		fields := make(map[string]object.Object, len(v.Fields))
		for name, field := range v.Fields {
			fields[name] = deepCopyObject(field)
		}
		return &object.Record{Fields: fields, Order: v.Order}
	case *object.Array:
		elements := make([]object.Object, len(v.Elements))
		for i, element := range v.Elements {
			elements[i] = deepCopyObject(element)
		}
		return &object.Array{Elements: elements}
	case *object.ADTValue:
		if v.Value == nil {
			return v
		}
		return &object.ADTValue{TypeName: v.TypeName, Variant: v.Variant, Value: deepCopyObject(v.Value)}
	default:
		return value
	}
}
