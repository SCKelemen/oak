package typechecker

import (
	"slices"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// borrowTypeInfo retains checked expression types after local scopes close.
// Borrow checking consumes this information without re-running inference.
type borrowTypeInfo struct {
	payloads     map[string]map[string]Type
	adts         map[string]*object.ADTType
	expressions  map[ast.Expression]Type
	declarations map[*ast.VariableDeclaration]Type
	simdCalls    map[*ast.InvocationExpression]string
	// regions is the erased region structure of functions and records
	// (typechecker/regions.go), read by the borrow checker.
	regions *regionInfo
	// declaredRecord resolves a name written before the record it names
	// was declared (forward_records.go); nil for any other name.
	declaredRecord func(*ADTType) *RecordType
}

// forwardRecord is the record a name stands for when the name was written
// before the record's declaration (forward_records.go): what the record
// stores, the name stores.
func (info *borrowTypeInfo) forwardRecord(name *ADTType) *RecordType {
	if info == nil || info.declaredRecord == nil {
		return nil
	}
	return info.declaredRecord(name)
}

func (e *TypeEnvironment) borrowMetadata() *borrowTypeInfo {
	for e != nil {
		if e.borrowInfo != nil {
			return e.borrowInfo
		}
		e = e.outer
	}
	return nil
}

// CheckedExpressionType returns the type recorded during successful checking.
func (e *TypeEnvironment) CheckedExpressionType(expr ast.Expression) Type {
	if info := e.borrowMetadata(); info != nil {
		return info.expressions[expr]
	}
	return nil
}

// CheckedDeclarationType includes declarations without initializers.
func (e *TypeEnvironment) CheckedDeclarationType(stmt *ast.VariableDeclaration) Type {
	if info := e.borrowMetadata(); info != nil {
		return info.declarations[stmt]
	}
	return nil
}

// EnumDomainSize reports the number of declared alternatives of a checked
// quantifier's named sum type. Its type check has already ruled out payloads.
func (e *TypeEnvironment) EnumDomainSize(name string) (int, bool) {
	if info := e.borrowMetadata(); info != nil {
		if adt := info.adts[name]; adt != nil {
			return len(adt.Variants), true
		}
	}
	return 0, false
}

// LoweredDeclarationAnnotation carries the checked representation across
// the AST copy made by lowering. Distinct instantiations and shadowed
// bindings can share a spelling or source location.
//
// A binding whose checked type is `int`, the type of an integer literal
// with no context (`x := 5`; docs/spec/25-type-inference.md section 3a),
// stays unannotated. The C backend has no spelling for `int`: which C type
// the platform names lower to is undecided (docs/notes/v1-roadmap-2026-11.md
// section 6, Q4), and the annotation would reach the C compiler as the
// undeclared `oak_int`. Without one the backend declares a local by its own
// default and refuses a global.
//
// An alias is annotated with its carrier, as ArgumentSpelling spells a type
// argument. The value of `byte(65)` keeps the name `byte` in its checked
// type and the value of `rune(66)` the name `rune`; they are `u8` and `u32`
// (docs/spec/90-backend.md section 3a), and the C backend has no spelling
// for the alias names either.
func (tc *TypeChecker) LoweredDeclarationAnnotation(stmt *ast.VariableDeclaration) ast.Expression {
	if stmt.Type != nil || tc == nil {
		return stmt.Type
	}
	checked := tc.env.CheckedDeclarationType(stmt)
	if primitive, ok := checked.(*PrimitiveType); ok {
		if primitive.Name == "int" {
			return nil
		}
		// A refinement constructor can share a primitive spelling. In an
		// annotation that spelling selects the primitive, so carry the checked
		// representation through lowering without reinterpreting the name.
		if carrier := normalizePrimitiveName(primitive.Name); carrier != primitive.Name ||
			primitive.Refinement != "" && conversionPrimitives[normalizePrimitiveName(primitive.Refinement)] != 0 {
			return &ast.Identifier{Token: stmt.Token, Value: carrier}
		}
	}
	return typeExpressionFor(checked, stmt.Token)
}

// ContainsBorrowStorage examines storage, including instantiated ADT payloads.
// Type arguments alone are not storage: phantom parameters remain borrow-free.
// GADT variants are considered conservatively, even when an index equation
// might make a variant unreachable.
func (e *TypeEnvironment) ContainsBorrowStorage(typ Type) bool {
	return e.containsBorrowStorage(typ, nil)
}

func (e *TypeEnvironment) containsBorrowStorage(typ Type, parameters map[string]bool) bool {
	info := e.borrowMetadata()
	// Probe each reachable state once per pass. A recursive back edge starts
	// at false. Newly discovered positive facts persist across passes, so an
	// earlier provisional false (including one used as a type argument) is
	// reconsidered until the root is true or every reachable fact is stable.
	// Storage is monotone: fields and variants combine by OR, and replacing
	// an owned type argument by a borrowed one cannot remove stored borrows.
	// A stored descriptor has a finite witness: it is introduced in a
	// payload or comes from one particular type argument. Check the empty
	// binding and singleton bindings on demand. A declaration of arity k
	// therefore has at most k+1 cache contexts, even through permutations
	// and expanding recursion. See Oak.BorrowSources.
	type storageContext struct {
		definition *object.ADTType
		borrowed   *string // points into definition.TypeParams; nil means all are owned
	}
	type storageNode struct {
		typ Type // nil for a nominal payload
		storageContext
	}
	type presence struct {
		borrowed bool
		pass     int
	}
	facts := make(map[storageNode]presence)
	pass := 1
	var changed bool
	resolve := func(node storageNode, compute func() bool) bool {
		fact := facts[node]
		if fact.borrowed || fact.pass == pass {
			return fact.borrowed
		}
		facts[node] = presence{pass: pass}
		if compute() {
			facts[node] = presence{borrowed: true}
			changed = true
			return true
		}
		return false
	}
	var visit func(Type, storageContext) bool
	payload := func(name string, def *object.ADTType, borrowed *string) bool {
		context := storageContext{definition: def, borrowed: borrowed}
		return resolve(storageNode{storageContext: context}, func() bool {
			for _, variant := range def.Variants {
				if visit(info.payloads[name][variant.Name], context) {
					return true
				}
			}
			return false
		})
	}
	visit = func(typ Type, context storageContext) bool {
		if typ == nil {
			return false
		}
		switch t := typ.(type) {
		case *PrimitiveType:
			return false
		case *StringType:
			return true
		case *ArrayType:
			if t.IsSlice || t.IsSpan {
				return true
			}
		case *ADTType:
			if context.definition == nil {
				if borrowed, parameter := parameters[t.Name]; parameter {
					return borrowed
				}
			} else {
				if context.borrowed != nil && *context.borrowed == t.Name {
					return true
				}
				// An unmarked parameter is owned, even when its spelling
				// shadows a global sum. Ordinary parameter reads need no scan.
				if slices.Contains(context.definition.TypeParams, t.Name) {
					return false
				}
			}
			// A record named before its declaration stores what the
			// record stores.
			if record := info.forwardRecord(t); record != nil {
				return visit(record, context)
			}
			if context.definition != nil && info.adts[t.Name] == nil {
				return false
			}
		}
		// Cache the expression before evaluating its arguments. In a DAG the
		// same application can occur many times under the same bindings.
		return resolve(storageNode{typ, context}, func() bool {
			if name, _, args, nominal := adtInstantiation(typ); nominal && info != nil {
				def := info.adts[name]
				if def == nil {
					return false
				}
				if payload(name, def, nil) {
					return true
				}
				for i, arg := range args[:min(len(args), len(def.TypeParams))] {
					if visit(arg, context) && payload(name, def, &def.TypeParams[i]) {
						return true
					}
				}
				return false
			}
			switch t := typ.(type) {
			case *ArrayType:
				return visit(t.ElementType, context)
			case *RecordType:
				for _, field := range t.Fields {
					if visit(field, context) {
						return true
					}
				}
			case *UnionType:
				for _, member := range t.Types {
					if visit(member, context) {
						return true
					}
				}
			case *IntersectionType:
				for _, member := range t.Types {
					if visit(member, context) {
						return true
					}
				}
			}
			return false
		})
	}
	for {
		changed = false
		if visit(typ, storageContext{}) {
			return true
		}
		if !changed {
			return false
		}
		pass++
	}
}

// CheckedSIMDOperation identifies a resolved builtin, never a shadowing field.
// SIMD stores affect only their explicit span; no SIMD operation writes an
// unrelated global owner. Borrow checking uses this after local scopes close.
func (e *TypeEnvironment) CheckedSIMDOperation(call *ast.InvocationExpression) string {
	if info := e.borrowMetadata(); info != nil {
		return info.simdCalls[call]
	}
	return ""
}

// BorrowPath is one piece of borrowed storage inside a value: the dotted
// path to it (fields by name, a variant's payload as `$Variant`, the empty
// path for the value itself) and whether it is writable.
type BorrowPath struct {
	Path string
	Span bool
}

// A type argument is interpreted in the environment where its application was
// written. In Box[Box[T]], forcing the outer parameter therefore starts a new
// expansion of Box. Following a recursive variant payload stays in its expansion.
type borrowPathBindings struct {
	names     []string
	arguments []Type
	outer     *borrowPathBindings
	expansion *borrowPathExpansion
	storage   map[string]bool
}

// Opaque containers and recursive edges need only know whether a parameter
// carries storage. Compute those facts on demand, including for nested arguments.
func (b *borrowPathBindings) storageFacts(e *TypeEnvironment) map[string]bool {
	if b == nil {
		return nil
	}
	if b.storage == nil {
		b.storage = make(map[string]bool, len(b.names))
		outer := b.outer.storageFacts(e)
		for i, name := range b.names {
			b.storage[name] = i < len(b.arguments) && e.containsBorrowStorage(b.arguments[i], outer)
		}
	}
	return b.storage
}

type borrowPathExpansion struct {
	parent *borrowPathExpansion
	record *RecordType
	adt    *object.ADTType
}

// BorrowPaths lists every view or span a value carries in declaration order.
// A successful result covers all paths. Opaque or recursive borrowed storage
// and shapes too large to enumerate return an incomplete result.
func (e *TypeEnvironment) BorrowPaths(typ Type) ([]BorrowPath, bool) {
	info := e.borrowMetadata()
	var paths []BorrowPath
	var parts []string
	// Unfolding a small shared declaration can produce exponentially many
	// distinct loans. Limit expansion work and discard partial lists.
	const maxExpandedNodes = 1 << 16
	remaining := maxExpandedNodes
	type instance struct {
		typ      Type
		bindings *borrowPathBindings
	}
	empty := make(map[instance]bool)
	var visit func(Type, *borrowPathBindings, *borrowPathExpansion) bool
	visit = func(typ Type, bindings *borrowPathBindings, expansion *borrowPathExpansion) bool {
		if remaining == 0 {
			return false
		}
		remaining--
		switch t := typ.(type) {
		case *StringType:
			return false
		case *UnionType, *IntersectionType:
			return !e.containsBorrowStorage(t, bindings.storageFacts(e))
		case *ArrayType:
			if t.IsSlice || t.IsSpan {
				paths = append(paths, BorrowPath{Path: strings.Join(parts, "."), Span: t.IsSpan})
				return true
			}
			return !e.containsBorrowStorage(t.ElementType, bindings.storageFacts(e))
		case *RecordType:
			key := instance{typ, bindings}
			if empty[key] {
				return true
			}
			start := len(paths)
			for frame := expansion; frame != nil; frame = frame.parent {
				if frame.record == t {
					return !e.containsBorrowStorage(t, bindings.storageFacts(e))
				}
			}
			frame := borrowPathExpansion{parent: expansion, record: t}
			names := t.Order
			if len(names) == 0 {
				for name := range t.Fields {
					names = append(names, name)
				}
				sort.Strings(names)
			}
			for _, name := range names {
				parts = append(parts, name)
				ok := visit(t.Fields[name], bindings, &frame)
				parts = parts[:len(parts)-1]
				if !ok {
					return false
				}
			}
			if len(paths) == start {
				empty[key] = true
			}
			return true
		case *ADTType:
			if bindings != nil {
				if i := slices.Index(bindings.names, t.Name); i >= 0 && i < len(bindings.arguments) {
					return visit(bindings.arguments[i], bindings.outer, bindings.expansion)
				}
			}
			// A record named before its declaration carries the record's
			// borrows.
			if record := info.forwardRecord(t); record != nil {
				return visit(record, bindings, expansion)
			}
		}
		name, _, args, nominal := adtInstantiation(typ)
		if !nominal || info == nil || info.adts[name] == nil {
			return true
		}
		key := instance{typ, bindings}
		if empty[key] {
			return true
		}
		start := len(paths)
		def := info.adts[name]
		for frame := expansion; frame != nil; frame = frame.parent {
			if frame.adt == def {
				return !e.containsBorrowStorage(typ, bindings.storageFacts(e))
			}
		}
		frame := borrowPathExpansion{parent: expansion, adt: def}
		var next *borrowPathBindings
		if len(def.TypeParams) > 0 {
			next = &borrowPathBindings{names: def.TypeParams, arguments: args, outer: bindings, expansion: expansion}
		}
		for _, variant := range def.Variants {
			if payload := info.payloads[name][variant.Name]; payload != nil {
				parts = append(parts, "$"+variant.Name)
				ok := visit(payload, next, &frame)
				parts = parts[:len(parts)-1]
				if !ok {
					return false
				}
			}
		}
		if len(paths) == start {
			empty[key] = true
		}
		return true
	}
	if !visit(typ, nil, nil) {
		if remaining == 0 && !e.ContainsBorrowStorage(typ) {
			return nil, true
		}
		return nil, false
	}
	return paths, true
}
