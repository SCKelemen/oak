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
func (tc *TypeChecker) LoweredDeclarationAnnotation(stmt *ast.VariableDeclaration) ast.Expression {
	if stmt.Type != nil || tc == nil {
		return stmt.Type
	}
	return typeExpressionFor(tc.env.CheckedDeclarationType(stmt), stmt.Token)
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
	type status uint8
	const (
		unknown status = iota
		visiting
		owned
		borrowed
	)
	// A back edge can hide a descriptor reachable through an ancestor's
	// other fields. Only memoize absence after a complete traversal.
	var backEdges uint64
	finished := func(start uint64, found bool) status {
		if found {
			return borrowed
		}
		if start == backEdges {
			return owned
		}
		return unknown
	}
	known := func(s status) (bool, bool) {
		if s == visiting {
			backEdges++
		}
		return s == borrowed, s != unknown
	}
	nominals := make(map[string]status)
	type storageNode struct {
		typ     Type
		context string
	}
	structural := make(map[storageNode]status)
	context := ""
	var visit func(Type, map[string]bool) bool
	visit = func(typ Type, bindings map[string]bool) (found bool) {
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
			if borrowed, parameter := bindings[t.Name]; parameter {
				return borrowed
			}
		}
		if name, _, args, nominal := adtInstantiation(typ); nominal && info != nil {
			def := info.adts[name]
			if def == nil {
				return false
			}
			// Abstract arguments to borrow presence. This finite state space
			// terminates even for expanding recursion such as F[F[T]].
			next := make(map[string]bool)
			key := name + ":"
			for i, parameter := range def.TypeParams {
				borrowed := i < len(args) && visit(args[i], bindings)
				next[parameter] = borrowed
				if borrowed {
					key += "1"
				} else {
					key += "0"
				}
			}
			if result, ok := known(nominals[key]); ok {
				return result
			}
			start := backEdges
			nominals[key] = visiting
			defer func() { nominals[key] = finished(start, found) }()
			previous := context
			context = key
			defer func() { context = previous }()
			for _, variant := range def.Variants {
				if visit(info.payloads[name][variant.Name], next) {
					return true
				}
			}
			return false
		}
		node := storageNode{typ, context}
		if result, ok := known(structural[node]); ok {
			return result
		}
		start := backEdges
		structural[node] = visiting
		defer func() { structural[node] = finished(start, found) }()
		switch t := typ.(type) {
		case *ArrayType:
			return visit(t.ElementType, bindings)
		case *RecordType:
			for _, field := range t.Fields {
				if visit(field, bindings) {
					return true
				}
			}
		case *UnionType:
			for _, member := range t.Types {
				if visit(member, bindings) {
					return true
				}
			}
		case *IntersectionType:
			for _, member := range t.Types {
				if visit(member, bindings) {
					return true
				}
			}
		}
		return false
	}
	return visit(typ, parameters)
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
		return nil, false
	}
	return paths, true
}
