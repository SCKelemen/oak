package typechecker

import (
	"slices"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/token"
)

// borrowTypeInfo retains checked expression types after local scopes close.
// Borrow checking consumes this information without re-running inference.
type borrowTypeInfo struct {
	payloads     map[string]map[string]Type
	adts         map[string]*object.ADTType
	expressions  map[ast.Expression]Type
	declarations map[*ast.VariableDeclaration]Type
	simdCalls    map[*ast.InvocationExpression]string
	// neverFlows holds, for an expression of type never that stands where
	// a value of another type is expected, that type (never_flow.go).
	neverFlows map[ast.Expression]Type
	// localFunctions holds the checked signature of each function declared
	// inside a body, by its declaration: its name is its body's
	// (docs/spec/10-syntax.md section 3).
	localFunctions map[*ast.FunctionStatement]*FunctionType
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

// CheckedLocalFunction returns the signature the checker gave a function
// declared inside a body, and nil for any other declaration: a function of
// the package is read by its name, and a template has no signature of its
// own.
func (e *TypeEnvironment) CheckedLocalFunction(stmt *ast.FunctionStatement) *FunctionType {
	if info := e.borrowMetadata(); info != nil {
		return info.localFunctions[stmt]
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
// An unannotated binding takes the annotation that spells its checked type,
// for every type that has a spelling (declarationAnnotation). A backend
// declares a local from its annotation and has no other source for the
// type: without one the C backend declares `i32` (docs/spec/90-backend.md
// section 6a), which the C compiler refuses for `s := "hello"` and narrows
// without a word for a wider scalar.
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
//
// A binding of a typed function literal stays unannotated too: the backend
// reads the signature the literal states (codegen/callable_bindings.go).
func (tc *TypeChecker) LoweredDeclarationAnnotation(stmt *ast.VariableDeclaration) ast.Expression {
	if stmt.Type != nil || tc == nil {
		return stmt.Type
	}
	checked := tc.env.CheckedDeclarationType(stmt)
	switch t := checked.(type) {
	case *PrimitiveType:
		if t.Name == "int" {
			return nil
		}
		// A refinement constructor can share a builtin type's spelling. In
		// an annotation that spelling selects the builtin, so carry the
		// checked representation through lowering without reinterpreting
		// the name: the base, which the value is stored as
		// (StorageSpelling). The names were those of the sized scalars
		// alone, and a refinement under `uint`, `int`, `uptr` or `ptr`
		// kept its own: the binding was declared at the target's width,
		// and a wider base was cut.
		if carrier := normalizePrimitiveName(t.Name); carrier != t.Name || t.StorageSpelling() != t.String() {
			return &ast.Identifier{Token: stmt.Token, Value: carrier}
		}
	case *FunctionType:
		if literal, isLiteral := stmt.Value.(*ast.FunctionLiteral); isLiteral && (len(literal.Parameters) > 0 || literal.ReturnType != nil) {
			return nil
		}
	case *RecordType:
		// A call names the type of its result itself: the backend reads
		// the callee's declared return type.
		if _, isCall := stmt.Value.(*ast.InvocationExpression); isCall && t.Name == "" {
			return nil
		}
	}
	return declarationAnnotation(checked, stmt.Token)
}

// LoweredListLiteralShape spells the shape of a bare list literal that
// carries none, for the copy the lowering makes. A literal in an array or
// view context is the typed literal `[N]T{ ... }` or `[]T{ ... }`
// (docs/spec/10-syntax.md section 2c), and the checker stamps that shape
// on it (checkArrayLiteral). Two literals leave the checker without one:
//
//   - A literal that no context typed: `a := [x, y]`, and the literal as
//     the operand of `len` or of an index. The checker types it as a view
//     of its own storage, `[]T` with T the common type of the elements,
//     and the borrow checker has the binding borrow an unnamed array that
//     lives as long as the name does (borrowchecker.completeDirectBorrow).
//     That is the typed view literal `[]T{ x, y }`.
//   - A literal in a context whose element type the checker's stamp cannot
//     spell (typeExpressionFor stops at names): an instance of a generic
//     sum type, a member of the `c` library. The checked type is the
//     context's.
//
// A backend lowers a typed literal as its shape says, a view over an
// unnamed array of the frame or a value of the owned array
// (docs/spec/90-backend.md section 6a). Without the shape the C backend
// emitted the brace initializer of an owned array, wherever the literal
// stood: for a binding it had declared as a view, and in the middle of an
// expression.
//
// Whether a binding of a literal without a context should be a view, an
// owned `[N]T` or refused is not settled (section 2c). This spells what
// the checker has decided and decides nothing: the checked tree is
// untouched, so the literal's type there, and what a second check of the
// same tree makes of it, are as they were.
//
// nil means the literal keeps what it has: the checker recorded no array
// type for it, or the element type has no spelling (declarationAnnotation).
func (tc *TypeChecker) LoweredListLiteralShape(literal *ast.ArrayLiteral) ast.Expression {
	if literal == nil {
		return nil
	}
	if literal.Type != nil || tc == nil {
		return literal.Type
	}
	checked, isArray := tc.env.CheckedExpressionType(literal).(*ArrayType)
	if !isArray {
		return nil
	}
	return declarationAnnotation(checked, literal.Token)
}

// ListLiteralBorrow reports whether a list literal that carries no shape
// was typed by its context as a view or a span, and whether it is the
// span, which is writable. Such a literal is storage of its own that the
// view or span selects (docs/spec/10-syntax.md section 2c): every copy of
// the span selects the same elements, as the unnamed array a backend
// declares for it has them (docs/spec/90-backend.md section 6a). The
// interpreter asks so that it evaluates the literal to that, and not to an
// array it would copy where the span is passed. A literal the checker
// stamped says the same by its shape (checkArrayLiteral), and is not asked
// about here: this is for the context whose element type the stamp cannot
// spell, an instance of a generic sum type, a function type, a type
// parameter.
//
// The literal that no context typed is not reported. The checker types it
// as a view of its own storage too and keeps that type apart from every
// declared view type, which has no length (Length is -1) where the
// literal's type has the zero it was made with. Whether that literal is a
// view at all is not settled (section 2c), nothing can write its storage,
// and so a copy of its elements is the same value: the interpreter keeps
// evaluating it to the array.
func (tc *TypeChecker) ListLiteralBorrow(literal *ast.ArrayLiteral) (writable, borrowed bool) {
	if tc == nil || literal == nil {
		return false, false
	}
	checked, isArray := tc.env.CheckedExpressionType(literal).(*ArrayType)
	switch {
	case !isArray:
		return false, false
	case checked.IsSpan:
		return true, true
	case checked.IsSlice && checked.Length < 0:
		return false, true
	}
	return false, false
}

// declarationAnnotation spells the checked type of a binding as the type
// syntax the parser builds for an annotation. typeExpressionFor, which the
// array-literal and defer rewrites share, stops at names and arrays of
// names; a binding can hold more:
//
//   - `string`, and `Str[E]` for another encoding (docs/spec/70-strings.md);
//   - an instance of a generic sum type, as its application `Option[u8]`
//     (ArgumentSpelling), and a scrutinee narrowed to one variant inside a
//     match arm, as the sum type it still is;
//   - the library types (`c.Ptr`, docs/spec/92-ffi.md section 2.1;
//     `simd.U8x16`, docs/spec/93-simd.md) and `never`;
//   - a function value, as its function type `(u8) -> u8`;
//   - `()`, and an anonymous record shape as the shape `{ a: u8, b: u8 }`.
//     Unit has no storage and no representation is selected for the shape
//     (docs/spec/40-records.md section 4). A compilation that lowers for
//     the code generator refuses a binding of either while it checks types
//     (docs/spec/90-backend.md section 5b); the C backend's own guard
//     reads this annotation in a tree checked without that restriction
//     (section 6a);
//   - an array, view or span of any of these.
//
// An MMIO register handle has no type syntax (`arm64.` names instruction
// functions only). It is spelled as its representation, the `u64` address
// bits: width and access are erased after checking (codegen/mmio.go).
//
// nil means the type has no spelling, and the binding stays unannotated:
// an open record, a generic instance whose arguments have no name
// (typeAtom), a type variable.
func declarationAnnotation(t Type, tok token.Token) ast.Expression {
	name := func(value string) ast.Expression {
		return &ast.Identifier{Token: tok, Value: value}
	}
	switch t := t.(type) {
	case *StringType:
		if t.encoding() == "Utf8" {
			return name("string")
		}
		return &ast.IndexExpression{TypeForm: ast.IndexGenericType, Token: tok, Left: name("Str"), Index: name(t.encoding())}
	case *GenericType:
		if spelled, ok := ArgumentSpelling(t); ok {
			return spelled
		}
		return nil
	case *NarrowedADTVariantType:
		if len(t.TypeArgs) == 0 {
			return name(t.ADTName)
		}
		return declarationAnnotation(&GenericType{Name: t.ADTName, TypeArgs: t.TypeArgs}, tok)
	case *CType, *SimdType, *NeverType:
		return name(t.String())
	case *UnitType:
		return name("()")
	case *MmioRegisterType:
		return name("u64")
	case *FunctionType:
		signature := &ast.FunctionTypeExpression{Token: tok}
		for _, parameter := range t.Parameters {
			spelled := declarationAnnotation(parameter, tok)
			if spelled == nil {
				return nil
			}
			signature.Parameters = append(signature.Parameters, spelled)
		}
		if signature.Return = declarationAnnotation(t.ReturnType, tok); signature.Return == nil {
			return nil
		}
		return signature
	case *RecordType:
		if t.Name != "" {
			break
		}
		if t.Open {
			return nil
		}
		shape := &ast.RecordLiteral{Token: tok, EndToken: tok, Fields: make(map[string]ast.Expression, len(t.Fields))}
		for _, field := range t.orderedFieldNames() {
			spelled := declarationAnnotation(t.Fields[field], tok)
			if spelled == nil {
				return nil
			}
			shape.Fields[field] = spelled
			shape.FieldOrder = append(shape.FieldOrder, ast.RecordField{Token: tok, Name: field, Value: spelled})
		}
		return shape
	case *ArrayType:
		element := declarationAnnotation(t.ElementType, tok)
		if element == nil {
			return nil
		}
		var extent ast.Expression
		switch {
		case t.IsSlice:
			extent = name("")
		case t.IsSpan:
			extent = name("*")
		default:
			extent = &ast.IntegerLiteral{Token: tok, Value: t.Length}
		}
		return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Align: t.Align, Token: tok, Left: element, Index: extent}
	}
	return typeExpressionFor(t, tok)
}

// ContainsBorrowStorage examines storage, including instantiated ADT payloads.
// Type arguments alone are not storage: phantom parameters remain borrow-free.
// GADT variants are considered conservatively, even when an index equation
// might make a variant unreachable.
//
// Which argument a payload stores is read off its variant's result
// (payload_arguments.go, docs/spec/30-adts-patterns.md section 9.4): with
// `Swap: A => One[B, A]` the payload of One[u32, []u8] is the view, the
// second argument, although the declaration never writes its second
// parameter. Paired with the parameter of its own place alone, that
// argument was no storage, and a function returned the instance with a view
// of its own local in it.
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
					if !visit(arg, context) {
						continue
					}
					if payload(name, def, &def.TypeParams[i]) {
						return true
					}
					// A variant whose result names a parameter at this
					// place gives that parameter this argument: the borrow
					// is stored where the declaration stores the parameter.
					for _, variant := range def.Variants {
						if variant.ResultName != "" && variant.ResultName != def.Name {
							continue
						}
						for parameter, place := range ResultArgumentPlaces(def.TypeParams, variant.ResultIndices) {
							if place == i && parameter != i && payload(name, def, &def.TypeParams[parameter]) {
								return true
							}
						}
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
				// The payload is walked under the arguments in the order
				// its variant's result names the parameters
				// (payload_arguments.go): the view in One[u32, []u8], with
				// `Swap: A => One[B, A]`, is a path of the value.
				bound := next
				if next != nil && len(args) == len(def.TypeParams) && (variant.ResultName == "" || variant.ResultName == def.Name) {
					if places := ResultArgumentPlaces(def.TypeParams, variant.ResultIndices); places != nil {
						moved := make([]Type, len(args))
						for parameter, place := range places {
							moved[parameter] = args[place]
						}
						bound = &borrowPathBindings{names: def.TypeParams, arguments: moved, outer: bindings, expansion: expansion}
					}
				}
				parts = append(parts, "$"+variant.Name)
				ok := visit(payload, bound, &frame)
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
