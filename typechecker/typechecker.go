package typechecker

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/semir"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/source"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/token"
)

// Type represents a type in the Oak type system
type Type interface {
	String() string
	Equals(other Type) bool
}

// PrimitiveType represents primitive integer types
type PrimitiveType struct {
	Name string // "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "u128", "int", "uint", "ptr", "uptr"
	// Refinement names the refinement type this value carries
	// (typechecker/refinements.go): `Small: type = u16 where value < 256`
	// gives PrimitiveType{Name: "u16", Refinement: "Small"}. A refined
	// value flows to its base freely; a base value becomes refined only
	// through the checked construction `Small(v)`. Empty for plain values.
	Refinement string
}

func (t *PrimitiveType) String() string {
	if t.Refinement != "" {
		return t.Refinement
	}
	return t.Name
}

// StorageSpelling is the name that spells the type for a stage that reads
// the spelling back as a type: a backend that declares storage from an
// annotation the lowering wrote, or from the type the checker recorded
// for an expression.
//
// A value of a refinement is spelled by the refinement's name, which that
// stage finds among the program's declarations. A program may declare a
// refinement under a name the resolver gives a meaning without a
// declaration (BuiltinTypeName): `uint: type = u64 where value > 5`. A
// call of the name constructs the refinement (docs/spec/20-types.md
// section 12), and where a type is written the name is the builtin's, for
// the checker and for every stage that reads a type. So such a value is
// not spelled by its refinement's name, which would be read as the
// builtin: it is spelled by its base, the type it is stored as. Spelled
// `uint`, an inferred local of the refinement above was declared 32 bits
// wide, every build cut the value it held, and `oak prove` decided a
// theorem the built program contradicts.
//
// It is the one place that says which of the two names a spelling
// carries. The checker asks it where it writes an annotation for the
// lowering (typeExpressionFor, LoweredDeclarationAnnotation), and the C
// backend where it spells a recorded type (codegen.checkedTypeExpression).
func (t *PrimitiveType) StorageSpelling() string {
	if t.Refinement != "" && !namesWithoutDeclaration[t.Refinement] {
		return t.Refinement
	}
	return t.Name
}

// normalizePrimitiveName folds the surface aliases onto their carriers so
// alias and carrier are one type: byte = u8, rune = u32 (70-strings §9).
func normalizePrimitiveName(name string) string {
	switch name {
	case "byte":
		return "u8"
	case "rune":
		return "u32"
	default:
		return name
	}
}

func (t *PrimitiveType) Equals(other Type) bool {
	if otherPrim, ok := other.(*PrimitiveType); ok {
		return normalizePrimitiveName(t.Name) == normalizePrimitiveName(otherPrim.Name) &&
			t.Refinement == otherPrim.Refinement
	}
	return false
}

// isArrayTypeSyntax reports whether an IndexExpression is array-type syntax
// ([N]T, []T, [*]T) rather than a generic type application.
func isArrayTypeSyntax(expr ast.Expression) bool {
	indexExpr, ok := expr.(*ast.IndexExpression)
	if !ok {
		return false
	}
	switch index := indexExpr.Index.(type) {
	case *ast.IntegerLiteral:
		return true
	case *ast.Identifier:
		return index.Value == "*" || index.Value == ""
	}
	return false
}

// StringType represents an encoded string type (docs/spec/70-strings.md):
// `string` is Str[Utf8]. Encoding tags are phantom — they distinguish static
// identity while every Str[E] shares one representation — so Equals compares
// encodings and nothing else.
type StringType struct {
	// Encoding is the phantom encoding tag; empty means Utf8, so the
	// canonical `string` type is the zero value.
	Encoding string
}

// encoding returns the normalized phantom tag.
func (t *StringType) encoding() string {
	if t.Encoding == "" {
		return "Utf8"
	}
	return t.Encoding
}

func (t *StringType) String() string {
	if t.encoding() == "Utf8" {
		return "string"
	}
	return "Str[" + t.encoding() + "]"
}

func (t *StringType) Equals(other Type) bool {
	otherString, ok := other.(*StringType)
	return ok && t.encoding() == otherString.encoding()
}

// stringEncodings are the phantom encoding tags of docs/spec/70-strings.md.
var stringEncodings = map[string]bool{
	"Utf8": true, "Utf16": true, "Utf32": true, "Ascii": true,
}

// parseStrEncodingType resolves Str[E] type applications to the
// corresponding phantom-encoded string type; nil when expr is not one.
func (tc *TypeChecker) parseStrEncodingType(indexExpr *ast.IndexExpression) Type {
	base, ok := indexExpr.Left.(*ast.Identifier)
	if !ok || base.Value != "Str" {
		return nil
	}
	arg, ok := indexExpr.Index.(*ast.Identifier)
	if !ok || !stringEncodings[arg.Value] {
		tc.addError(indexExpr, "Str[...] requires an encoding tag (Utf8, Utf16, Utf32, Ascii)")
		// Recover as the canonical encoding so one bad tag does not cascade.
		return &StringType{}
	}
	return &StringType{Encoding: arg.Value}
}

// BoolType represents the boolean type
type BoolType struct{}

func (t *BoolType) String() string {
	return "Bool"
}

func (t *BoolType) Equals(other Type) bool {
	_, ok := other.(*BoolType)
	return ok
}

// UnitType represents the unit type ()
type UnitType struct{}

func (t *UnitType) String() string {
	return "()"
}

func (t *UnitType) Equals(other Type) bool {
	// Unit equals itself
	if _, ok := other.(*UnitType); ok {
		return true
	}
	// Unit equals empty record {}
	if otherRecord, ok := other.(*RecordType); ok {
		return len(otherRecord.Fields) == 0 && !(otherRecord.Struct && otherRecord.Name != "")
	}
	return false
}

// NeverType represents the uninhabited bottom type
// Used for non-returning functions and unreachable code
type NeverType struct{}

func (t *NeverType) String() string {
	return "never"
}

func (t *NeverType) Equals(other Type) bool {
	_, ok := other.(*NeverType)
	return ok
}

// AnyType represents the top type
// Can hold any safe Oak value, but requires explicit annotation
type AnyType struct{}

func (t *AnyType) String() string {
	return "any"
}

func (t *AnyType) Equals(other Type) bool {
	_, ok := other.(*AnyType)
	return ok
}

// ADTType represents an ADT type
type ADTType struct {
	Name string
}

func (t *ADTType) String() string {
	return t.Name
}

func (t *ADTType) Equals(other Type) bool {
	if otherADT, ok := other.(*ADTType); ok {
		return t.Name == otherADT.Name
	}
	// Make equality symmetric with NarrowedADTVariantType
	// A narrowed variant is compatible with its parent ADT type
	if narrowed, ok := other.(*NarrowedADTVariantType); ok {
		return t.Name == narrowed.ADTName
	}
	return false
}

// NarrowedADTVariantType represents a narrowed ADT variant type
// Used for type narrowing in pattern matching (TypeScript-style)
type NarrowedADTVariantType struct {
	ADTName     string
	VariantName string
	TypeArgs    []Type
}

func (t *NarrowedADTVariantType) String() string {
	parent := (&GenericType{Name: t.ADTName, TypeArgs: t.TypeArgs}).String()
	return fmt.Sprintf("%s::%s", parent, t.VariantName)
}

func (t *NarrowedADTVariantType) Equals(other Type) bool {
	if otherNarrowed, ok := other.(*NarrowedADTVariantType); ok {
		return t.ADTName == otherNarrowed.ADTName &&
			t.VariantName == otherNarrowed.VariantName &&
			typeListsEqual(t.TypeArgs, otherNarrowed.TypeArgs)
	}
	if otherADT, ok := other.(*ADTType); ok {
		return t.ADTName == otherADT.Name && len(t.TypeArgs) == 0
	}
	if otherGeneric, ok := other.(*GenericType); ok {
		return t.ADTName == otherGeneric.Name && typeListsEqual(t.TypeArgs, otherGeneric.TypeArgs)
	}
	return false
}

// RecordType represents a record/struct type
type RecordType struct {
	Fields map[string]Type // field name -> type
	// Name is the nominal identity of a declared record type
	// (Point: type = struct { ... }); empty for anonymous shapes.
	// Identity for Equals stays structural; Name exists so the backend can
	// emit the declared struct.
	Name string
	// Order preserves declaration order (Oak.SemanticRecord), which is
	// layout-significant for struct representation (docs/spec/40-records.md).
	Order []string
	// Struct marks a representation-committed declaration (the struct
	// keyword). Named STRUCTS are nominal islands (phantom types depend on
	// it); named semantic records remain structural shapes any struct with
	// those fields satisfies, whatever its field order.
	Struct bool
	// Open marks { r | ... }; Row is diagnostic metadata only.
	Open bool
	Row  string
}

// DisplayName is the nominal name when declared, else the structural shape.
func (t *RecordType) DisplayName() string {
	if t.Name != "" {
		return t.Name
	}
	return t.String()
}

// orderedFieldNames returns the declaration order when known, else the
// field names sorted (deterministic diagnostics for anonymous shapes).
func (t *RecordType) orderedFieldNames() []string {
	if len(t.Order) == len(t.Fields) {
		return t.Order
	}
	names := make([]string, 0, len(t.Fields))
	for name := range t.Fields {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

func (t *RecordType) String() string {
	// A nominal struct IS its name — printing the shape for Idx[Thread]
	// vs Idx[Timer] would show two identical shapes in a mismatch.
	if t.Name != "" && t.Struct {
		return t.Name
	}
	// Canonical form: struct{ field1: Type1, field2: Type2, ... }, in
	// declaration order (sorted when unknown), so the text is the same on
	// every run: it appears in diagnostics and keys recursion guards.
	if len(t.Fields) == 0 {
		return "struct{}"
	}
	var out strings.Builder
	out.WriteString("struct{ ")
	for i, name := range t.orderedFieldNames() {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(name)
		out.WriteString(": ")
		if typ := t.Fields[name]; typ != nil {
			out.WriteString(typ.String())
		} else {
			out.WriteString("?")
		}
	}
	out.WriteString(" }")
	return out.String()
}

func (t *RecordType) Equals(other Type) bool {
	// A nominal zero-field struct retains its identity.
	if t.Struct && t.Name != "" && len(t.Fields) == 0 {
		otherRecord, ok := other.(*RecordType)
		return ok && otherRecord.Struct && otherRecord.Name == t.Name
	}
	// Empty semantic records are compatible with Unit.
	if len(t.Fields) == 0 {
		if _, ok := other.(*UnitType); ok {
			return true
		}
		if otherRecord, ok := other.(*RecordType); ok {
			// The nominal-empty boundary also applies with the struct on the right.
			return len(otherRecord.Fields) == 0 && !(otherRecord.Struct && otherRecord.Name != "")
		}
		return false
	}

	// Declared STRUCTS are nominal islands: two NAMED struct types are the
	// same type only by name — Idx[Thread] and Idx[Timer] share a shape
	// and are still distinct (phantom-typed indices depend on this).
	// Semantic record types ({ a, b: u8 }, named or not) stay structural:
	// they are shapes, satisfied by any record with those fields in any
	// order, including either ordered struct over them.
	if otherRecord, ok := other.(*RecordType); ok {
		if t.Open != otherRecord.Open {
			return false
		}
		if t.Name != "" && otherRecord.Name != "" && t.Struct && otherRecord.Struct {
			return t.Name == otherRecord.Name
		}
	}

	if otherRecord, ok := other.(*RecordType); ok {
		// If other is empty, we already checked above
		if len(otherRecord.Fields) == 0 {
			return false
		}
		if len(t.Fields) != len(otherRecord.Fields) {
			return false
		}
		for name, typ := range t.Fields {
			if otherTyp, ok := otherRecord.Fields[name]; !ok || !typ.Equals(otherTyp) {
				return false
			}
		}
		return true
	}

	// Empty record equals Unit, but non-empty records don't equal Unit
	if _, ok := other.(*UnitType); ok {
		return false
	}

	return false
}

// InterfaceType represents an interface type
type InterfaceType struct {
	Name    string
	Methods map[string]*FunctionType // method name -> function type
}

func (t *InterfaceType) String() string {
	return t.Name
}

func (t *InterfaceType) Equals(other Type) bool {
	if otherInterface, ok := other.(*InterfaceType); ok {
		return t.Name == otherInterface.Name
	}
	return false
}

// UnionType represents a union of types (A | B | C)
type UnionType struct {
	Types []Type // The types being unioned
}

func (t *UnionType) String() string {
	var out string
	for i, typ := range t.Types {
		if i > 0 {
			out += " | "
		}
		out += typ.String()
	}
	return out
}

func (t *UnionType) Equals(other Type) bool {
	if otherUnion, ok := other.(*UnionType); ok {
		if len(t.Types) != len(otherUnion.Types) {
			return false
		}
		// Check that all types are present (order doesn't matter for equality)
		// Use structural equality (Equals) instead of string-based comparison
		// to avoid non-determinism from map iteration in RecordType.String()
		used := make([]bool, len(otherUnion.Types))
		for _, typ := range t.Types {
			matched := false
			for j, otherTyp := range otherUnion.Types {
				if !used[j] && typ.Equals(otherTyp) {
					used[j] = true
					matched = true
					break
				}
			}
			if !matched {
				return false
			}
		}
		return true
	}
	return false
}

// IntersectionType represents an intersection of types (A & B & C)
type IntersectionType struct {
	Types []Type // The types being intersected
}

func (t *IntersectionType) String() string {
	var out string
	for i, typ := range t.Types {
		if i > 0 {
			out += " & "
		}
		out += typ.String()
	}
	return out
}

func (t *IntersectionType) Equals(other Type) bool {
	if otherIntersection, ok := other.(*IntersectionType); ok {
		if len(t.Types) != len(otherIntersection.Types) {
			return false
		}
		// Check that all types are present (order doesn't matter for equality)
		// Use structural equality (Equals) instead of string-based comparison
		// to avoid non-determinism from map iteration in RecordType.String()
		used := make([]bool, len(otherIntersection.Types))
		for _, typ := range t.Types {
			matched := false
			for j, otherTyp := range otherIntersection.Types {
				if !used[j] && typ.Equals(otherTyp) {
					used[j] = true
					matched = true
					break
				}
			}
			if !matched {
				return false
			}
		}
		return true
	}
	return false
}

// FieldAccessorType is the zero-storage callable denoted by .field.
type FieldAccessorType struct{ Field string }

func (t *FieldAccessorType) String() string { return "." + t.Field }
func (t *FieldAccessorType) Equals(other Type) bool {
	o, ok := other.(*FieldAccessorType)
	return ok && t.Field == o.Field
}

// FunctionType represents a function type
type FunctionType struct {
	Parameters []Type
	ReturnType Type
	// Variadic marks a Go-style trailing parameter: the last Parameters
	// entry is the []element view the body sees; calls supply at least
	// len(Parameters)-1 arguments and each trailing argument checks against
	// the element type.
	Variadic bool
}

func (t *FunctionType) String() string {
	var out string
	out += "fn("
	for i, param := range t.Parameters {
		if i > 0 {
			out += ", "
		}
		out += param.String()
	}
	out += fmt.Sprintf(") -> %s", t.ReturnType.String())
	return out
}

func (t *FunctionType) Equals(other Type) bool {
	if otherFunc, ok := other.(*FunctionType); ok {
		if t.Variadic != otherFunc.Variadic || len(t.Parameters) != len(otherFunc.Parameters) {
			return false
		}
		if !t.ReturnType.Equals(otherFunc.ReturnType) {
			return false
		}
		for i, param := range t.Parameters {
			if !param.Equals(otherFunc.Parameters[i]) {
				return false
			}
		}
		return true
	}
	return false
}

// TypeChecker performs type checking on AST nodes
type TypeChecker struct {
	hasWideSequenceBound bool
	returnPlaces         map[*TypeScheme]ast.Expression
	// indexDecisionHook, when set (tests), observes every extent decision
	// indexUnder makes: the live facts, the index, the container, its
	// type, and the verdict — what typechecker/extents_refinement_test.go
	// renders against Oak.ExtentsRefinement's examples.
	indexDecisionHook func(facts []extentFact, indexExpr ast.Expression, name string, arr *ArrayType, proven bool)
	// Module-system facts (typechecker/modules.go): opaque types by internal
	// name and the loaded package paths.
	opaqueTypes map[string]string
	// typeOwners maps each declared type to its declaring package, like
	// globalOwners for functions and values.
	typeOwners map[string]string
	// operatorBindings maps "TypeName SYM" to the function an operator
	// declaration bound (docs/spec/10-syntax.md section 14), and
	// operatorCalls records, position-keyed by the operator token, the
	// callee of every infix expression that resolved through a binding,
	// and operatorCallBindings what that call is a call of, as the call
	// written by the program would be bound: the function of the package,
	// or the function's own call.
	operatorBindings map[string]string
	operatorLaws     []OperatorLaw
	lawLowerings     []LawLowering
	// lawGate is the compiler's law-soundness gate (docs/spec/10-syntax.md
	// section 14a): when set, `order bounded` consumes a declared law only
	// when lawVerdicts proves it for the exact operator semantics. Without
	// the gate a type checker used on its own keeps the declaration-only
	// behavior; the compiler always sets it.
	lawGate       bool
	lawFailClosed bool // the verified profile: an unproved law is an error
	lawVerdicts   map[LawKey]LawVerdict
	// kernels names the program's kernel declarations (docs/spec/56-kernels.md);
	// test_launch (110-testing.md, "Launch targets") takes one.
	kernels map[string]bool
	// dispatchRealizations names the functions a dispatch clause selects
	// (docs/spec/93-simd.md section 6): reached only through their
	// dispatched function, never called directly.
	dispatchRealizations map[string]bool
	// orderScopes is the stack of enclosing `order` blocks' orders
	// (docs/spec/55-parallelism.md section 4): the innermost decides what
	// reduce.reduce inside it names.
	orderScopes []string
	// bufferRecordInitializer is the record literal a declaration of a
	// record holding a Buffer field is being initialized from: the one
	// position such a literal may stand in (docs/spec/92-ffi.md section
	// 2.8.6), so the record has exactly one live name.
	bufferRecordInitializer ast.Expression
	// reinterpretFactors maps a view_as/span_as call (position-keyed) to
	// the scalars per record its source holds.
	reinterpretFactors map[tokenKey]Reinterpretation
	// packedBorrows are the borrows of owned arrays inside packed records
	// (position-keyed), for the layout model to decide (packed_borrows.go).
	packedBorrows map[tokenKey][]PackedBorrow
	// custodyInitializer is the custody transition call currently checked
	// as a Buffer declaration's initializer, the one position such a call
	// may stand in (docs/spec/92-ffi.md section 2.8.5).
	custodyInitializer   ast.Expression
	operatorCalls        map[tokenKey]string
	operatorCallBindings map[tokenKey]ast.CallBinding
	// packageRenames is what an unqualified name means in each loaded
	// package where elaboration renamed it, and rootPackage the path of the
	// root package, for uniform call syntax (SetPackageRenames).
	packageRenames map[string]map[string]string
	rootPackage    string
	// packageExports is every loaded package's member table, for uniform
	// call syntax (docs/spec/10-syntax.md section 13).
	packageExports          map[string]modules.Exports
	packagePaths            map[string]bool
	sealedOpaque            map[string]map[string]bool
	abstractTypes           map[string]string
	adtPayloadTypes         map[string]map[string]Type
	monomorphicTransactions [][]Substitution
	diagnostics             *diagnostic.DiagnosticCollector
	env                     *TypeEnvironment
	adtTypes                map[string]*object.ADTType // ADT type definitions
	// recordDecls keeps each declared record's literal, for the layout
	// facts the checker reads without computing a layout: a declared
	// struct(align: N) and per-field align (borrowAlignment).
	recordDecls map[string]*ast.RecordLiteral
	// unresolvedTypeNames are the type-position identifiers the type
	// fallback read as undeclared sum types (unknown_types.go).
	unresolvedTypeNames []*ast.Identifier
	// typeArguments is what the check of type applications keeps: each
	// declared type's parameters and the sites already reported
	// (type_arguments.go).
	typeArguments typeArgumentState
	// inferredArguments is what the judgment of inferred types keeps: the
	// values already reported for a type parameter that nothing determines
	// (inferred_arguments.go).
	inferredArguments inferredArgumentState
	// typeMarkers are protocol states and facts a type position may name
	// without a type declaration (DeclareTypeMarkers).
	typeMarkers  map[string]bool
	deferResults int // temporaries binding deferred blocks' values (10-syntax section 4b)
	intSize      int // Width of int/uint: the target's data model (New: the host's)
	ptrSize      int // Width of ptr/uptr: the target's data model (New: the host's)
	// checkedExterns marks extern bindings already validated, so the
	// predeclare pass and the statement pass never double-report.
	checkedExterns map[*ast.FunctionStatement]bool
	// Monomorphization records (typechecker/mono.go): the concrete
	// generic-ADT instantiations the program uses and the instantiation
	// each variant expression / match scrutinee was checked against.
	adtInstantiations map[string]bool
	// loopDepth counts the while bodies enclosing the statement being
	// checked; a function body starts a fresh count.
	loopDepth          int
	variantResolutions map[tokenKey]string
	matchResolutions   map[tokenKey]string
	// variantDeclarations records the sum type declaration each constructor
	// was resolved to (recordVariantDeclaration), by position. It has an
	// entry where variantResolutions has none: a shorthand resolved without
	// an expected type, and a constructor of an instantiation that has no
	// symbol.
	variantDeclarations map[tokenKey]string
	// recordTemplates holds generic record declarations (Ring[T, N: u32]);
	// instantiations are cached by mangled name.
	recordTemplates map[string]*ast.ADTType
	// recordInstantiationArgs maps an instantiated record's mangled name to
	// its template and argument types, so a literal checked against an
	// instantiation, and the resource analyses, can recover the arguments
	// (typestate-indexed handles, docs/spec/112-protocols.md section 5a).
	recordInstantiationArgs  map[string]RecordInstantiation
	recordInstantiationCache map[string]*RecordType
	// recordsInstantiating are the record instances whose fields are being
	// resolved, by symbol. A field that names one of them holds a reference
	// to it by name (typechecker/mono.go recordInstanceReference).
	recordsInstantiating map[string]bool
	// forward holds the records that a declaration named before they were
	// declared (typechecker/forward_records.go).
	forward forwardRecords
	// sums holds the generic sum declarations and the payload types of
	// their instances (typechecker/sum_instances.go).
	sums sumInstances
	// indexed is what the checker keeps about the instances of indexed sum
	// types (indexed_instances.go).
	indexed indexedInstances
	// tagSchemas holds declared tag schemas (json: tag = { name: string }) —
	// the closed namespace field tags check against (typechecker/tags.go).
	tagSchemas map[string]*RecordType
	// globalIndexNames are the top-level scalar variables admitted as
	// index participants of extent facts (typechecker/extents.go
	// globalIndexBinding); a call to a program function kills their facts.
	globalIndexNames map[string]bool
	// arithmeticTypes records the fixed-width result type of each arithmetic
	// expression (position-keyed), so the backend emits the total helper.
	arithmeticTypes map[tokenKey]string
	// literalOnly answers which operands are built from literals alone
	// while a program or an expression is checked (literal_only.go).
	literalOnly LiteralOnly
	// refinements are the declared refinement types by name, and
	// refinementChecks the constructions by call position
	// (typechecker/refinements.go).
	refinements           map[string]*refinementInfo
	refinementTemplates   map[string][]string // generic refinement -> its specializations
	refinementTemplateSet *refinementTemplateSet
	refinementChecks      map[tokenKey]string
	refinementDischarged  map[tokenKey]bool
	// equalityTypes records, per `==`/`!=` operator position, the named
	// sum type or record the operands have, so the backend emits that
	// type's equality function (typechecker/equality.go).
	equalityTypes map[tokenKey]string
	// equalityArrays records, per `==`/`!=` operator position, the owned
	// array type the operands have, compared element by element
	// (typechecker/equality.go).
	equalityArrays map[tokenKey]*ArrayType
	// unsafeDepth counts the enclosing unsafe blocks; initializerUnderCheck
	// is the initializer expression of the declaration being checked. Both
	// gate the inbound buffer borrows of docs/spec/92-ffi.md section 2.7.
	unsafeDepth           int
	initializerUnderCheck ast.Expression
	// initializerDeclaredType is the parsed annotation of the declaration
	// being checked, and cFnAnnotationAllowed is set only while that
	// annotation is parsed for a local binding `c.fn_at` initializes inside
	// an unsafe block (docs/spec/92-ffi.md section 2.10).
	initializerDeclaredType Type
	cFnAnnotationAllowed    bool
	// targetConstants are the checked `c.const` bindings, by name and in
	// declaration order (typechecker/ffi_const.go, docs/spec/92-ffi.md
	// section 2.11).
	targetConstants     map[string]*TargetConstant
	targetConstantOrder []string
	// constantGlobals names the top-level bindings whose initializers are
	// compile-time constants, in declaration order, so later constant
	// initializers may read them (typechecker/globals.go).
	constantGlobals map[string]bool
	// extentIntegerGlobals is the small, independently checked subset of
	// never-mutated integer globals whose exact non-negative value the extent
	// checker may use. mutatedGlobals is collected before bodies are checked,
	// so a later function cannot retroactively invalidate an earlier proof.
	extentIntegerGlobals map[string]int64
	mutatedGlobals       map[string]bool
	// measured lists the measured constants (docs/spec/60-effects-allocation.md
	// section 10b) in declaration order.
	measured []MeasuredConstant
	// predeclaredGlobals names package-level bindings registered before any
	// body is checked, so functions may mention globals declared later in
	// the file; the defining declaration consumes its entry.
	predeclaredGlobals map[string]bool
	// nonConstantInitializers are the top-level bindings whose initializer
	// is no compile-time constant, in the order of the file (globals.go).
	nonConstantInitializers []nonConstantInitializer
	// untypedStaticBindings are the top-level bindings with a constant
	// initializer and no written type, in the order of the file
	// (StaticBindingsWithoutAType).
	untypedStaticBindings []*ast.VariableDeclaration
	// failed are the expressions that did not check, and failures their
	// number (failed.go).
	failed   map[ast.Node]bool
	failures int
	// checking is the innermost statement or expression being checked,
	// where an error that has no node of its own is reported (placed.go).
	checking ast.Node
	// expressionTypes records the checked type of every expression by
	// position (the shift-width pattern), so a backend working on lowered
	// or rewritten nodes — whose pointers the pointer-keyed cache no longer
	// knows — can still spell a subexpression's type (codegen/sequence.go).
	expressionTypes map[tokenKey]Type
	// neverFlows records, by position, the type each expression of type
	// never was expected at where that is another type: what its position
	// holds, which a lane cannot read off the expression (never_flow.go).
	neverFlows map[tokenKey]Type
	// intDefaults holds the literals the checker last gave the type int
	// because no context types them, and that int does not hold, until
	// they are reported; intDefaultsReported the places already reported
	// (typechecker/int_default.go).
	intDefaults         map[tokenKey]intDefault
	intDefaultsReported map[intDefaultPlace]bool
	nextReturnKey       int
	// watchedExpected records what each watched expression node was checked
	// against (typechecker/expected_types.go); nil unless a rewrite of the
	// program asked.
	watchedExpected map[ast.Expression][]Type
	// shiftWidths records the operand width of each shift expression
	// (position-keyed), consumed by the backend's checked-shift emission.
	shiftWidths map[tokenKey]int
	// Generic function templates and their monomorphized instantiations
	// (typechecker/genericfn.go).
	globalEnv *TypeEnvironment
	// globalOwners maps each package-level declaration to the package that
	// declares it ("" for the root), so the no-shadowing rule is checked
	// against the declaring package's scope (docs/spec/83-modules.md section 7).
	globalOwners map[string]string
	// templateBarriers holds, per package-level function, the barriers that
	// fix a generic function's own type parameters (resolveTemplateBarriers).
	templateBarriers map[string]GeneralizationBarrier
	// externFunctions names the extern bindings (docs/spec/92-ffi.md section 2.3),
	// whose calls may carry boundary spans (section 2.5), and
	// externBindings holds the binding each declares: a name is an extern
	// binding where that binding is the one in scope (externInScope).
	externFunctions        map[string]bool
	externBindings         map[*TypeScheme]bool
	layoutQueries          map[tokenKey]LayoutQuery
	checkingSpecialization bool
	instantiationDepth     int
	// changedByFunctions are the locals that a function declared in the
	// body being checked, or a literal there, captures and assigns
	// (narrowing.go). It is emptied where a function of the package
	// begins.
	changedByFunctions map[string]bool
	// endedNarrowings are the names that the arms being checked matched
	// and do not narrow, innermost last, and widenedBindings the
	// bindings of the function being checked that took a narrowing with
	// their value and lost it: what a match refused as not exhaustive
	// is told about them (narrowing.go).
	endedNarrowings []endedNarrowing
	widenedBindings map[string]endedNarrowing
	// callable is the function whose body is being checked, with the
	// result its declaration gave it: what a `try` in the body leaves it
	// with (propagation.go).
	callable callable
	// instanceBodies counts the functions being checked that are
	// instances of a generic function: the copies this checker makes,
	// and the ones a validating checker is handed by name
	// (AdoptSpecializationNames). An arm of a match in one may be the
	// arm of another instance (ruled_out_arms.go).
	instanceBodies int
	// excludedArm counts the bodies of arms of variants the instance
	// being checked excludes, while they are read for the errors every
	// instance reports (ruled_out_arms.go). The result equation of a
	// constructor belongs to the instance that has the variant, so a
	// constructor is not refused here for not inhabiting this instance.
	excludedArm   int
	extentFacts   []extentFact
	provenIndices map[tokenKey]bool
	// auditElision keeps every proven access checked (SetElisionAudit).
	auditElision bool
	// declaredFunctions are the bindings that declared functions make: the
	// functions of the package, the name a function has in its own body,
	// and the names of functions declared inside bodies. Reading one is no
	// capture (typechecker/closures.go), and assigning to one is no store
	// for the compiled lanes (typechecker.go).
	declaredFunctions map[*TypeScheme]bool
	// localTemplates are the generic functions declared inside bodies, by
	// the scope that declares each and its name there
	// (typechecker/genericfn.go, templateInScope).
	localTemplates map[*TypeEnvironment]map[string]*ast.FunctionStatement
	// localTemplateDecls is, for each generic function declared inside a
	// body, the template the checker knows it as: the declaration under a
	// name of its own (ast.LocalTemplateName), so that its instances are
	// its own and not its name's. localTemplateScopes is the scope each
	// was declared in, by that template.
	localTemplateDecls  map[*ast.FunctionStatement]*ast.FunctionStatement
	localTemplateScopes map[*ast.FunctionStatement]*TypeEnvironment
	// What the checker keeps about a template declared inside a body
	// beside its scope (typechecker/local_instances.go), by that template:
	// its place in the order the declarations are met, its declaration in
	// the body, the bindings of the bodies around it that it reads, as
	// they stood where it is declared, and whether its instances are
	// functions of the body for that.
	localTemplateOrder      map[*ast.FunctionStatement]int
	localTemplateStatements map[*ast.FunctionStatement]*ast.FunctionStatement
	localTemplateReads      map[*ast.FunctionStatement]map[string]*TypeScheme
	boundTemplates          map[*ast.FunctionStatement]bool
	// localTemplateCallees holds, by the same template, the generic
	// functions with a constraint that it names among those declared
	// inside bodies, itself included: each is called by its name, which
	// the scope of an instance holds (instanceScope).
	localTemplateCallees map[*ast.FunctionStatement]map[string]*ast.FunctionStatement
	// localInstances are the instances that are functions of a body, by
	// the declaration of their template, until the program is checked and
	// they are placed after it; boundInstanceScopes is the scope each was
	// checked in, by its name.
	localInstances      map[*ast.FunctionStatement][]*ast.FunctionStatement
	boundInstanceScopes map[string]*TypeEnvironment
	// declarationOnlyBodies counts the declaration-time checks of
	// package-level constrained generic functions. Such a function is a
	// template that leaves the program for its specializations, and a
	// specialization carries no declaration of a body (genericfn.go), so a
	// local instance made by that check has no declaration to be placed
	// after (local_instances.go).
	declarationOnlyBodies int
	// templateNames holds every name a template of the unit was declared
	// with, in the package or in a body.
	templateNames map[string]bool
	// specializationScope is the scope the template being specialized was
	// declared in, while its instance is checked, and nil for a template
	// of the package: the names of templates in an instance's body are
	// read there (templateInScope).
	specializationScope *TypeEnvironment
	// specializationOrder is that template's place in the order the
	// declarations inside bodies are met: a template declared after it is
	// not in scope in its instance.
	specializationOrder int
	// valueConflict is set while the name of a generic function is typed
	// as a value: a type parameter two positions bind to two types is
	// written here and not reported as an argument's
	// (typechecker/genericfn.go, bindingConflict).
	valueConflict *string
	// calleeName is the name in callee position of the call being checked,
	// while that name is typed.
	calleeName *ast.Identifier
	// selfSignature is the signature bound for recursion in the body of the
	// package function being checked (checkFunctionStatement); nil in a
	// method's body and outside a body. A call whose callee resolves to it
	// is that function's own call (ast.CallSelf).
	selfSignature *TypeScheme
	// indexProofs retains the checked proposition behind a proven index.
	// Native lowering may refer to its opaque ID, but cannot manufacture
	// authority by merely setting provenIndices.
	indexProofs map[tokenKey]IndexProof
	// indexStandings tracks, per position, whether every element access
	// checked there was proven: one position can hold several accesses
	// (typechecker/extents.go indexStanding).
	indexStandings map[tokenKey]indexStanding
	// scalarGlobalDeclarations and scalarGlobalWrites retain the checked
	// declaration-region and direct-write authority consumed by the first
	// MemorySSA native-lowering slice (scalar_global_writes.go).
	scalarGlobalDeclarations map[string]*scalarGlobalDeclaration
	scalarGlobalWrites       map[tokenKey]ScalarGlobalWriteProof
	asmBackedFunctions       map[string]bool
	functionTemplates        map[string]*ast.FunctionStatement
	functionInstantiations   map[string]*ast.FunctionStatement
	// calledBinders are the binders of function type the checker has given
	// an internal name and whose scope is still to be renamed, and
	// statementInBlock the statement of a block that is being read
	// (called_binders.go).
	calledBinders    []calledBinder
	statementInBlock ast.Statement
	// All emitted type and function specializations share the symbol table.
	specializationNames        map[string]Instantiation
	specializationReserved     map[string]bool
	functionInstantiationOrder []string
	// genericLiterals holds, for each function literal of a generic
	// function (of a specialization, and of a constrained template as it
	// is checked at its declaration), what the function declares with a
	// type parameter: a capture of one of those has no storage
	// (genericfn.go, reportGenericCapture).
	genericLiterals map[*ast.FunctionLiteral]*genericCaptures
	// rowFunctionTemplates marks source functions whose extensible-record
	// parameters are representation-polymorphic. They share the ordinary
	// function monomorphizer after rowfn.go replaces each open parameter
	// with a private synthetic type parameter.
	rowFunctionTemplates            map[string]bool
	functionTemplateRowRequirements map[string]map[string]*RecordType
	// valueTypes serves the value-type judgment (value_types.go).
	valueTypes valueTypeState
	// monomorphicStaged is the number of bindings staged in the open
	// transactions together (binder_state.go).
	monomorphicStaged int
	// conjunctions are the derivations of the facts of conjunctions that
	// are kept for the conjunction around each (conjunctions.go).
	conjunctions keptConjunctions
	// receiver is the receiver of the uniform call being checked as the
	// call it was rewritten into, with its type (receiver.go).
	receiver checkedReceiver
	// methodLowering serves the judgment of the methods no compiled lane
	// lowers (method_lowering.go).
	methodLowering methodLoweringState
	// typeNames serves the judgment of a name of one kind where the other
	// is required, and holds the types that bodies declare (type_names.go).
	typeNames typeNameState
}

// Env returns the type environment (for use by borrow checker)
func (tc *TypeChecker) Env() *TypeEnvironment {
	return tc.env
}

// TypeEnvironment stores type information for variables
// In HM-style inference, we store TypeSchemes (polymorphic types) for let-bound variables
type TypeEnvironment struct {
	store      map[string]*TypeScheme // Store schemes, not monomorphic types
	outer      *TypeEnvironment
	borrowInfo *borrowTypeInfo
	// names is the record of the bindings made in the scopes of one
	// checker, and found what a long walk from this scope found for a
	// name (scopes.go).
	names *bindingCounts
	found map[string]foundAbove
}

func NewTypeEnvironment() *TypeEnvironment {
	return &TypeEnvironment{
		store: make(map[string]*TypeScheme),
		outer: nil,
		names: &bindingCounts{},
	}
}

func NewEnclosedTypeEnvironment(outer *TypeEnvironment) *TypeEnvironment {
	if outer == nil {
		return NewTypeEnvironment()
	}
	return &TypeEnvironment{
		store: make(map[string]*TypeScheme),
		outer: outer,
		// What the checker records for the borrow checker is one record for
		// the whole chain, set on the root before any scope is opened. Each
		// scope holds it, so finding it is not a walk to the root: every
		// expression checked asks for it (checkExpressionContext), and a
		// body whose early returns nest 20,000 scopes spent a quarter of
		// its check on that walk.
		borrowInfo: outer.borrowInfo,
		// The scopes of one chain share the record of their bindings.
		names: outer.names,
	}
}

// Get retrieves a type scheme from the environment: the binding of the
// nearest scope that has one. The scopes are walked in a loop, and one
// that binds nothing is passed without a lookup: the early returns of a
// body nest a scope for each (docs/spec/10-syntax.md section 2e), most of
// them empty, and every name read walks them. A walk that passes more
// than farScope scopes leaves what it found in the scope it started from
// and in one on its way, and a walk that reaches such a scope ends there
// (scopes.go).
func (e *TypeEnvironment) Get(name string) (*TypeScheme, bool) {
	steps := 0
	var near *TypeEnvironment
	for env := e; env != nil; env = env.outer {
		if steps == nearScope {
			near = env
		}
		if len(env.store) != 0 {
			if scheme, ok := env.store[name]; ok {
				e.keepFound(near, name, scheme, true, steps)
				return scheme, true
			}
		}
		if env.found != nil {
			if kept, ok := env.found[name]; ok && kept.made == env.names.made[name] {
				e.keepFound(near, name, kept.scheme, kept.bound, steps)
				return kept.scheme, kept.bound
			}
		}
		steps++
	}
	e.keepFound(near, name, nil, false, steps)
	return nil, false
}

// GetType retrieves a type (for backward compatibility during migration)
// This instantiates the scheme if it exists
func (e *TypeEnvironment) GetType(name string) (Type, bool) {
	scheme, ok := e.Get(name)
	if !ok {
		return nil, false
	}
	// For now, return the underlying type (will be improved with proper instantiation)
	if scheme == nil {
		return nil, false
	}
	return scheme.Type, true
}

// Names lists every name the environment and its enclosing environments
// bind, sorted, for tooling (the language server's completion).
func (e *TypeEnvironment) Names() []string {
	seen := map[string]bool{}
	for env := e; env != nil; env = env.outer {
		for name := range env.store {
			seen[name] = true
		}
	}
	names := make([]string, 0, len(seen))
	for name := range seen {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// Set stores a type scheme in the environment. It is the one place a
// binding is made, in whichever scope: what a walk found for the name is
// found again from here on (scopes.go).
func (e *TypeEnvironment) Set(name string, scheme *TypeScheme) {
	e.store[name] = scheme
	e.names.bound(name)
}

// SetType stores a monomorphic type as a scheme (for backward compatibility)
func (e *TypeEnvironment) SetType(name string, typ Type) {
	// Convert monomorphic type to a scheme with no quantified variables
	e.Set(name, &TypeScheme{
		TypeVars:    []string{},
		Constraints: []Constraint{},
		Type:        typ,
	})
}

// New returns a checker for the host target's data model, the one a build
// that names no target uses (docs/spec/90-backend.md §2a): a checker made
// without sizes gives the machine-sized types the widths a build gives them.
func New(env *object.Environment) *TypeChecker {
	intBits, ptrBits := target.Host().DataModel()
	return NewWithPlatformSizes(env, intBits, ptrBits)
}

func NewWithPlatformSizes(env *object.Environment, intSize, ptrSize int) *TypeChecker {
	tc := &TypeChecker{
		diagnostics:     diagnostic.NewDiagnosticCollector(),
		env:             NewTypeEnvironment(),
		adtTypes:        env.GetAllADTTypes(),
		adtPayloadTypes: make(map[string]map[string]Type),
		intSize:         intSize,
		ptrSize:         ptrSize,
		checkedExterns:  make(map[*ast.FunctionStatement]bool),
	}
	// Add builtin type aliases
	tc.env.borrowInfo = &borrowTypeInfo{
		payloads:       tc.adtPayloadTypes,
		adts:           tc.adtTypes,
		expressions:    make(map[ast.Expression]Type),
		declarations:   make(map[*ast.VariableDeclaration]Type),
		declaredRecord: tc.forwardRecord,
	}
	tc.addBuiltinTypeAliases()
	return tc
}

// SetIntSize sets the platform size for int/uint types
func (tc *TypeChecker) SetIntSize(size int) {
	if size == 32 || size == 64 {
		tc.intSize = size
	}
}

// GetIntSize returns the platform size for int/uint types
func (tc *TypeChecker) GetIntSize() int {
	return tc.intSize
}

// SetPtrSize sets the platform size for ptr/uptr types
func (tc *TypeChecker) SetPtrSize(size int) {
	if size == 32 || size == 64 {
		tc.ptrSize = size
	}
}

// GetPtrSize returns the platform size for ptr/uptr types
func (tc *TypeChecker) GetPtrSize() int {
	return tc.ptrSize
}

// addBuiltinTypeAliases adds builtin type aliases to the type environment
func (tc *TypeChecker) addBuiltinTypeAliases() {
	// byte is an alias for u8
	tc.env.SetTypeName("byte", &PrimitiveType{Name: "u8"})
}

// Errors returns errors as strings for backward compatibility
func (tc *TypeChecker) Errors() []string {
	errors := []string{}
	for _, d := range tc.diagnostics.Errors() {
		errors = append(errors, d.Message)
	}
	return errors
}

// Diagnostics returns all diagnostics
func (tc *TypeChecker) Diagnostics() []*diagnostic.Diagnostic {
	return tc.diagnostics.Diagnostics()
}

// A checking transaction only needs to know whether it added an error.
// Keep the starting position in the append-only diagnostics list so older
// diagnostics, including earlier errors in the same file, cost nothing here.
func (tc *TypeChecker) hasErrorsSince(start int) bool {
	for _, d := range tc.Diagnostics()[start:] {
		if d.Severity == diagnostic.SeverityError {
			return true
		}
	}
	return false
}

// AddDiagnostic adds a diagnostic to the typechecker
func (tc *TypeChecker) AddDiagnostic(d *diagnostic.Diagnostic) {
	tc.diagnostics.AddDiagnostic(d)
}

func (tc *TypeChecker) ClearErrors() {
	tc.diagnostics.Clear()
}

// addError creates and adds a diagnostic error at node, or where the
// checker is when the check has no node of its own (placed.go).
func (tc *TypeChecker) addError(node ast.Node, format string, args ...interface{}) {
	message := fmt.Sprintf("[type error] "+format, tc.distinctSpellings(args)...)
	var d *diagnostic.Diagnostic
	if node = tc.placeOf(node); node != nil {
		d = diagnostic.NewDiagnosticFromNode(node, "typechecker", message)
	} else {
		// Nothing is being checked: an error about the program as a whole.
		d = diagnostic.NewDiagnostic(lsp.Range{}, "typechecker", message)
	}
	tc.explainRecordFlow(d, args)
	tc.diagnostics.AddDiagnostic(d)
}

// CheckProgram type checks a program
func typeParamsConstrained(params []*ast.TypeParameter) bool {
	for _, param := range params {
		if param != nil && param.Constraint != nil && !isConstParameter(param) {
			return true
		}
	}
	return false
}

// constParameterKinds are the integer kinds a const parameter may declare
// (docs/spec/20-types.md section 11.0): `N: u32` is a value parameter, not
// an interface constraint.
var constParameterKinds = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
	"int": true, "uint": true, "ptr": true, "uptr": true, "byte": true, "rune": true,
}

// ConstParameterKind reports whether name, written after the colon of a
// type parameter, is the integer kind of a value parameter
// (docs/spec/20-types.md section 11.0). The checker asks these names before
// the requirements a program declares (isConstParameter), so the name
// there is the builtin kind whatever the program declares under it; any
// other name after the colon is a requirement, an interface or a record
// shape of the program. The pass that renames a package's names asks
// here, so that a package reads `[N: u8]` as one file does
// (compiler/unqualified.go).
func ConstParameterKind(name string) bool {
	return constParameterKinds[name]
}

// isConstParameter reports whether a type parameter declares an integer
// kind and so ranges over integer constants.
func isConstParameter(param *ast.TypeParameter) bool {
	if param == nil || param.Constraint == nil {
		return false
	}
	kind, isIdent := param.Constraint.(*ast.Identifier)
	return isIdent && constParameterKinds[kind.Value]
}

// constParameterKind returns the declared integer kind of a const parameter.
func constParameterKind(param *ast.TypeParameter) string {
	if kind, isIdent := param.Constraint.(*ast.Identifier); isIdent {
		return kind.Value
	}
	return ""
}

func (tc *TypeChecker) CheckProgram(program *ast.Program) {
	stats.TypeChecks.Add(1)
	// What was kept about this tree is dropped with the check of it: a
	// later pass may hand the checker rewritten expressions.
	defer tc.literalOnly.Forget()
	if !tc.checkPackageCallableNames(program) {
		return
	}
	// Bounds facts may use an exact global only when no statement anywhere in
	// the program writes or addresses it. Collect that negative fact before
	// declaration order starts checking function bodies (globals.go).
	tc.mutatedGlobals = mutatedGlobalBindings(program)
	tc.checkScalableLocality(program)
	// Region parameters are erased first (typechecker/regions.go): every
	// later phase sees View[T, R] as []T and a region-only type parameter as
	// absent; the borrow checker reads the recorded structure.
	tc.eraseRegions(program)
	// Generic refinements are specialized next, for the same reason: every
	// later phase sees plain refinement declarations
	// (typechecker/refinement_templates.go).
	tc.specializeRefinementTemplates(program)
	// Every type application is held to its declaration's parameters,
	// whatever the order of the declarations: collect them before the first
	// type is resolved (type_arguments.go).
	tc.collectDeclaredTypeParameters(program)
	// The sum types whose constructors state a result are known before
	// the first instance of one is recorded (indexed_instances.go).
	tc.collectIndexedDeclarations(program)
	// An instance of a generic sum named before its declaration is checked
	// is completed once every type declaration is
	// (typechecker/sum_instances.go).
	tc.sums.declaring = true
	// Resolve declared types before caching function signatures. Otherwise a
	// span of a named record can retain an unresolved type variable.
	// Tag schemas first: a record's field tags resolve against the schemas
	// of the whole package, whichever file declares them and in whatever
	// order the files are merged (the dbs pilot's round-five finding 7).
	for _, stmt := range program.Statements {
		if _, isTag := stmt.(*ast.TagDeclaration); isTag {
			tc.checkStatement(stmt)
		}
	}
	// Reject infinite-size by-value cycles before checking type declarations,
	// then check all ADTType declarations in topological dependency order so
	// forward references to records, refinements, and generic templates
	// resolve to their declared types rather than phantom ADTs.
	tc.checkRecursiveValueTypes(program)
	orderedTypes := orderTypeDeclarations(program)
	for _, adt := range orderedTypes {
		if adt.Name != nil && adt.Refinement == nil && len(adt.TypeParams) > 0 && len(adt.Variants) == 1 && adt.Variants[0] != nil {
			if _, isRecord := adt.Variants[0].Literal.(*ast.RecordLiteral); isRecord {
				if tc.recordTemplates == nil {
					tc.recordTemplates = make(map[string]*ast.ADTType)
				}
				if _, exists := tc.recordTemplates[adt.Name.Value]; !exists {
					tc.recordTemplates[adt.Name.Value] = adt
				}
			}
		}
	}
	for _, adt := range orderedTypes {
		tc.checkStatement(adt)
	}
	tc.instantiatePendingSums()
	tc.resolveForwardRecords()
	// Fresh abstract types of sealed imports take their identity from the
	// declarations just resolved (typechecker/modules.go).
	tc.registerAbstractTypes()
	// The global scope is the closure of top-level declarations; template
	// instantiations check against it, never a caller's local scope.
	tc.globalEnv = tc.env
	// An interface is declared before any function is checked, as a type
	// is: a package has one scope (docs/spec/83-modules.md section 2), so
	// a constraint names an interface declared below the function that
	// carries it, and a call above both is held to it. An interface was
	// declared where its declaration was checked: the function above it
	// named an unknown requirement (OAK-T0101), and the call above it a
	// requirement that was not found.
	for _, stmt := range program.Statements {
		if declared, isInterface := stmt.(*ast.InterfaceType); isInterface {
			tc.checkStatement(declared)
		}
	}
	tc.resetScalarGlobalWriteAuthority()
	tc.kernels = map[string]bool{}
	for _, stmt := range program.Statements {
		if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.Kernel && fn.Name != nil {
			if len(fn.TypeParams) > 0 {
				// docs/spec/20-types.md section 11.2: no specialization is a kernel.
				tc.addCodedError(fn.Name, CodeMarkerOnGeneric, "kernel %s cannot declare type or const parameters; declare it at concrete types (region parameters are allowed)", fn.Name.Value)
				continue
			}
			tc.kernels[fn.Name.Value] = true
		}
	}
	tc.checkDispatchClauses(program)
	tc.recordGlobalOwners(program)
	tc.checkExportSymbols(program)
	// Pre-declare top-level non-generic function signatures so functions can
	// reference one another regardless of declaration order (mutual
	// recursion included); each signature is finalized when its declaration
	// is checked.
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok {
			tc.predeclareFunctionSignature(fn)
			if fn.Operator != "" && fn.Name != nil {
				tc.registerOperator(fn)
			} else if len(fn.Laws) > 0 && fn.Name != nil {
				// A plain binary function declares laws as an operator
				// does (docs/spec/10-syntax.md section 14a): the claim on
				// the reducing function, `plus: (a: f32, b: f32): f32 laws
				// { associative }`, is what `order bounded` reads.
				operand := ""
				if len(fn.Parameters) == 2 && fn.Parameters[0] != nil && fn.Parameters[0].Type != nil {
					operand = fn.Parameters[0].Type.String()
				}
				tc.recordOperatorLaws(fn, operand)
			}
			// Every generic function of the package is a template before
			// any body is checked: a package has one scope
			// (docs/spec/83-modules.md section 2), so a call above the
			// declaration is a call of an instance as one below it is.
			// A function with a constraint was recorded only where its
			// declaration is checked, so a call above it passed the
			// contract, was left as it was written, and reached the C
			// compiler as a call of an undeclared function.
			if len(fn.TypeParams) > 0 && fn.Receiver == nil && fn.Name != nil {
				if tc.functionTemplates == nil {
					tc.functionTemplates = make(map[string]*ast.FunctionStatement)
				}
				tc.functionTemplates[fn.Name.Value] = fn
				if tc.templateNames == nil {
					tc.templateNames = make(map[string]bool)
				}
				tc.templateNames[fn.Name.Value] = true
			}
		}
	}
	tc.resolvePredeclaredFunctionBarriers(program)
	// Package scope is order-independent for annotated globals: register
	// their declared types now so a body checked earlier may name them.
	tc.predeclaredGlobals = make(map[string]bool)
	for _, stmt := range program.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil || decl.Type == nil {
			continue
		}
		if _, exists := tc.env.Get(decl.Name.Value); exists {
			continue // the full check reports the duplicate
		}
		if varType := tc.parseTypeExpression(decl.Type); varType != nil {
			tc.env.SetType(decl.Name.Value, varType)
			tc.predeclaredGlobals[decl.Name.Value] = true
			tc.provisionScalarGlobalDeclaration(decl, varType)
		}
	}
	for _, stmt := range program.Statements {
		switch stmt.(type) {
		case *ast.ADTType, *ast.TagDeclaration, *ast.InterfaceType:
			continue
		}
		// Top-level bindings are static storage: constant initializers only
		// (typechecker/globals.go).
		before := len(tc.Diagnostics())
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if isDecl {
			tc.checkMeasured(decl)
			tc.checkGlobalInitializer(decl)
		}
		tc.checkStatement(stmt)
		// The literals of the declaration that have the type int by
		// default are held to its range (typechecker/int_default.go).
		tc.reportLiteralsPastInt()
		if isDecl {
			if !tc.hasErrorsSince(before) {
				// What the checked declaration shows of its initializer
				// and the syntax did not (typechecker/globals.go).
				tc.checkCheckedInitializer(decl)
				tc.recordExtentIntegerGlobal(decl)
			}
			tc.finishScalarGlobalDeclaration(decl, !tc.hasErrorsSince(before))
		}
	}

	// Generic function templates are replaced by their monomorphized
	// instantiations, so the borrow checker, discipline analysis, lowering,
	// and codegen see only ordinary functions — every safety gate runs on
	// every instantiation (typechecker/genericfn.go).
	if len(tc.functionTemplates) > 0 {
		kept := make([]ast.Statement, 0, len(program.Statements)+len(tc.functionInstantiationOrder))
		for _, stmt := range program.Statements {
			if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.Name != nil {
				_, isTemplate := tc.functionTemplates[fn.Name.Value]
				if isTemplate && (len(fn.TypeParams) > 0 || tc.rowFunctionTemplates[fn.Name.Value]) {
					continue
				}
			}
			kept = append(kept, stmt)
		}
		for _, specialized := range tc.InstantiatedFunctions() {
			kept = append(kept, specialized)
		}
		program.Statements = kept
	}
	// An instance that is a function of a body joins the body
	// (typechecker/local_instances.go).
	tc.placeLocalInstances(program)
	// Refinements specialized on demand while checking join the program
	// (typechecker/refinement_templates.go).
	tc.appendLateRefinementInstances(program)
	// Names a type position used without any declaration (unknown_types.go).
	tc.reportUnknownTypeNames(program)
	// An instance of an indexed sum type a compiled lane would lay out
	// with another payload than the checker typed (indexed_instances.go).
	tc.checkIndexedPayloads()
	// What a type declaration or an instance checked late holds of
	// literals past int (typechecker/int_default.go).
	tc.reportLiteralsPastInt()
}

// recordGlobalOwners notes, for every package-level function and binding,
// the package that declares it (docs/spec/83-modules.md section 7: the root
// package is spelled "").
func (tc *TypeChecker) recordGlobalOwners(program *ast.Program) {
	tc.globalOwners = make(map[string]string)
	for _, stmt := range program.Statements {
		switch s := stmt.(type) {
		case *ast.FunctionStatement:
			if s.Name != nil && s.Receiver == nil {
				tc.globalOwners[s.Name.Value] = tc.packageOf(s.Name.Token)
			}
		case *ast.VariableDeclaration:
			if s.Name != nil {
				tc.globalOwners[s.Name.Value] = tc.packageOf(s.Name.Token)
			}
		case *ast.ADTType:
			if s.Name != nil {
				if tc.typeOwners == nil {
					tc.typeOwners = make(map[string]string)
				}
				tc.typeOwners[s.Name.Value] = tc.packageOf(s.Name.Token)
			}
		}
	}
}

// registerOperator validates an `operator(SYM)` declaration and records
// its binding (docs/spec/10-syntax.md section 14): two parameters, no
// receiver or type parameters, a first parameter of a declared record or
// ADT type declared in this function's own package, one binding per type
// and symbol, and a Bool result for the comparison symbols.
func (tc *TypeChecker) registerOperator(fn *ast.FunctionStatement) {
	if fn.Receiver != nil || len(fn.TypeParams) > 0 || len(fn.Parameters) != 2 || fn.Parameters[1].Variadic {
		tc.addError(fn.Name, "operator(%s) %s must be a non-generic function of exactly two parameters", fn.Operator, fn.Name.Value)
		return
	}
	leftType := tc.parseTypeExpression(fn.Parameters[0].Type)
	typeName := ""
	switch t := leftType.(type) {
	case *RecordType:
		typeName = t.Name
	case *ADTType:
		typeName = t.Name
	}
	if typeName == "" {
		tc.addError(fn.Parameters[0].Type, "operator(%s) %s: the first parameter must be a declared record or ADT type, got %s; primitives, strings, arrays, and views keep their built-in operators", fn.Operator, fn.Name.Value, leftType)
		return
	}
	if owner, declared := tc.typeOwners[typeName]; declared && owner != tc.packageOf(fn.Name.Token) {
		tc.addError(fn.Name, "operator(%s) %s must be declared in the package that declares %s (docs/spec/83-modules.md section 6.5)", fn.Operator, fn.Name.Value, typeName)
		return
	}
	switch fn.Operator {
	case "==", "!=", "<", "<=", ">", ">=":
		if fn.ReturnType == nil {
			tc.addError(fn.Name, "operator(%s) %s must return Bool", fn.Operator, fn.Name.Value)
			return
		}
		if ret := tc.parseTypeExpression(fn.ReturnType); ret == nil || !ret.Equals(&BoolType{}) {
			tc.addError(fn.ReturnType, "operator(%s) %s must return Bool, got %s", fn.Operator, fn.Name.Value, ret)
			return
		}
	}
	if tc.operatorBindings == nil {
		tc.operatorBindings = make(map[string]string)
	}
	key := typeName + " " + fn.Operator
	if prior, bound := tc.operatorBindings[key]; bound {
		tc.addError(fn.Name, "operator(%s) is already bound for %s by %s; one binding per type and symbol", fn.Operator, typeName, prior)
		return
	}
	tc.operatorBindings[key] = fn.Name.Value
	tc.recordOperatorLaws(fn, typeName)
}

// OperatorLaw is one algebraic property a binary function declares
// (docs/spec/10-syntax.md section 14a) — an operator definition, or a plain
// function of two parameters of one type, for which Symbol is empty and
// Type the operand type: the permission a backend has to regroup
// (associative) or reorder (commutative) applications of the function, on
// the author's authority.
type OperatorLaw struct {
	Type     string
	Symbol   string
	Function string
	Law      string
	// Argument is the identity element of an `identity(e)` law, checked
	// at the operand type; nil for the other laws.
	Argument ast.Expression
}

// operatorLawNames are the laws a definition may declare, and whether
// each takes an element: `identity(e)` does, the others do not.
var operatorLawNames = map[string]bool{"associative": false, "commutative": false, "identity": true, "idempotent": false}

// recordOperatorLaws validates a `laws { ... }` clause against the
// function's signature — every law needs two parameters of one type;
// associative, identity and idempotent need the result to be that type
// too; identity's element is checked at that type — and records it.
func (tc *TypeChecker) recordOperatorLaws(fn *ast.FunctionStatement, typeName string) {
	if len(fn.Laws) == 0 {
		return
	}
	who := fn.Name.Value
	if fn.Operator != "" {
		who = fmt.Sprintf("operator(%s) %s", fn.Operator, fn.Name.Value)
	}
	if len(fn.TypeParams) > 0 {
		// docs/spec/20-types.md section 11.2: no specialization carries a law.
		tc.addCodedError(fn.Name, CodeMarkerOnGeneric, "%s: laws clauses are not supported on generic functions; declare laws on a concrete function", who)
		return
	}
	sameParams := len(fn.Parameters) == 2 && fn.Parameters[0] != nil && fn.Parameters[1] != nil &&
		fn.Parameters[0].Type != nil && fn.Parameters[1].Type != nil &&
		fn.Parameters[0].Type.String() == fn.Parameters[1].Type.String()
	returnsOperand := sameParams && fn.ReturnType != nil && fn.ReturnType.String() == fn.Parameters[0].Type.String()
	seen := map[string]bool{}
	for _, clause := range fn.Laws {
		law := clause.Name
		takesElement, known := operatorLawNames[law]
		if !known {
			tc.addError(fn, "%s: unknown law %q (associative, commutative, identity(e), idempotent)", who, law)
			continue
		}
		if seen[law] {
			tc.addError(fn, "%s: law %s declared twice", who, law)
			continue
		}
		seen[law] = true
		if takesElement != (clause.Argument != nil) {
			if takesElement {
				tc.addError(fn, "%s: identity names its element, identity(e)", who)
			} else {
				tc.addError(fn, "%s: %s takes no argument", who, law)
			}
			continue
		}
		if !sameParams {
			tc.addError(fn, "%s: %s needs two parameters of one type", who, law)
			continue
		}
		if law != "commutative" && !returnsOperand {
			tc.addError(fn, "%s: %s needs the result type to be the operand type", who, law)
			continue
		}
		if clause.Argument != nil {
			// The identity element has the operand type.
			operand := tc.parseTypeExpression(fn.Parameters[0].Type)
			if operand == nil {
				continue
			}
			if got := tc.checkExpression(clause.Argument, operand); got == nil || !tc.areCompatibleTypes(got, operand) {
				if got != nil {
					tc.addError(fn, "%s: the identity element is %s, not the operand type %s", who, got.String(), operand.String())
				}
				continue
			}
		}
		tc.operatorLaws = append(tc.operatorLaws, OperatorLaw{Type: typeName, Symbol: fn.Operator, Function: fn.Name.Value, Law: law, Argument: clause.Argument})
	}
}

// OperatorLaws lists the declared operator laws in declaration order.
func (tc *TypeChecker) OperatorLaws() []OperatorLaw {
	return append([]OperatorLaw(nil), tc.operatorLaws...)
}

// IsKernel reports whether name is one of the program's kernel declarations
// (docs/spec/56-kernels.md); the backend asks, since lowering rebuilds the
// function nodes.
func (tc *TypeChecker) IsKernel(name string) bool { return tc.kernels[name] }

// checkTestLaunch types test_launch(kernel, grid, args...): kernel names a
// kernel declaration, grid is u32, and the arguments match the kernel's
// parameters after the position (docs/spec/110-testing.md, "Launch targets").
func (tc *TypeChecker) checkTestLaunch(expr *ast.InvocationExpression) Type {
	if len(expr.Arguments) < 2 {
		tc.addError(expr, "test_launch takes a kernel, a grid size, and the kernel's arguments after the position: test_launch(relu, 8, view(&x), span(&y))")
		return &UnitType{}
	}
	kernel, isIdent := expr.Arguments[0].(*ast.Identifier)
	if !isIdent || !tc.kernels[kernel.Value] {
		tc.addError(expr.Arguments[0], "test_launch takes a kernel declaration by name, got %s", expr.Arguments[0].String())
		return &UnitType{}
	}
	scheme, bound := tc.env.Get(kernel.Value)
	fn, isFn := (Type)(nil), false
	if bound && scheme != nil {
		fn, isFn = scheme.Type.(*FunctionType)
	}
	fnType, _ := fn.(*FunctionType)
	if !isFn || fnType == nil || len(fnType.Parameters) == 0 {
		tc.addError(expr.Arguments[0], "kernel %s has no callable type", kernel.Value)
		return &UnitType{}
	}
	if gridType := tc.checkExpression(expr.Arguments[1], &PrimitiveType{Name: "u32"}); gridType != nil {
		if prim, isPrim := gridType.(*PrimitiveType); !isPrim || prim.Name != "u32" {
			tc.addError(expr.Arguments[1], "test_launch: the grid is a u32, got %s", gridType)
		}
	}
	params := fnType.Parameters[1:]
	args := expr.Arguments[2:]
	if len(args) != len(params) {
		tc.addCodedError(expr, CodeArgumentCount, "test_launch: kernel %s takes %d arguments after the position, got %d", kernel.Value, len(params), len(args))
		return &UnitType{}
	}
	for i, arg := range args {
		argType := tc.checkExpression(arg, params[i])
		if argType != nil && !tc.isAssignable(argType, params[i]) {
			tc.addError(arg, "test_launch: kernel %s argument %d is %s, got %s", kernel.Value, i+1, params[i], argType)
		}
	}
	return &UnitType{}
}

// enterOrder pushes an order block's order for the statements inside it
// and returns the pop (docs/spec/55-parallelism.md section 4).
func (tc *TypeChecker) enterOrder(block *ast.BlockStatement) func() {
	if block == nil || block.Order == "" {
		return func() {}
	}
	tc.orderScopes = append(tc.orderScopes, block.Order)
	return func() { tc.orderScopes = tc.orderScopes[:len(tc.orderScopes)-1] }
}

// currentOrder is the innermost enclosing order block's order, or "" outside
// every order block.
func (tc *TypeChecker) currentOrder() string {
	if len(tc.orderScopes) == 0 {
		return ""
	}
	return tc.orderScopes[len(tc.orderScopes)-1]
}

// LawStatus is what the compiler established about a declared law before
// a transformation may consume it (docs/spec/10-syntax.md section 14a).
type LawStatus int

const (
	// LawUnproved means no decider established the law for the exact
	// operator semantics; it must not license a regrouping.
	LawUnproved LawStatus = iota
	// LawProven means the law was decided for the exact operator semantics.
	LawProven
	// LawRefuted means the law is false for the operator as written.
	LawRefuted
)

// LawKey identifies one law of one function.
type LawKey struct {
	Function string
	Law      string
}

// LawVerdict is a law's status and, when refuted or unproved, the
// counterexample or reason.
type LawVerdict struct {
	Status LawStatus
	Detail string
}

// SetLawGate configures the compiler's law-soundness gate. A gated checker
// consumes a declared law only when verdicts proves it for the exact
// operator semantics; failClosed makes an unproved or refuted law an
// error (the verified profile), while an ordinary build keeps the exact
// named order and records a warning.
func (tc *TypeChecker) SetLawGate(gated, failClosed bool, verdicts map[LawKey]LawVerdict) {
	tc.lawGate = gated
	tc.lawFailClosed = failClosed
	tc.lawVerdicts = verdicts
}

// LawLowering records one reduce.reduce call site resolved to a named
// order (docs/spec/55-parallelism.md section 4): the block's `tree` or
// `left`, or under `order bounded` the regrouping to reduce.chain that the
// combine's established law licenses (docs/spec/10-syntax.md section 14a;
// the ml pilot's F3 and RFC 0004).
type LawLowering struct {
	Token    token.Token
	Function string // the operator function whose law licensed the lowering
	From, To string // the library function called and the one lowered to
}

// LawLowerings lists the resolved reduce.reduce call sites, in order.
func (tc *TypeChecker) LawLowerings() []LawLowering {
	return append([]LawLowering(nil), tc.lawLowerings...)
}

// lowerAssociativeTree resolves reduce.reduce(xs, zero, f) to the order the
// enclosing block declares (docs/spec/55-parallelism.md section 4,
// "Declaring the order once"): `tree` outside every block and inside `order
// tree` — the exact order is the default — `left` inside `order left`, and
// inside `order bounded` reduce.chain, the left fold from the first element
// with no stack of partials, which by Oak.Reduce.tree_eq_chainFold is the
// tree's value when f is associative. `bounded` is therefore refused unless
// f declares laws { associative } (docs/spec/10-syntax.md section 14a): the
// claim is the permission, and a false claim is what makes the regrouped
// value differ from the tree named. An explicit reduce.tree or reduce.left
// keeps its name everywhere: the grouping named is the grouping computed.
// The rewrite happens in the checker, so the C backend, the interpreter,
// and the extraction all see a named order (Oak.Reduce.resolve).
func (tc *TypeChecker) lowerAssociativeTree(expr *ast.InvocationExpression) {
	callee, ok := expr.Function.(*ast.Identifier)
	if !ok || len(expr.Arguments) != 3 {
		return
	}
	path, name, ok := modules.Demangle(callee.Value)
	if !ok || path != "reduce" || name != "reduce" {
		return
	}
	combine, combineIsIdent := expr.Arguments[2].(*ast.Identifier)
	target := "tree"
	switch tc.currentOrder() {
	case "left":
		target = "left"
	case "bounded":
		if !combineIsIdent || !tc.HasOperatorLaw(combine.Value, "associative") {
			tc.addError(expr.Arguments[2], "reduce in an `order bounded` block regroups only a combine declaring laws { associative }; %s declares none — name the order (`order tree`, `order left`) or declare the law (docs/spec/55-parallelism.md section 4)", expr.Arguments[2].String())
			return
		}
		target = "chain"
		if tc.lawGate {
			verdict := tc.lawVerdicts[LawKey{Function: combine.Value, Law: "associative"}]
			if verdict.Status != LawProven {
				// A declared law is not an established one: the exact
				// operator may refute it (u32 subtraction is not
				// associative), or no decider may have settled it. The
				// conservative order is the exact tree; strict and
				// verified profiles fail closed.
				why := "is not established for the exact operator semantics"
				if verdict.Status == LawRefuted {
					why = "is refuted for the exact operator semantics"
				}
				detail := ""
				if verdict.Detail != "" {
					detail = ": " + verdict.Detail
				}
				title := fmt.Sprintf("reduce in an `order bounded` block needs the associative law of %s to be established, but it %s%s; the reduction keeps the exact order", combine.Value, why, detail)
				if tc.lawFailClosed {
					tc.addCodedError(expr.Arguments[2], CodeLawNotEstablished, "%s", title)
					return
				}
				tc.addTypeWarning(expr.Arguments[2], CodeLawNotEstablished, title)
				target = "tree"
			}
		}
	}
	lowered := modules.Mangle(path, target)
	function := ""
	if combineIsIdent {
		function = combine.Value
	}
	tc.lawLowerings = append(tc.lawLowerings, LawLowering{Token: expr.Token, Function: function, From: callee.Value, To: lowered})
	callee.Value = lowered
}

// HasOperatorLaw reports whether the named function — an operator
// definition or a plain binary function — declares the law: the fact a
// backend consults before regrouping.
func (tc *TypeChecker) HasOperatorLaw(function, law string) bool {
	for _, l := range tc.operatorLaws {
		if l.Function == function && l.Law == law {
			return true
		}
	}
	return false
}

// operatorBinding reports the function bound to SYM for a left operand of
// the given type, if any.
func (tc *TypeChecker) operatorBinding(leftType Type, symbol string) (string, bool) {
	typeName := ""
	switch t := leftType.(type) {
	case *RecordType:
		typeName = t.Name
	case *ADTType:
		typeName = t.Name
	}
	if typeName == "" {
		return "", false
	}
	callee, bound := tc.operatorBindings[typeName+" "+symbol]
	return callee, bound
}

// OperatorCallee reports the function an infix expression at tok resolved
// to through an operator binding; the compiler's elaboration rewrites such
// expressions into plain calls before any later phase runs.
func (tc *TypeChecker) OperatorCallee(tok token.Token) (string, bool) {
	callee, ok := tc.operatorCalls[positionKey(tok)]
	return callee, ok
}

// OperatorCallBinding reports what the call that an infix expression at
// tok denotes is a call of: the binding the checker would write on
// `callee(left, right)` written there by the program
// (docs/spec/83-modules.md section 3.4). The elaboration that rewrites the
// expression into that call writes the binding on it, so the call reaches
// every reader bound, like any call the checker typed.
func (tc *TypeChecker) OperatorCallBinding(tok token.Token) ast.CallBinding {
	return tc.operatorCallBindings[positionKey(tok)]
}

// checkOperatorCall checks `left SYM right` as the call callee(left, right)
// and records it for rewriting.
func (tc *TypeChecker) checkOperatorCall(expr *ast.InfixExpression, callee string, leftType Type) Type {
	scheme, declared := tc.env.Get(callee)
	if !declared {
		return nil
	}
	fnType, isFunction := Instantiate(scheme, NewUnifier()).(*FunctionType)
	if !isFunction || len(fnType.Parameters) != 2 {
		tc.addError(expr, "operator %s: %s is not a two-parameter function", expr.Operator, callee)
		return nil
	}
	// An operand that only the compiled lanes refuse leaves the call typed
	// as written, so the refusal is the only error (value_types.go).
	if !tc.isAssignable(leftType, fnType.Parameters[0]) {
		lanesAlone := tc.compiledLanesAloneRefused()
		tc.addError(expr.Left, "operator %s (%s): left operand %s does not match %s", expr.Operator, callee, leftType, fnType.Parameters[0])
		if !lanesAlone {
			return nil
		}
	}
	rightType := tc.checkExpression(expr.Right, fnType.Parameters[1])
	if rightType == nil {
		return nil
	}
	if !tc.isAssignable(rightType, fnType.Parameters[1]) {
		lanesAlone := tc.compiledLanesAloneRefused()
		tc.addError(expr.Right, "operator %s (%s): right operand %s does not match %s", expr.Operator, callee, rightType, fnType.Parameters[1])
		if !lanesAlone {
			return nil
		}
	}
	if tc.operatorCalls == nil {
		tc.operatorCalls = make(map[tokenKey]string)
	}
	tc.operatorCalls[positionKey(expr.Token)] = callee
	// What the call is a call of, decided as for a call the program
	// writes (checkInvocationExpression): the function of the package that the name
	// resolves to, or the function's own call where the operator stands in
	// the body of the function it is bound to.
	binding := ast.CallUnresolved
	if tc.globalEnv != nil {
		if top, _ := tc.globalEnv.Get(callee); top == scheme {
			binding = ast.CallPackageBinding
		}
	}
	if scheme == tc.selfSignature {
		binding = ast.CallSelf
	}
	if tc.operatorCallBindings == nil {
		tc.operatorCallBindings = make(map[tokenKey]ast.CallBinding)
	}
	tc.operatorCallBindings[positionKey(expr.Token)] = binding
	if len(tc.globalIndexNames) > 0 {
		tc.killFacts(tc.globalIndexNames)
	}
	return fnType.ReturnType
}

// shadowsVisibleBinding reports whether declaring name at tok would shadow
// a binding that is in scope at that declaration.
//
// The elaborated program is one flat tree (docs/spec/83-modules.md section
// 7): imported packages' declarations carry their mangled internal names,
// which no user identifier can spell, but the root package keeps its source
// names. Without this rule a root `pub rank` would make `rank: u32 = ...`
// illegal in every other package, the prelude included, so a package's
// legal local names would depend on which package happens to be the build
// root (ml finding F5). A package-level declaration of a *different*
// package is therefore not in scope for a local declaration in a non-root
// package. Root-package code keeps the whole rule: everything visible to
// the root is unqualified there, prelude exports included.
func (tc *TypeChecker) shadowsVisibleBinding(name string, tok token.Token) bool {
	if _, exists := tc.env.Get(name); !exists {
		return false
	}
	owner, isGlobal := tc.globalOwners[name]
	if !isGlobal || tc.globalEnv == nil {
		return true
	}
	// Only the package-level binding may be out of scope: a local of the
	// same name in an enclosing block still shadows.
	for env := tc.env; env != nil && env != tc.globalEnv; env = env.outer {
		if _, local := env.store[name]; local {
			return true
		}
	}
	declaring := tc.packageOf(tok)
	return declaring == "" || declaring == owner
}

// respelledOverBinding reports a declaration that repeats a name in scope
// under a spelling the lowering of early returns gave it
// (docs/spec/10-syntax.md section 2e, parser/return_bindings.go).
//
// The lowering spells the bindings of a function's body apart from a name
// the body also reads from outside it, so that text it moves into an arm
// keeps what it reads. A local that repeats a parameter of its function,
// or a declaration of the package, was spelled apart with them, and the
// rule against shadowing, which asks the scope for the spelling, did not
// see it: after an early return anywhere above it, `c: u32 = 2` was
// accepted beside the parameter `c`, and every lane built the program.
// The identifier keeps the name the program wrote
// (ast.Identifier.SourceSpelling), and what binds that name outside the
// body is in scope in all of it, however the lowering moved its text: the
// rule is asked of that name too. A binding of the body under the name is
// the lowering's to keep visible, since only it knows the scopes of the
// source (returnBindings.local).
func (tc *TypeChecker) respelledOverBinding(name *ast.Identifier) bool {
	// Only the lowering's own spellings: another rewrite respells a binder
	// that is its to respell, such as the parameter of a helper that
	// derivation generates beside a binding of the program
	// (docs/spec/90-backend.md section 17).
	if !name.RespelledByReturnLowering() {
		return false
	}
	written := name.SourceSpelling()
	return written != "" && written != name.Value && tc.shadowsVisibleBinding(written, name.Token)
}

// writtenName is the name of a declaration as the program wrote it.
func writtenName(name *ast.Identifier) string {
	if written := name.SourceSpelling(); written != "" {
		return written
	}
	return name.Value
}

// predeclareFunctionSignature registers a function's declared type before any
// body is checked. Generic functions and methods are skipped: their schemes
// depend on constraint machinery that runs during the full check.
func (tc *TypeChecker) predeclareFunctionSignature(fn *ast.FunctionStatement) {
	if fn == nil || fn.Name == nil || fn.Receiver != nil {
		return
	}
	if hasOpenRowParameters(fn) {
		tc.registerRowFunctionTemplate(fn)
		return
	}
	// Extern bindings are validated and registered by their own path
	// (docs/spec/92-ffi.md section 2.3), predeclared here so calls may
	// precede the binding in source order.
	if fn.ExternSymbol != "" {
		if !tc.checkedExterns[fn] {
			tc.checkedExterns[fn] = true
			tc.checkExternFunction(fn)
		}
		return
	}
	if _, exists := tc.env.Get(fn.Name.Value); exists {
		return
	}

	// Bind declared type parameters in an isolated signature environment so
	// generic callables participate in forward-reference summary resolution.
	typeVars := make([]string, 0, len(fn.TypeParams))
	constraints := make([]Constraint, 0, len(fn.TypeParams))
	for _, parameter := range fn.TypeParams {
		if parameter == nil || parameter.Name == nil {
			return // full check reports the malformed declaration
		}
		typeVars = append(typeVars, parameter.Name.Value)
		if parameter.Constraint != nil && !isConstParameter(parameter) {
			interfaces := tc.extractInterfacesFromConstraint(parameter.Constraint)
			if len(interfaces) > 0 {
				constraints = append(constraints, Constraint{
					Var:        parameter.Name.Value,
					Interfaces: interfaces,
				})
			}
		}
	}
	signatureEnv := NewEnclosedTypeEnvironment(tc.env)
	bindConstrainedTypeVars(signatureEnv, typeVars, constraints)

	paramTypes := make([]Type, 0, len(fn.Parameters))
	for _, param := range fn.Parameters {
		paramType := tc.parseTypeExpressionInEnv(param.Type, signatureEnv)
		if paramType == nil {
			return // full check reports the error with context
		}
		if param.Variadic {
			paramType = &ArrayType{Length: -1, IsSlice: true, ElementType: paramType}
		}
		paramTypes = append(paramTypes, paramType)
	}
	returnType := tc.parseTypeExpressionInEnv(fn.ReturnType, signatureEnv)
	if returnType == nil {
		returnType = &UnitType{}
	}
	isVariadic := len(fn.Parameters) > 0 && fn.Parameters[len(fn.Parameters)-1].Variadic
	scheme := &TypeScheme{
		TypeVars:    typeVars,
		Constraints: constraints,
		Type: &FunctionType{
			Parameters: paramTypes,
			ReturnType: returnType,
			Variadic:   isVariadic,
		},
	}
	tc.env.Set(fn.Name.Value, scheme)
	// A function of the package is code, not storage: the compiled lanes
	// emit its name as a C function designator, so an assignment to it is
	// refused where code is generated (typechecker.go).
	tc.noteDeclaredFunction(scheme)
}

// resolvePredeclaredFunctionBarriers computes transitive authority summaries
// for every function whose signature can be predeclared. Barriers
// only accumulate, so iteration terminates over the finite barrier bitset.
func (tc *TypeChecker) resolvePredeclaredFunctionBarriers(program *ast.Program) {
	if program == nil {
		return
	}
	// Methods are not ordinary forward-call bindings, but their authority
	// summaries must exist while function bodies containing selectors are
	// analyzed. Full method checking later replaces these placeholders.
	for _, statement := range program.Statements {
		fn, ok := statement.(*ast.FunctionStatement)
		if !ok || fn == nil || fn.Name == nil || fn.Receiver == nil {
			continue
		}
		if key := CallableBindingName(fn); key != "" {
			if _, exists := tc.env.Get(key); !exists {
				if scheme := tc.predeclaredMethodBarrierScheme(fn); scheme != nil {
					tc.env.Set(key, scheme)
				}
			}
		}
	}
	var functions []functionCaptureSummary
	for _, statement := range program.Statements {
		fn, ok := statement.(*ast.FunctionStatement)
		if !ok || fn == nil || fn.Name == nil {
			continue
		}
		if key := CallableBindingName(fn); key != "" {
			if scheme, ok := tc.env.Get(key); ok && scheme != nil {
				functions = append(functions, functionCaptureSummary{fn, scheme})
			}
		}
	}
	resolveCaptureSummaries(functions, tc.env, nil)

	tc.resolveTemplateBarriers(program)

	// Forward callers run before the declaration's full check. Barred generic
	// schemes must therefore share one persistent substitution now; retaining
	// quantified TypeVars here would freshen every forward use independently.
	for _, statement := range program.Statements {
		fn, ok := statement.(*ast.FunctionStatement)
		if !ok || fn == nil || fn.Name == nil || fn.Receiver != nil {
			continue
		}
		scheme, ok := tc.env.Get(fn.Name.Value)
		if !ok || scheme == nil || scheme.GeneralizationBarriers == 0 ||
			len(scheme.TypeVars) == 0 || scheme.Monomorphic != nil {
			continue
		}
		// The barriers stay on the scheme for callers; a barrier that comes
		// only from package-level bindings leaves the type parameters free
		// (resolveTemplateBarriers).
		if tc.templateBarriers[fn.Name.Value] == 0 {
			continue
		}
		wanted := make(map[string]bool, len(scheme.TypeVars))
		for _, name := range scheme.TypeVars {
			wanted[name] = true
		}
		variables := make([]*TypeVar, 0, len(scheme.TypeVars))
		for _, variable := range typeVarsIn(scheme.Type) {
			if wanted[variable.Name] {
				variables = append(variables, variable)
			}
		}
		monomorphic := makeMonomorphicSchemeFor(scheme.Type, scheme.Constraints, variables)
		monomorphic.GeneralizationBarriers = scheme.GeneralizationBarriers
		tc.env.Set(fn.Name.Value, monomorphic)
	}
}

func (tc *TypeChecker) predeclaredMethodBarrierScheme(fn *ast.FunctionStatement) *TypeScheme {
	typeVars := make([]string, 0, len(fn.TypeParams))
	constraints := make([]Constraint, 0, len(fn.TypeParams))
	for _, parameter := range fn.TypeParams {
		if parameter == nil || parameter.Name == nil {
			return nil
		}
		typeVars = append(typeVars, parameter.Name.Value)
		if parameter.Constraint != nil && !isConstParameter(parameter) {
			interfaces := tc.extractInterfacesFromConstraint(parameter.Constraint)
			if len(interfaces) > 0 {
				constraints = append(constraints, Constraint{
					Var: parameter.Name.Value, Interfaces: interfaces,
				})
			}
		}
	}
	signatureEnv := NewEnclosedTypeEnvironment(tc.env)
	bindConstrainedTypeVars(signatureEnv, typeVars, constraints)

	parameters := make([]Type, 0, len(fn.Parameters))
	for _, parameter := range fn.Parameters {
		if parameter == nil {
			return nil
		}
		typ := tc.parseTypeExpressionInEnv(parameter.Type, signatureEnv)
		if typ == nil {
			return nil
		}
		if parameter.Variadic {
			typ = &ArrayType{Length: -1, IsSlice: true, ElementType: typ}
		}
		parameters = append(parameters, typ)
	}
	result := tc.parseTypeExpressionInEnv(fn.ReturnType, signatureEnv)
	if result == nil {
		result = &UnitType{}
	}
	return &TypeScheme{
		TypeVars: typeVars, Constraints: constraints,
		Type: &FunctionType{
			Parameters: parameters,
			ReturnType: result,
			Variadic:   len(fn.Parameters) > 0 && fn.Parameters[len(fn.Parameters)-1].Variadic,
		},
	}
}

// CallableBindingName names the slot shared by signature predeclaration,
// authority analysis, and finalization. Imported receiver type names have
// already been qualified by the package loader.
func CallableBindingName(fn *ast.FunctionStatement) string {
	return fn.BindingName()
}

// Diagnose ambiguous callables before templates, signatures, or flow facts
// can retain either declaration as the meaning of the same source name.
func (tc *TypeChecker) checkPackageCallableNames(program *ast.Program) bool {
	seen := make(map[string]bool, len(program.Statements))
	valid := true
	hasTemplate := false
	for _, stmt := range program.Statements {
		var id *ast.Identifier
		var name string
		callable := false
		switch decl := stmt.(type) {
		case *ast.FunctionStatement:
			id, name, callable = decl.Name, CallableBindingName(decl), true
			hasTemplate = hasTemplate || len(decl.TypeParams) != 0
		case *ast.VariableDeclaration:
			id = decl.Name
		case *ast.ADTType:
			id = decl.Name
			hasTemplate = hasTemplate || len(decl.TypeParams) != 0
		case *ast.InterfaceType:
			id = decl.Name
		default:
			continue
		}
		if id == nil {
			continue
		}
		if !callable {
			name = id.Value
		}
		if firstCallable, exists := seen[name]; exists && (callable || firstCallable) {
			tc.addCodedError(id, CodeRedeclared, "%s already declared in this package", name)
			valid = false
			continue
		}
		seen[name] = callable
	}
	if hasTemplate {
		tc.specializationReserved = seen
	}
	return valid
}

// CheckExpression type checks a single expression and returns its type
// This is useful for REPL inspection commands like :typeof()
func (tc *TypeChecker) CheckExpression(expr ast.Expression) (result Type) {
	before := len(tc.Diagnostics())
	tc.beginMonomorphicTransaction()
	defer func() {
		tc.reportLiteralsPastInt()
		tc.finishMonomorphicTransaction(result != nil && !tc.hasErrorsSince(before))
		tc.literalOnly.Forget()
	}()
	return tc.checkExpression(expr)
}

// ParseTypeExpression parses a type expression and returns its type
// This is useful for REPL inspection commands like :typeof() with type expressions
func (tc *TypeChecker) ParseTypeExpression(expr ast.Expression) Type {
	return tc.parseTypeExpression(expr)
}

// checkStatement type checks a statement
func (tc *TypeChecker) checkStatement(stmt ast.Statement) {
	before := len(tc.Diagnostics())
	tc.beginMonomorphicTransaction()
	outer := tc.checking
	if stmt != nil {
		tc.checking = stmt
	}
	defer func() {
		tc.finishMonomorphicTransaction(!tc.hasErrorsSince(before))
		tc.checking = outer
	}()

	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		tc.checkVariableDeclaration(s)
	case *ast.AssignmentStatement:
		tc.checkAssignmentStatement(s)
	case *ast.IndexAssignmentStatement:
		tc.checkIndexAssignmentStatement(s)
	case *ast.FunctionStatement:
		tc.checkFunctionStatement(s)
	case *ast.ADTType:
		// ADT type definitions are already in the environment
		// Just verify they're well-formed
		tc.checkADTType(s)
		// A type that a body declares is kept for the check of the
		// compiled lanes (type_names.go, compiler/body_types.go).
		tc.noteBodyType(s)
	case *ast.InterfaceType:
		// Interface type definitions
		tc.checkInterfaceType(s)
	case *ast.ExpressionStatement:
		// A root conditional in statement position executes one arm for
		// effects and discards its value. Nested conditionals remain value
		// expressions and must still have a runtime-representable join.
		resultType := tc.checkExpressionContext(s.Expression, true)
		if ContainsAtomicStorage(resultType) {
			tc.addError(s.Expression, "Atomic[T] is storage identity, not a value; use an atomic_load_* operation")
		}
		tc.rejectBufferValue(s.Expression, resultType, "evaluated as a statement")
		if s.Discard {
			// `_ = expr` exists to drop a result on purpose
			// (docs/spec/85-discipline.md section 6); discarding unit
			// says nothing and is rejected so the form stays meaningful.
			if _, isUnit := resultType.(*UnitType); isUnit {
				tc.addError(s.Expression, "discard of a unit value: `_ = expr` drops a non-unit result; write the expression alone")
			}
		}
	case *ast.WhileStatement:
		tc.checkWhileStatement(s)
	case *ast.BreakStatement:
		// A break leaves the innermost while (docs/spec/85-discipline.md
		// section 3); outside a loop body there is nothing to leave.
		if tc.loopDepth == 0 {
			tc.addCodedError(s, CodeBreakOutsideLoop, "break outside a while loop")
		}
	case *ast.IfStatement:
		tc.checkIfStatement(s)
	case *ast.UnsafeBlock:
		tc.checkUnsafeBlock(s)
	case *ast.PackageStatement:
		// Package statements don't need type checking
		// They're just metadata
	case *ast.ImportStatement:
		// Import statements don't need type checking
		// They're just metadata
	case *ast.TagDeclaration:
		tc.checkTagDeclaration(s)
	case *ast.BlockStatement:
		// Block statements are checked as part of function bodies, while loops, etc.
		tc.checkBlockStatement(s)
	case *ast.REPLCommand:
		// REPL commands are handled in the REPL itself, not in type checking
		// They don't need type checking
		return
	default:
		tc.addError(stmt, "unknown statement type: %T", stmt)
	}
}

// checkExpression type checks an expression and returns its type
// expectedType is optional - if provided, it's used for context-based type inference (e.g., for literals)
func (tc *TypeChecker) checkExpression(expr ast.Expression, expectedType ...Type) (result Type) {
	return tc.checkExpressionContext(expr, false, expectedType...)
}

// checkExpressionContext keeps statement position local to the root
// expression. Recursive operands call checkExpression and are value-position
// expressions even when the enclosing invocation is itself a statement.
func (tc *TypeChecker) checkExpressionContext(expr ast.Expression, statementPosition bool, expectedType ...Type) (result Type) {
	// A type read from a declaration may name a record that was declared
	// after it (forward_records.go): the expected type and the result are
	// the record.
	if len(expectedType) > 0 {
		if declared := tc.declaredRecords(expectedType[0]); declared != expectedType[0] {
			expectedType = []Type{declared}
		}
	}
	reported, failures := len(tc.Diagnostics()), tc.failures
	outer := tc.checking
	if expr != nil {
		tc.checking = expr
	}
	defer func() {
		tc.checking = outer
		result = tc.declaredRecords(result)
		// An expression without a type that reported an error, or that
		// holds an expression that failed, has failed (failed.go).
		if expr != nil && result == nil && (tc.failures != failures || tc.hasErrorsSince(reported)) {
			tc.markFailed(expr)
		}
		if statementPosition && expr != nil && result != nil {
			// An expression evaluated for nothing has no position that
			// types it either. A conditional or a block there hands the
			// position to its arms and its tail, which are judged as they
			// are checked (inferred_arguments.go).
			switch expr.(type) {
			case *ast.MatchExpression, *ast.BlockExpression:
			default:
				tc.requireDeterminedArguments(expr, "expression statement", result, nil)
				tc.requireTypedAccessor(expr, "expression statement", result)
			}
		}
		if info := tc.env.borrowMetadata(); info != nil && expr != nil && result != nil {
			info.expressions[expr] = result
		}
		if expr != nil && result != nil {
			if tok, positioned := ast.ExpressionToken(expr); positioned {
				if tc.expressionTypes == nil {
					tc.expressionTypes = make(map[tokenKey]Type)
				}
				tc.expressionTypes[positionKey(tok)] = result
			}
		}
		// An expression that does not return stands where a value is
		// expected: what the position holds is recorded with it
		// (never_flow.go).
		tc.noteNeverFlow(expr, result, expectedType)
	}()
	var expected Type
	if len(expectedType) > 0 {
		expected = expectedType[0]
	}
	if tc.watchedExpected != nil {
		tc.noteExpectedType(expr, expected)
	}

	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		e.CheckedU128 = false
		// Integer literals take the expected integer type from their context:
		// declarations, assignments, arguments, returns, indices, and the peer
		// operand of an arithmetic, comparison, or bitwise operator. A literal
		// that does not fit that type is an error rather than a silent
		// fallback to int, so `at + 1` has exactly the range and overflow
		// rules of `at + u32(1)`.
		if expected != nil {
			if primType, ok := expected.(*PrimitiveType); ok {
				if IsFloatName(primType.Name) {
					// An integer literal is not a float (docs/spec/20-types.md
					// section 11.3.2): the program spells `1.0`.
					tc.typedByContext(e.Token)
					tc.addError(e, "integer literal %d in floating-point context %s; spell it %d.0", e.Value, primType.Name, e.Value)
					return primType
				}
				if tc.literalFits(e, primType.Name) {
					tc.typedByContext(e.Token)
					e.CheckedU128 = primType.Name == "u128"
					// Where a refined type is expected the literal must
					// also satisfy the predicate, decided here
					// (docs/spec/20-types.md section 12).
					tc.checkRefinedLiteral(e, e, false, primType)
					return primType
				}
				if tc.isNumericType(primType) {
					tc.typedByContext(e.Token)
					tc.addCodedError(e, CodeLiteralRange, "literal %s does not fit in type %s", e.Token.Literal, primType.Name)
					return primType
				}
				// Non-integer primitive context: fall through to default inference
			}
		}
		// No context: default to int (signed native word integer)
		// This matches the platform-dependent default integer type. The
		// literal is held to the range of int like one a context types,
		// once every check of it is through (typechecker/int_default.go).
		tc.defaultsToInt(e, e.Token, e.Token.Literal, tc.literalFits(e, "int"))
		return &PrimitiveType{Name: "int"}
	case *ast.FloatLiteral:
		// Floating-point literals take the float type of their context and
		// are f64 without one (docs/spec/20-types.md section 11.3.2).
		return tc.checkFloatLiteral(e, expected)
	case *ast.StringLiteral:
		if offset, valid := source.ValidateUTF8(e.Value); !valid {
			tc.addCodedError(e, CodeLiteralRange, "string literal contains invalid UTF-8 at decoded byte offset %d", offset)
		}
		return &StringType{}
	case *ast.Boolean:
		return &BoolType{}
	case *ast.Identifier:
		// The name of a generic function is a value where the position
		// gives it a function type (typechecker/genericfn.go).
		if instance, generic := tc.checkGenericFunctionValue(e, expected); generic {
			return instance
		}
		return tc.checkIdentifier(e)
	case *ast.PrefixExpression:
		return tc.checkPrefixExpression(e, expected)
	case *ast.InfixExpression:
		return tc.checkInfixExpression(e, expected)
	case *ast.FunctionLiteral:
		return tc.checkFunctionLiteral(e)
	case *ast.FieldAccessorExpression:
		return tc.checkFieldAccessorExpression(e, expected)
	case *ast.InvocationExpression:
		return tc.checkInvocationExpression(e)
	case *ast.MatchExpression:
		return tc.checkMatchExpressionContext(e, statementPosition, expected)
	case *ast.QuantifierExpression:
		return tc.checkQuantifierExpression(e)
	case *ast.VariantExpression:
		return tc.checkVariantExpression(e, expected)
	case *ast.RecordLiteral:
		return tc.checkRecordLiteral(e, expected)
	case *ast.IndexExpression:
		return tc.checkIndexExpression(e)
	case *ast.SliceExpression:
		return tc.checkSliceExpression(e)
	case *ast.BlockExpression:
		// A generated continuation can yield a different type from the
		// operand whose location it borrows, or from another wrapper there.
		// Give the expression its own context, retaining the block's source
		// token (including its package or specialization) on every recheck.
		if e.ReturnContinuation && tc.env.CheckedExpressionType(e) == nil {
			tc.nextReturnKey++
			e.Token.SemanticContext = e.Block.Token.SemanticContext + "|return:" + strconv.Itoa(tc.nextReturnKey)
		}
		return tc.checkBlockExpressionContext(e.Block, statementPosition, expected)
	case *ast.ArrayLiteral:
		return tc.checkArrayLiteral(e, expected)
	case nil:
		// Nil expression - likely a parser error, but don't crash
		tc.addError(nil, "nil expression encountered (parser error)")
		return nil
	default:
		tc.addError(expr, "unknown expression type: %T", expr)
		return nil
	}
}

// checkFieldAccessorExpression specializes Elm-style .field when context
// supplies a concrete unary function type. The source construct remains
// structurally polymorphic; only its zero-storage backend representation is
// tied to the concrete record layout selected at this use site.
func (tc *TypeChecker) checkFieldAccessorExpression(expr *ast.FieldAccessorExpression, expected Type) Type {
	if expected == nil {
		return &FieldAccessorType{Field: expr.Field.Value}
	}
	fn, ok := expected.(*FunctionType)
	if !ok || fn.Variadic || len(fn.Parameters) != 1 {
		tc.addError(expr, "field accessor .%s requires a unary function context, got %s", expr.Field.Value, expected)
		return nil
	}
	record, ok := fn.Parameters[0].(*RecordType)
	if !ok {
		tc.addError(expr, "field accessor .%s requires a record parameter, got %s", expr.Field.Value, fn.Parameters[0])
		return nil
	}
	fieldType, found := record.Fields[expr.Field.Value]
	if !found {
		tc.addCodedError(expr, CodeUnknownField, "field %s not found in record type %s", expr.Field.Value, record)
		return nil
	}
	if record.Name == "" || !record.Struct {
		tc.addError(expr, "first-class field accessor .%s needs a concrete declared struct context", expr.Field.Value)
		return nil
	}
	// Function-pointer ABIs are invariant: even a value-level numeric
	// widening would give the helper a different C function type.
	if !latticeAtomIdentical(fieldType, fn.ReturnType) {
		tc.addError(expr, "field accessor .%s returns %s, not %s", expr.Field.Value, fieldType, fn.ReturnType)
		return nil
	}
	expr.ResolvedRecord = record.Name
	return fn
}

// Helper functions for type checking specific expression types
func (tc *TypeChecker) checkIdentifier(ident *ast.Identifier) Type {
	scheme, ok := tc.env.Get(ident.Value)
	if !ok {
		// Unbound library names get the library explanation, not
		// "undefined variable" (a local named c still shadows normally).
		if CompilerKnownLibrary(ident.Value) {
			tc.addError(ident, "%s is a compiler-known library, not a value (docs/spec/92-ffi.md)", ident.Value)
			return nil
		}
	}
	if !ok {
		tc.addCodedError(ident, CodeUndefinedName, "undefined variable: %s", ident.Value)
		return nil
	}
	// The name of a type is no value for the compiled lanes (type_names.go).
	tc.refuseTypeNameAsValue(ident, ident.Value, scheme, "a value is evaluated")
	// Instantiate the scheme to get a fresh type, then overlay equations staged
	// by enclosing transactions so sibling uses share one monomorphic view.
	unifier := NewUnifier()
	return tc.applyPendingMonomorphic(Instantiate(scheme, unifier))
}

func (tc *TypeChecker) checkPrefixExpression(expr *ast.PrefixExpression, expectedType ...Type) Type {
	var expected Type
	if len(expectedType) > 0 {
		expected = expectedType[0]
	}
	// A negated literal is one constant: range-check the negated value against
	// the expected integer type so `x: i8 = -128` types as i8 and `at + -1`
	// with at: u32 is rejected as a literal that does not fit.
	if expr.Operator == "-" {
		if lit, isLiteral := expr.Right.(*ast.IntegerLiteral); isLiteral {
			if prim, ok := expected.(*PrimitiveType); ok && tc.isNumericType(prim) {
				tc.typedByContext(expr.Token)
				if !lit.Wide && tc.literalFitsInType(-lit.Value, prim.Name) {
					tc.checkRefinedLiteral(expr, lit, true, prim)
					// Record the expected type as the negation's width. A
					// constructor checks its argument once untyped, which
					// recorded the literal's default int (32 bits in a
					// build), and again at its own type: without this,
					// `i64(-4294967297)` kept the int record and folded to -1.
					return tc.recordNegation(expr, prim)
				}
				tc.addCodedError(expr, CodeLiteralRange, "literal -%s does not fit in type %s", lit.Token.Literal, prim.Name)
				return prim
			}
		}
	}
	var operandExpected Type
	if prim, ok := expected.(*PrimitiveType); ok && (tc.isNumericType(prim) || IsFloatName(prim.Name)) {
		// Negation keeps a signed type and complement keeps an unsigned type, so
		// the operand shares the expected type in both well-typed cases. An
		// expected refinement is read at its base: the operator's result is
		// a base value (docs/spec/20-types.md section 12).
		operandExpected = unrefined(prim)
	}
	rightType := tc.checkExpression(expr.Right, operandExpected)
	if lit, isLiteral := expr.Right.(*ast.IntegerLiteral); isLiteral && expr.Operator == "-" && operandExpected == nil {
		// A negated literal that no context types is one constant of type
		// int, as one a context types is a constant of that type: its
		// negated value is what int must hold. `-2147483648` is an int
		// though 2147483648 is not (typechecker/int_default.go).
		tc.typedByContext(lit.Token)
		tc.defaultsToInt(expr, expr.Token, "-"+lit.Token.Literal, !lit.Wide && tc.literalFitsInType(-lit.Value, "int"))
	}
	if rightType == nil {
		return nil
	}
	// A refined operand is read at its base, so `-t` and `^s` are base
	// values (docs/spec/20-types.md section 12).
	rightType = unrefined(rightType)
	if ContainsAtomicStorage(rightType) {
		tc.addError(expr.Right, "Atomic[T] cannot be used with prefix operators; load the cell explicitly")
		return nil
	}

	switch expr.Operator {
	case "!":
		if !rightType.Equals(&BoolType{}) {
			tc.addCodedError(expr, CodeOperandTypes, "operator ! requires bool, got %s", rightType)
			return nil
		}
		return &BoolType{}
	case "^":
		// Bitwise complement (Go-style unary ^), unsigned-only, total in
		// the operand's own width like negation (docs/spec/10-syntax.md
		// section 3b: same-width operands): `^x` with x: u8 = 0 is 255,
		// also where it widens into a u64. The recorded width is what the
		// interpreter wraps to and the C backend narrows C's promoted `~`
		// to; unrecorded, both produced 2^64 - 1.
		if prim, ok := rightType.(*PrimitiveType); ok && prim.Name[0] == 'u' {
			return tc.recordNegation(expr, prim)
		}
		tc.addCodedError(expr, CodeOperandTypes, "operator ^ (complement) requires an unsigned fixed-width operand, got %s", rightType)
		return nil
	case "-":
		// Negation is total in the operand's own width: two's-complement
		// negation mod 2^N for signed and unsigned alike (docs/spec/20-types.md
		// section 11.1). No implicit move between signednesses: `-x` with
		// x: u32 is a u32, and `i32_bits_u32(x)` is the explicit route.
		if prim, ok := rightType.(*PrimitiveType); ok && tc.isNumericType(prim) {
			return tc.recordNegation(expr, prim)
		}
		if prim, ok := rightType.(*PrimitiveType); ok && IsFloatName(prim.Name) {
			// Negation flips the sign bit, including of NaN and zero
			// (docs/spec/20-types.md section 11.3.5); the backend's plain
			// unary minus is exactly that.
			return prim
		}
		tc.addCodedError(expr, CodeOperandTypes, "operator - requires a numeric type, got %s", rightType)
		return nil
	default:
		tc.addError(expr, "unknown prefix operator: %s", expr.Operator)
		return nil
	}
}

func (tc *TypeChecker) checkInfixExpression(expr *ast.InfixExpression, expectedType ...Type) Type {
	var expected Type
	if len(expectedType) > 0 {
		expected = expectedType[0]
	}

	// Operands infer through the operator. For arithmetic and bitwise
	// operators the outer expected type flows into both operands, and for
	// every numeric operator the typed operand types a literal-only peer, in
	// either order: `at + 1`, `2 * at`, `1 < at`, `at * 2 + 1`, and
	// `hcr & 0x19` need no literal annotations and keep the precise type.
	bitwise := expr.Operator == "&" || expr.Operator == "|" || expr.Operator == "^" ||
		expr.Operator == "<<" || expr.Operator == ">>"
	arithmetic := expr.Operator == "+" || expr.Operator == "-" || expr.Operator == "*" ||
		expr.Operator == "/" || expr.Operator == "%"
	// An operator reads a refined operand at its base and yields a base
	// value (docs/spec/20-types.md section 12): neither an expected
	// refinement nor a refined peer types a literal operand, so `s + 9` with
	// s: Slot is a u16 sum and `s + s` is not a Slot.
	var operandExpected Type
	if (arithmetic || bitwise) && expected != nil && (tc.isNumericType(expected) || tc.isFloatType(expected)) {
		operandExpected = unrefined(expected)
	}
	comparison := expr.Operator == "==" || expr.Operator == "!="
	peerContext := func(typ Type) Type {
		if typ != nil && (tc.isNumericType(typ) || tc.isFloatType(typ)) {
			return unrefined(typ)
		}
		// A bare variant compared with a typed peer (`s == .Established`)
		// takes the peer's ADT: a state name several typestates of one
		// package share is not ambiguous when the other side fixes it.
		if comparison && typ != nil {
			if _, _, _, isADT := adtInstantiation(typ); isADT {
				return typ
			}
		}
		return operandExpected
	}
	bareVariant := func(e ast.Expression) bool {
		v, isVariant := e.(*ast.VariantExpression)
		return isVariant && v.TypeName == nil
	}
	var leftType, rightType Type
	if (tc.literalOnly.Is(expr.Left) && !tc.literalOnly.Is(expr.Right)) || (comparison && bareVariant(expr.Left) && !bareVariant(expr.Right)) {
		rightType = tc.checkExpression(expr.Right, operandExpected)
		leftType = tc.checkExpression(expr.Left, peerContext(rightType))
	} else {
		leftType = tc.checkExpression(expr.Left, operandExpected)
		// A declared type with an operator binding for this symbol makes the
		// expression the bound call (docs/spec/10-syntax.md section 14): the
		// right operand is checked against the callee's second parameter.
		if leftType != nil {
			if callee, bound := tc.operatorBinding(leftType, expr.Operator); bound {
				return tc.checkOperatorCall(expr, callee, leftType)
			}
		}
		// The right operand of && runs only when the left held, so it sees
		// the facts the left establishes (typechecker/extents.go); no
		// expression can reassign a local in between.
		var guard int
		if expr.Operator == "&&" {
			guard = tc.enterFactScope(expr.Left)
		}
		rightType = tc.checkExpression(expr.Right, peerContext(leftType))
		if expr.Operator == "&&" {
			tc.popExtentFacts(guard)
		}
	}
	if leftType == nil || rightType == nil {
		return nil
	}
	leftType, rightType = unrefined(leftType), unrefined(rightType)
	if ContainsAtomicStorage(leftType) || ContainsAtomicStorage(rightType) {
		tc.addError(expr, "Atomic[T] cells cannot participate in ordinary operators; use explicit atomic_load_*/store_*/fetch_add_* operations")
		return nil
	}

	switch expr.Operator {
	case "+":
		// Addition: numeric + numeric, or string + string
		if leftType.Equals(&StringType{}) && rightType.Equals(&StringType{}) {
			return &StringType{}
		}
		if tc.isFloatLike(leftType) || tc.isFloatLike(rightType) {
			return tc.checkFloatArithmetic(expr, leftType, rightType)
		}
		if tc.isNumericType(leftType) && tc.isNumericType(rightType) {
			return tc.recordArithmetic(expr, tc.promoteNumericTypes(expr, CodeOperandTypes, leftType, rightType))
		}
		tc.addCodedError(expr, CodeOperandTypes, "operator + requires numeric types or strings, got %s and %s", leftType, rightType)
		return nil
	case "-", "*", "/", "%":
		if tc.isFloatLike(leftType) || tc.isFloatLike(rightType) {
			return tc.checkFloatArithmetic(expr, leftType, rightType)
		}
		// Arithmetic operators require numeric types
		if !tc.isNumericType(leftType) || !tc.isNumericType(rightType) {
			tc.addCodedError(expr, CodeOperandTypes, "operator %s requires numeric types, got %s and %s", expr.Operator, leftType, rightType)
			return nil
		}
		return tc.recordArithmetic(expr, tc.promoteNumericTypes(expr, CodeOperandTypes, leftType, rightType))
	case "==", "!=":
		if tc.isFloatLike(leftType) || tc.isFloatLike(rightType) {
			return tc.checkFloatComparison(expr, leftType, rightType)
		}
		// Equality on machine integers follows the arithmetic rule: one
		// signedness, widths promote; otherwise operands must be compatible.
		if tc.isNumericType(leftType) && tc.isNumericType(rightType) {
			// Recorded so the interpreter compares in the operands' width
			// and signedness, as the compiled comparison does.
			if tc.recordArithmetic(expr, tc.promoteNumericTypes(expr, CodeOperandTypes, leftType, rightType)) == nil {
				return nil
			}
			return &BoolType{}
		}
		if !tc.areCompatibleTypes(leftType, rightType) {
			tc.addCodedError(expr, CodeOperandTypes, "operator %s requires compatible types, got %s and %s", expr.Operator, leftType, rightType)
			return nil
		}
		if !tc.checkAggregateEquality(expr, leftType) {
			return nil
		}
		// Two declared records with the same fields compare field by
		// field in the interpreter. A compiled lane compares through the
		// equality function of one declared type, so it refuses the pair
		// (typechecker/value_types.go). The expression is a Bool all the
		// same, so the refusal is the only error.
		tc.refuseDeclaredRecordComparison(expr, leftType, rightType)
		return &BoolType{}
	case "&&", "||":
		// Short-circuit Boolean connectives (docs/spec/10-syntax.md): both
		// operands are Bool; the right operand evaluates only when needed.
		bool_ := &BoolType{}
		if !leftType.Equals(bool_) || !rightType.Equals(bool_) {
			tc.addCodedError(expr, CodeOperandTypes, "operator %s requires Bool operands, got %s and %s", expr.Operator, leftType, rightType)
			return nil
		}
		return bool_
	case "&", "|", "^", "<<", ">>":
		// Bitwise operators are unsigned-only and same-width — MISRA-style:
		// no signed bitwise, no C promotion rules, no mixed widths
		// (docs/spec/10-syntax.md §3b). Shifts with a constant count are
		// statically bounds-checked; variable counts trap at runtime when
		// the count reaches the operand width (never-UB).
		leftPrim, leftIsPrim := leftType.(*PrimitiveType)
		rightPrim, rightIsPrim := rightType.(*PrimitiveType)
		if !leftIsPrim || !rightIsPrim || leftPrim.Name[0] != 'u' || rightPrim.Name[0] != 'u' {
			tc.addCodedError(expr, CodeOperandTypes, "operator %s requires unsigned fixed-width operands, got %s and %s (bitwise on signed values is a modeling smell: convert explicitly)", expr.Operator, leftType, rightType)
			return nil
		}
		if leftPrim.Name != rightPrim.Name {
			tc.addCodedError(expr, CodeOperandTypes, "operator %s requires same-width operands, got %s and %s (no implicit promotion)", expr.Operator, leftType, rightType)
			return nil
		}
		if expr.Operator == "<<" || expr.Operator == ">>" {
			width := tc.getBitWidth(leftPrim.Name)
			// A shift's result wraps to the operand width like any other
			// fixed-width operation: recorded so the interpreter's width
			// oracle covers it (the backend reads ShiftWidth for its
			// checked helper; found by the generated-program differential
			// witness: `u8(100) << u8(2)` is 144, not 400). Record it
			// before a constant count is refused: the constant folder
			// evaluates the initializer to learn the trap it would take
			// (codegen/global_folds.go).
			tc.recordArithmetic(expr, leftType)
			if count, constant := tc.constantShiftCount(expr.Right); constant && count >= uint64(width) {
				tc.addCodedError(expr, CodeShiftCountRange, "shift count %d out of range for %s (width %d)", count, leftPrim.Name, width)
				return nil
			}
			tc.recordShiftWidth(expr, width)
		}
		return leftType
	case "<", ">", "<=", ">=":
		if tc.isFloatLike(leftType) || tc.isFloatLike(rightType) {
			return tc.checkFloatComparison(expr, leftType, rightType)
		}
		// Ordering compares machine integers of one signedness; widths
		// promote as in arithmetic, mixed signedness is rejected.
		if !tc.isNumericType(leftType) || !tc.isNumericType(rightType) {
			tc.addCodedError(expr, CodeOperandTypes, "operator %s requires numeric types, got %s and %s", expr.Operator, leftType, rightType)
			return nil
		}
		if tc.recordArithmetic(expr, tc.promoteNumericTypes(expr, CodeOperandTypes, leftType, rightType)) == nil {
			return nil
		}
		tc.noteGuardWrap(expr, leftType, rightType)
		return &BoolType{}
	default:
		tc.addError(expr, "unknown infix operator: %s", expr.Operator)
		return nil
	}
}

func (tc *TypeChecker) isNumericType(typ Type) bool {
	if prim, ok := typ.(*PrimitiveType); ok {
		return prim.Name[0] == 'i' || prim.Name[0] == 'u'
	}
	return false
}

// IsLiteralOnlyExpression reports whether an expression is built only from
// integer literals, unary signs, arithmetic, and bitwise operators, so its
// type comes entirely from context rather than from any typed operand.
//
// It walks the expression each time it is asked. A pass that asks it of the
// operands of every operator it visits asks through a LiteralOnly record
// (literal_only.go), which gives the same answers without walking a long
// operand once for every operator above it.
func IsLiteralOnlyExpression(expr ast.Expression) bool {
	visited := 0
	answer := literalOnlyWalk(expr, &visited)
	literalOnlyVisits.Add(uint64(visited))
	return answer
}

func literalOnlyWalk(expr ast.Expression, visited *int) bool {
	*visited++
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral:
		return true
	case *ast.PrefixExpression:
		return (e.Operator == "-" || e.Operator == "+") && literalOnlyWalk(e.Right, visited)
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			return literalOnlyWalk(e.Left, visited) && literalOnlyWalk(e.Right, visited)
		}
	}
	return false
}

// promoteNumericTypes returns the wider of two numeric types
// Implements widening conversions: u8 -> u16 -> u32 -> u64, i8 -> i16 -> i32 -> i64
// No implicit conversion between signed and unsigned
// The mix is reported under code, which says where the two types meet: the
// operands of an operator are outside its domain (CodeOperandTypes), and an
// element of an array literal is not of the type of the elements before it
// (CodeTypeMismatch). The words are the same and the mistakes are two.
func (tc *TypeChecker) promoteNumericTypes(node ast.Node, code string, left, right Type) Type {
	// The common type is a base type: a refined operand contributes its
	// width and never its predicate (docs/spec/20-types.md section 12), so
	// neither `[s, n]` nor `s + n` with s: Slot and n: u16 is a Slot.
	left, right = unrefined(left), unrefined(right)
	leftPrim, leftOk := left.(*PrimitiveType)
	rightPrim, rightOk := right.(*PrimitiveType)

	if !leftOk || !rightOk {
		return left // Fallback
	}

	// If types are the same, return that type
	if leftPrim.Name == rightPrim.Name {
		return left
	}

	// Check if both are signed or both are unsigned
	leftIsSigned := leftPrim.Name[0] == 'i'
	rightIsSigned := rightPrim.Name[0] == 'i'

	// No implicit conversion between signed and unsigned
	if leftIsSigned != rightIsSigned {
		tc.addCodedError(node, code, "cannot mix signed and unsigned types: %s and %s", left, right)
		return left
	}

	// Get bit widths
	leftWidth := tc.getBitWidth(leftPrim.Name)
	rightWidth := tc.getBitWidth(rightPrim.Name)

	// Return the wider type
	if leftWidth >= rightWidth {
		return left
	}
	return right
}

// getBitWidth returns the bit width of a primitive type
func (tc *TypeChecker) getBitWidth(typeName string) int {
	switch typeName {
	case "i8", "u8":
		return 8
	case "i16", "u16":
		return 16
	case "i32", "u32":
		return 32
	case "i64", "u64":
		return 64
	case "u128":
		return 128
	default:
		return 0
	}
}

// areCompatibleTypes checks if two types are compatible for equality/comparison
func (tc *TypeChecker) areCompatibleTypes(left, right Type) bool {
	// Same types are always compatible
	if left.Equals(right) {
		return true
	}

	// Numeric types can be compared (with coercion); floats only with floats
	if tc.isNumericType(left) && tc.isNumericType(right) {
		return true
	}
	if tc.isFloatType(left) && tc.isFloatType(right) {
		return true
	}

	// Strings are compatible with strings
	if left.Equals(&StringType{}) && right.Equals(&StringType{}) {
		return true
	}

	// ADT types with the same name are compatible
	if leftADT, ok := left.(*ADTType); ok {
		if rightADT, ok := right.(*ADTType); ok {
			return leftADT.Name == rightADT.Name
		}
	}

	return false
}

// checkBorrowBuiltin types view(&owner) -> []T and span(&owner) -> [*]T.
func (tc *TypeChecker) checkBorrowBuiltin(name string, expr *ast.InvocationExpression) Type {
	if len(expr.Arguments) != 1 {
		tc.addCodedError(expr, CodeArgumentCount, "%s expects exactly one argument: &owner of an owned array", name)
		return nil
	}
	if id, named := expr.Arguments[0].(*ast.Identifier); named && name == "view" {
		if span, ok := tc.checkExpression(id).(*ArrayType); ok && span.IsSpan {
			view := *span
			view.IsSpan, view.IsSlice = false, true
			return &view
		}
		tc.addError(id, "view argument must be &owner of an owned array or Buffer, or a named writable span")
		return nil
	}
	prefix, ok := expr.Arguments[0].(*ast.PrefixExpression)
	if !ok || prefix.Operator != "&" {
		tc.addError(expr.Arguments[0], "%s argument must be &owner of an owned array", name)
		return nil
	}
	ownerType := tc.checkExpression(prefix.Right)
	if ownerType == nil {
		return nil
	}
	if buffer, isBuffer := ownerType.(*BufferType); isBuffer {
		// An owned foreign buffer borrows exactly like an owned array
		// (docs/spec/92-ffi.md section 2.8); its length is the count it
		// was created with. Only Host custody can be borrowed (2.8.5).
		if !buffer.InHostCustody() {
			tc.addError(prefix.Right, "%s: buffer %s is in %s custody and cannot be borrowed; a transition extern returns it to Host (docs/spec/92-ffi.md section 2.8.5)", name, prefix.Right.String(), buffer.CustodyState())
			return nil
		}
		return &ArrayType{
			Length:      -1,
			IsSlice:     name == "view",
			IsSpan:      name == "span",
			ElementType: buffer.Element,
		}
	}
	arrType, ok := ownerType.(*ArrayType)
	if !ok || arrType.IsSlice || arrType.IsSpan || arrType.Length < 0 {
		tc.addError(prefix.Right, "%s requires an owned array [N]T or a Buffer[T], got %s", name, ownerType)
		return nil
	}
	tc.notePackedBorrow(name, prefix.Right, arrType)
	return &ArrayType{
		Length:      -1,
		IsSlice:     name == "view",
		IsSpan:      name == "span",
		ElementType: arrType.ElementType,
		Align:       tc.borrowAlignment(prefix.Right, arrType),
	}
}

// alignmentFact normalizes a derived alignment: 1 says nothing, so it is
// recorded as no fact (0) and prints as the plain type.
func alignmentFact(align uint32) uint32 {
	if align <= 1 {
		return 0
	}
	return align
}

// alignmentFactFlows is the directional order on normalized alignment facts.
// Zero is the plain fact (semantic alignment one), so every value flows to a
// plain target. Nonzero facts are powers of two at checked-program boundaries;
// numeric order is therefore exactly the divisibility order.
func alignmentFactFlows(value, target uint32) bool {
	return target == 0 || value >= target
}

// joinAlignmentFacts returns the weakest fact carried by both alternatives.
// On normalized power-of-two facts this is their greatest common weakening;
// the zero sentinel is correctly the least fact under alignmentFactFlows.
func joinAlignmentFacts(left, right uint32) uint32 {
	if right < left {
		return right
	}
	return left
}

// borrowAlignment is the alignment fact of a borrow of an owned array
// (docs/spec/50-borrowing.md section 2a): the element's natural alignment,
// raised to the owning record's declared alignment when the array is the
// record's first field (offset zero), or to the field's own declared
// alignment. Nothing else is known statically.
func (tc *TypeChecker) borrowAlignment(owner ast.Expression, array *ArrayType) uint32 {
	align := tc.naturalAlignment(array.ElementType)
	access, isAccess := owner.(*ast.IndexExpression)
	if !isAccess || !access.Dot {
		return alignmentFact(align)
	}
	base, isIdent := access.Left.(*ast.Identifier)
	field, fieldIsIdent := access.Index.(*ast.Identifier)
	if !isIdent || !fieldIsIdent {
		return alignmentFact(align)
	}
	scheme, known := tc.env.Get(base.Value)
	if !known || scheme == nil {
		return alignmentFact(align)
	}
	record, isRecord := scheme.Type.(*RecordType)
	if !isRecord || record.Name == "" {
		return alignmentFact(align)
	}
	shape, declared := tc.recordDeclaration(record.Name)
	if !declared {
		return alignmentFact(align)
	}
	// A packed record places its fields back to back, so an element's
	// natural alignment says nothing about a field's offset (a `[4]u64`
	// after a `u8` sits at offset 1; docs/spec/40-records.md section 6a).
	// Only the record's own declared alignment, at offset zero, survives.
	packed := shape.Layout != nil && shape.Layout.Packed
	if packed {
		align = 1
	}
	for i, f := range shape.FieldOrder {
		if f.Name != field.Value {
			continue
		}
		if f.Align > align && !packed {
			align = f.Align
		}
		if i == 0 && shape.Layout != nil && shape.Layout.Align > align {
			align = shape.Layout.Align
		}
	}
	return alignmentFact(align)
}

// recordDeclaration is the declared literal of a record or of the template
// an instantiation came from.
func (tc *TypeChecker) recordDeclaration(name string) (*ast.RecordLiteral, bool) {
	shape, declared := tc.recordDecls[name]
	return shape, declared
}

// naturalAlignment is the alignment of one element on the recorded LP64
// target model (docs/spec/92-ffi.md section 2.4): fixed-width scalars at
// their width, Bool as an int, u128 at 16; a record at its declared
// alignment, else 1 (its natural alignment is the C compiler's, unknown
// here); anything else 1.
func (tc *TypeChecker) naturalAlignment(typ Type) uint32 {
	switch t := typ.(type) {
	case *PrimitiveType:
		switch normalizePrimitiveName(t.Name) {
		case "u8", "i8":
			return 1
		case "u16", "i16", "f16", "bf16":
			return 2
		case "u32", "i32", "f32":
			return 4
		case "u64", "i64", "f64":
			return 8
		case "u128":
			return 16
		}
		return 1
	case *BoolType:
		return 4
	case *RecordType:
		if shape, declared := tc.recordDeclaration(t.Name); declared && shape.Layout != nil && shape.Layout.Align != 0 {
			return shape.Layout.Align
		}
		return 1
	}
	return 1
}

// isVolatileZeroable reports whether every byte of a value of type typ may
// be overwritten with zero without breaking representation invariants or
// opaque abstraction boundaries.
func (tc *TypeChecker) isVolatileZeroable(typ Type, expr *ast.InvocationExpression, seen map[string]bool) bool {
	if typ == nil {
		return false
	}
	switch t := typ.(type) {
	case *PrimitiveType:
		if t.Refinement != "" {
			return false
		}
		switch normalizePrimitiveName(t.Name) {
		case "u8", "u16", "u32", "u64", "u128",
			"i8", "i16", "i32", "i64",
			"int", "uint", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2":
			return true
		}
		return false
	case *BoolType:
		return true
	case *ArrayType:
		return !t.IsSlice && !t.IsSpan && t.Length >= 0 && tc.isVolatileZeroable(t.ElementType, expr, seen)
	case *RecordType:
		if t.Name != "" {
			if seen[t.Name] {
				return true
			}
			if !tc.checkOpaqueProjection(expr.Token, t.Name, expr, "zero") {
				return false
			}
			seen[t.Name] = true
		}
		for _, fieldType := range t.Fields {
			if !tc.isVolatileZeroable(fieldType, expr, seen) {
				return false
			}
		}
		return true
	}
	return false
}

// checkSubsliceBuiltin types subslice(v, start, len): the derived borrow has
// the source's view/span type.
func (tc *TypeChecker) checkSubsliceBuiltin(expr *ast.InvocationExpression) Type {
	if len(expr.Arguments) != 3 {
		tc.addError(expr, "subslice expects exactly three arguments (view/span, start, len)")
		return nil
	}
	srcType := tc.checkExpression(expr.Arguments[0])
	if srcType == nil {
		return nil
	}
	arrType, ok := srcType.(*ArrayType)
	if !ok || (!arrType.IsSlice && !arrType.IsSpan) {
		tc.addError(expr.Arguments[0], "subslice first argument must be a view or span, got %s", srcType)
		return nil
	}
	for _, bound := range expr.Arguments[1:] {
		boundType := tc.checkExpression(bound, &PrimitiveType{Name: "int"})
		if boundType == nil {
			continue
		}
		if !tc.isSequenceInteger(boundType) {
			tc.addError(bound, "subslice bounds must be integers, got %s", boundType)
		}
	}
	if arrType.Align != 0 {
		// The fact survives a start that is a literal multiple of the
		// alignment (`subslice(region, u32(4096), n)`); any other start
		// yields a window with no fact.
		derived := *arrType
		derived.Align = 0
		if start, isLiteral := literalOffset(expr.Arguments[1]); isLiteral && start%uint64(arrType.Align) == 0 {
			derived.Align = arrType.Align
		}
		return &derived
	}
	return srcType
}

// literalOffset reads a non-negative literal offset, bare or through a
// fixed-width constructor (`4096`, `u32(4096)`).
func literalOffset(expr ast.Expression) (uint64, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		if e.Value < 0 {
			return 0, false
		}
		return uint64(e.Value), true
	case *ast.InvocationExpression:
		if len(e.Arguments) == 1 {
			if ident, isIdent := e.Function.(*ast.Identifier); isIdent && conversionPrimitives[ident.Value] != 0 {
				return literalOffset(e.Arguments[0])
			}
		}
	}
	return 0, false
}

func (tc *TypeChecker) checkFieldAccessorInvocation(field string, expr *ast.InvocationExpression) Type {
	if len(expr.Arguments) != 1 {
		tc.addError(expr, "field accessor .%s expects exactly one record argument", field)
		return nil
	}
	argType := tc.checkExpression(expr.Arguments[0])
	if record, ok := argType.(*RecordType); ok {
		if result, found := record.Fields[field]; found {
			return result
		}
		tc.addCodedError(expr, CodeUnknownField, "field %s not found in record type %s", field, record)
		return nil
	}
	if typeVar, ok := argType.(*TypeVar); ok {
		if result, guaranteed := tc.constrainedFieldType(typeVar, field); guaranteed {
			return result
		}
		tc.addError(expr, "field %s is not guaranteed by constraints on type parameter %s", field, typeVar.Name)
		return nil
	}
	if argType != nil {
		tc.addError(expr, "field accessor .%s requires a record, got %s", field, argType)
	}
	return nil
}

func (tc *TypeChecker) checkFunctionLiteral(fn *ast.FunctionLiteral) Type {
	// Capture discipline (docs/spec/60-effects-allocation.md section 10):
	// capturing closures need explicitly justified environment storage,
	// which has no surface yet — reject rather than silently drop or
	// heap-promote the environment.
	tc.checkClosureCaptures(fn)

	// Create new environment for function parameters
	funcEnv := NewEnclosedTypeEnvironment(tc.env)

	// Typed shape (docs/spec/10-syntax.md section 3c): each parameter has
	// its declared type and the body is checked against the declared
	// return type, exactly as a function declaration is. Untyped names
	// keep the historical default of i32; annotate to get anything else.
	paramTypes := []Type{}
	typed := len(fn.Parameters) > 0 || fn.ReturnType != nil
	if typed {
		for _, param := range fn.Parameters {
			if param == nil || param.Name == nil || param.Type == nil {
				tc.addError(fn, "function literal: every typed parameter needs a name and a type")
				return nil
			}
			paramType := tc.parseTypeExpressionInEnv(param.Type, funcEnv)
			if paramType == nil {
				return nil
			}
			// A literal's parameters and result are value positions as a
			// declaration's are (docs/spec/20-types.md section 3.2).
			tc.requireValueType(param.Type, "function literal: parameter "+param.Name.Value, paramType, false)
			tc.refuseUnitParameter(param.Type, param.Name.Value, paramType)
			paramTypes = append(paramTypes, paramType)
			funcEnv.SetType(param.Name.Value, paramType)
		}
	} else {
		for _, param := range fn.Arguments {
			paramType := &PrimitiveType{Name: "i32"}
			paramTypes = append(paramTypes, paramType)
			funcEnv.SetType(param.Value, paramType)
		}
	}
	var declaredReturn Type = &UnitType{}
	if fn.ReturnType != nil {
		declaredReturn = tc.parseTypeExpressionInEnv(fn.ReturnType, funcEnv)
		if declaredReturn == nil {
			return nil
		}
		tc.requireValueType(fn.ReturnType, "function literal: result", declaredReturn, true)
	}

	// Save current environment and switch to function environment
	oldEnv := tc.env
	tc.env = funcEnv

	// Type check function body (BlockStatement - check last expression)
	savedLoopDepth := tc.loopDepth
	tc.loopDepth = 0
	outerFacts := tc.enterCallableFacts(fn.Parameters, paramTypes)
	var returnType Type
	if typed {
		outerCallable := tc.enterCallable(declaredReturn)
		returnType = tc.checkBlockExpression(fn.Body, declaredReturn)
		tc.callable = outerCallable
	} else {
		outerCallable := tc.enterCallable(nil)
		returnType = tc.checkBlockExpression(fn.Body)
		tc.callable = outerCallable
	}
	tc.extentFacts = outerFacts
	tc.loopDepth = savedLoopDepth
	if returnType == nil {
		returnType = &UnitType{}
	}

	// Restore environment
	tc.env = oldEnv

	if typed && tc.valueFailed(fn.Body) {
		// The body's value did not check and has said why: the literal
		// has no type, and the mismatch against a body that reads as unit
		// is not reported after it (failed.go).
		tc.markFailed(fn)
		return nil
	}
	if typed && !tc.isAssignable(returnType, declaredReturn) {
		// A result that only the compiled lanes refuse leaves the literal
		// with its declared type, so the refusal is the only error
		// (value_types.go).
		lanesAlone := tc.compiledLanesAloneRefused()
		if _, unitBody := returnType.(*UnitType); !(unitBody && fn.ReturnType == nil) {
			if returnType.Equals(declaredReturn) && !tc.alignmentAssignable(returnType, declaredReturn) {
				tc.addError(fn, "function literal: returns %s, but the body yields %s: a declaration may not claim more than the borrow gives", declaredReturn, returnType)
			} else {
				tc.addCodedError(whereValueEnds(&ast.BlockExpression{Token: fn.Body.Token, Block: fn.Body}, returnType, fn), CodeTypeMismatch, "function literal: expected return type %s, got %s", declaredReturn, returnType)
			}
			if !lanesAlone {
				return nil
			}
		}
	}
	if typed && !tc.alignmentAssignable(returnType, declaredReturn) {
		tc.addError(fn, "function literal: returns %s, but the body yields %s: a declaration may not claim more than the borrow gives", declaredReturn, returnType)
		return nil
	}
	if typed {
		returnType = declaredReturn
	}

	return &FunctionType{
		Parameters: paramTypes,
		ReturnType: returnType,
	}
}

// writtenBindingName names a binding for the internal error of a call the
// compiler wrote.
func writtenBindingName(binding ast.CallBinding) string {
	switch binding {
	case ast.CallUnresolved:
		return "nothing"
	case ast.CallIntrinsic:
		return "a builtin"
	case ast.CallPackageBinding:
		return "a function of the package"
	case ast.CallValue:
		return "a value in scope"
	case ast.CallRefinement:
		return "a refinement's construction"
	case ast.CallSelf:
		return "the function it stands in"
	case ast.CallLibrary:
		return "a member of a compiler-known library"
	}
	return fmt.Sprintf("binding %d", binding)
}

// recordDeclaredCallee writes on a call by name that its callee is a
// declaration (ast.CallBinding), given the scheme the nearest binding of
// the name holds: a declaration of the package, where that binding is the
// package's, and the function's own call, where it is the signature bound
// for recursion. Any other call by name keeps the record it has, a value
// in scope or a form of a library; a call through a foreign function
// pointer is one through a value whatever holds the pointer.
//
// The function's own call is known by the binding the callee resolved to,
// never by the name: a parameter of a function literal or a pattern's
// binder may carry the same name (docs/spec/85-discipline.md §2).
func (tc *TypeChecker) recordDeclaredCallee(expr *ast.InvocationExpression, scheme *TypeScheme, foreign bool) {
	id, named := expr.Function.(*ast.Identifier)
	if !named || scheme == nil {
		return
	}
	if tc.globalEnv != nil && !foreign {
		if top, _ := tc.globalEnv.Get(id.Value); top == scheme {
			expr.CheckedBinding = ast.CallPackageBinding
		}
	}
	if scheme == tc.selfSignature {
		expr.CheckedBinding = ast.CallSelf
	}
}

func (tc *TypeChecker) checkInvocationExpression(expr *ast.InvocationExpression) (result Type) {
	callChecks.Add(1)
	expr.CheckedBinding = ast.CallUnresolved
	if _, named := expr.Function.(*ast.Identifier); named {
		// Named intrinsics are handled before ordinary value lookup below.
		// Generic and uniform-call rewrites re-enter with the resolved callee.
		expr.CheckedBinding = ast.CallIntrinsic
	}
	if expr.Written == ast.CallIntrinsic {
		// A call the compiler wrote as a builtin's (ast.InvocationExpression
		// .Written; docs/spec/83-modules.md section 3.4). It is checked as
		// any call but for one question, which is not asked of it below;
		// and what it was checked as is held to what it was written as. A
		// difference is the compiler's mistake, in the generator or here,
		// and the program it would build is not the one that was meant.
		defer func() {
			if result != nil && expr.CheckedBinding != ast.CallIntrinsic {
				panic(fmt.Sprintf("the compiler wrote a call of the builtin %s and the checker bound it to %s", expr.Function.String(), writtenBindingName(expr.CheckedBinding)))
			}
		}()
	}
	beforeInvocation := len(tc.Diagnostics())
	tc.beginMonomorphicTransaction()
	defer func() {
		tc.finishMonomorphicTransaction(result != nil && !tc.hasErrorsSince(beforeInvocation))
	}()
	if accessor, ok := expr.Function.(*ast.FieldAccessorExpression); ok {
		return tc.checkFieldAccessorInvocation(accessor.Field.Value, expr)
	}
	if ident, ok := expr.Function.(*ast.Identifier); ok {
		if tc.dispatchRealizations[ident.Value] {
			// A realization is compiled for its feature and reached only
			// through the dispatched function's selection; a direct call
			// would run it on a processor without the feature (the dbs
			// pilot's B10, docs/notes/dbs-feedback-2026-09.md).
			tc.addError(expr, "dispatch: %s is a realization; call the function that dispatches to it, which selects it only where the processor has the feature", ident.Value)
			return nil
		}
		if atomicType, recognized := tc.checkAtomicInvocation(ident.Value, expr); recognized {
			return atomicType
		}
		if coerced, recognized := tc.checkAbstractCoercion(ident.Value, expr); recognized {
			return coerced
		}
	}
	// Compiler-known library calls: c conversions, misplaced c.extern, and
	// arm64 instruction functions (docs/spec/92-ffi.md).
	if member, element, isBorrow := foreignBorrowAccess(expr.Function); isBorrow {
		if _, bound := tc.env.Get("c"); !bound {
			markLibraryCall(expr)
			return tc.checkForeignBorrow(expr, member, element)
		}
	}
	if libraryType, isLibrary := tc.checkLibraryInvocation(expr); isLibrary {
		return libraryType
	}

	// Layout introspection, static_assert, address_of
	// (typechecker/layout_builtins.go).
	if layoutType, isLayout := tc.resolveLayoutBuiltin(expr); isLayout {
		return layoutType
	}

	// view_as[U](v) / span_as[U](s): the scalar view of a view of records
	// (docs/spec/50-borrowing.md section 8d); the call site is rewritten
	// to the plain builtin name and the element factor recorded.
	if idx, ok := expr.Function.(*ast.IndexExpression); ok && !idx.Dot {
		if callee, isIdent := idx.Left.(*ast.Identifier); isIdent && (callee.Value == "view_as" || callee.Value == "span_as") {
			return tc.checkReinterpretCast(callee, idx.Index, expr)
		}
	}
	// A reduce.reduce resolves to the order its block declares
	// (docs/spec/55-parallelism.md section 4); under `order bounded` the
	// combine's declared law is the permission to regroup,
	// Oak.Reduce.tree_eq_chainFold the theorem.
	tc.lowerAssociativeTree(expr)
	// Generic function calls monomorphize here: the call site is rewritten
	// to the specialized name and re-typed (typechecker/genericfn.go).
	if genericType, isGeneric := tc.resolveGenericInvocation(expr); isGeneric {
		return genericType
	}

	// Check if this is a primitive type constructor: u32(x), u64(y), etc.
	if ident, ok := expr.Function.(*ast.Identifier); ok {
		// Each form below answers nil for a callee that is not its own, and
		// also for a call of its own that it refused. A form that refused
		// the call has given the call its meaning: the callee is not then
		// looked up as an ordinary function, which reported the same call
		// again, "undefined variable: i32" after the refused conversion
		// `i32(x)` (failed.go, docs/spec/15-diagnostics.md section 9).
		forms := len(tc.Diagnostics())
		refused := func() bool { return tc.hasErrorsSince(forms) }
		// A refinement's checked construction: Small(v)
		// (typechecker/refinements.go). It is asked of any spelling, before
		// every builtin form below, so a refinement the program declares
		// under a builtin's name answers for the builtin where the program
		// writes the call (docs/spec/20-types.md section 12). A call the
		// compiler wrote as the builtin's is not the program's to answer
		// for: the question is not asked of it.
		if expr.Written != ast.CallIntrinsic {
			if refinedType := tc.checkRefinementConstruction(ident.Value, expr); refinedType != nil {
				return refinedType
			}
			if refused() {
				return nil
			}
		}
		if constructorType := tc.checkPrimitiveConstructor(ident.Value, expr.Arguments, expr); constructorType != nil {
			tc.refuseBuiltinWithoutLowering(ident.Value, expr, beforeInvocation)
			return constructorType
		}
		if refused() {
			return nil
		}
		// Check if this is a narrowing function: u8_trunc_u32(x), u8_checked_u32(x), etc.
		if narrowingType := tc.checkNarrowingFunction(ident.Value, expr.Arguments, expr); narrowingType != nil {
			return narrowingType
		}
		if refused() {
			return nil
		}
		// Checked and saturating arithmetic: u32_checked_add(a, b),
		// i64_saturating_mul(a, b) (docs/spec/20-types.md section 11.1a).
		if arithmeticType := tc.checkArithmeticFunction(ident.Value, expr.Arguments, expr); arithmeticType != nil {
			return arithmeticType
		}
		if refused() {
			return nil
		}
		// Floating-point intrinsics (docs/spec/20-types.md section 11.3.5):
		// fma, sqrt, min, max, is_nan, ... unless a program binding shadows
		// the name.
		if floatType := tc.checkFloatIntrinsic(ident.Value, expr); floatType != nil {
			return floatType
		}
		if refused() {
			return nil
		}
		// Check if this is a Castable constructor: string(x), byte(x), etc.
		if castableType := tc.checkCastableConstructor(ident.Value, expr.Arguments, expr); castableType != nil {
			tc.refuseBuiltinWithoutLowering(ident.Value, expr, beforeInvocation)
			return castableType
		}
		if refused() {
			return nil
		}
	}

	if ident, ok := expr.Function.(*ast.Identifier); ok {
		if ident.Value == "view_as" || ident.Value == "span_as" {
			// The plain spelling a check left behind, with the target
			// type kept at this position: a check of that tree reads the
			// call under the type the program wrote (checked_program.go).
			if cast, recorded := tc.reinterpretFactors[positionKey(expr.Token)]; recorded && cast.target != nil {
				return tc.checkReinterpretCast(ident, cast.target, expr)
			}
			tc.addError(expr, "%s takes its target type: %s[f32](rows) views a view of records as their scalar storage (docs/spec/50-borrowing.md section 8d)", ident.Value, ident.Value)
			return nil
		}
		// Borrow-creation builtins (docs/spec/50-borrowing.md): view(&owner)
		// and span(&owner) borrow an owned array; subslice derives from an
		// existing view/span. The borrow checker enforces the aliasing laws;
		// here we type the access paths.
		if ident.Value == "view" || ident.Value == "span" {
			return tc.checkBorrowBuiltin(ident.Value, expr)
		}
		if ident.Value == "subslice" {
			return tc.checkSubsliceBuiltin(expr)
		}
		if ident.Value == "str_from_utf8" || ident.Value == "str_bytes" {
			return tc.checkStringViewBuiltin(ident.Value, expr)
		}
		// len: element/byte count of a container. v1 representation counts
		// are u32, matching the view/span structs.
		if ident.Value == "len" {
			if len(expr.Arguments) != 1 {
				tc.addCodedError(expr, CodeArgumentCount, "len expects exactly one argument")
				return &PrimitiveType{Name: "u32"}
			}
			argType := tc.checkExpression(expr.Arguments[0])
			switch argType.(type) {
			case *ArrayType, *StringType, *BufferType, nil:
			default:
				tc.addError(expr.Arguments[0], "len requires an array, view, span, buffer, or string, got %s", argType)
			}
			return &PrimitiveType{Name: "u32"}
		}
		// is_valid_utf8 (docs/spec/70-strings.md): zero-allocation byte
		// validation against the well-formed sequences of Oak.Utf8Validity.
		if ident.Value == "is_valid_utf8" {
			if len(expr.Arguments) != 1 {
				tc.addError(expr, "is_valid_utf8 expects exactly one []u8 argument")
				return &BoolType{}
			}
			argType := tc.checkExpression(expr.Arguments[0])
			arr, ok := argType.(*ArrayType)
			elemOK := ok && arr.IsSlice
			if elemOK {
				prim, isPrim := arr.ElementType.(*PrimitiveType)
				elemOK = isPrim && normalizePrimitiveName(prim.Name) == "u8"
			}
			if argType != nil && !elemOK {
				tc.addError(expr.Arguments[0], "is_valid_utf8 requires a []u8 view, got %s", argType)
			}
			return &BoolType{}
		}
		// volatile_zero: optimization-resistant erasure of a writable span
		// of plain zeroable values (scalars, Bool, fixed arrays, plain records).
		if ident.Value == "volatile_zero" {
			if len(expr.Arguments) != 1 {
				tc.addError(expr, "volatile_zero expects exactly one writable span argument")
				return &UnitType{}
			}
			argType := tc.checkExpression(expr.Arguments[0])
			if argType != nil {
				arr, ok := argType.(*ArrayType)
				if !ok || !arr.IsSpan {
					tc.addError(expr.Arguments[0], "volatile_zero requires a writable [*]T span, got %s", argType)
				} else if !tc.isVolatileZeroable(arr.ElementType, expr, map[string]bool{}) {
					tc.addError(expr.Arguments[0], "volatile_zero cannot erase elements of type %s", arr.ElementType)
				}
			}
			return &UnitType{}
		}
		// lane(G) and barrier() (docs/spec/56-kernels.md section 2a): the
		// thread's place in its group of G, and the group's barrier. Both
		// are the kernel body's; the kernel analysis places them.
		if ident.Value == "lane" {
			if len(expr.Arguments) != 1 {
				tc.addError(expr, "lane takes the group size, an integer literal: lane(64)")
			} else if _, isLiteral := expr.Arguments[0].(*ast.IntegerLiteral); !isLiteral {
				tc.addError(expr.Arguments[0], "lane takes the group size as an integer literal, a power of two up to 1024")
			}
			return &PrimitiveType{Name: "u32"}
		}
		if ident.Value == "barrier" {
			if len(expr.Arguments) != 0 {
				tc.addError(expr, "barrier takes no arguments")
			}
			return &UnitType{}
		}
		// simd_shuffle_xor(x, off) (docs/spec/56-kernels.md section 2a): the
		// value of x in lane `lane ^ off`, off an integer literal.
		if ident.Value == "simd_shuffle_xor" {
			if len(expr.Arguments) != 2 {
				tc.addError(expr, "simd_shuffle_xor takes a scalar local and an offset literal: simd_shuffle_xor(v, 16)")
				return &PrimitiveType{Name: "f32"}
			}
			argType := tc.checkExpression(expr.Arguments[0])
			if lit, isLiteral := expr.Arguments[1].(*ast.IntegerLiteral); !isLiteral || lit.Value < 1 || lit.Value >= 32 || lit.Value&(lit.Value-1) != 0 {
				tc.addError(expr.Arguments[1], "simd_shuffle_xor's offset is an integer literal, a power of two below 32")
			}
			if prim, isPrim := argType.(*PrimitiveType); isPrim {
				return prim
			}
			if argType != nil {
				tc.addError(expr.Arguments[0], "simd_shuffle_xor shuffles a scalar, got %s", argType)
			}
			return &PrimitiveType{Name: "f32"}
		}
		// test_launch(kernel, grid, args...) (docs/spec/110-testing.md,
		// "Launch targets"): the kernel runs over grid positions on the
		// host, and the launch — its inputs and the spans after — is
		// recorded for the runner to replay on the device.
		if ident.Value == "test_launch" {
			return tc.checkTestLaunch(expr)
		}
		// assert (docs/spec/85-discipline.md section 5): a Bool condition,
		// compiled in and never elided by build mode.
		if ident.Value == "assert" {
			if len(expr.Arguments) != 1 {
				tc.addError(expr, "assert expects exactly one Bool argument")
				return &UnitType{}
			}
			condType := tc.checkExpression(expr.Arguments[0])
			if condType != nil && !condType.Equals(&BoolType{}) {
				tc.addCodedError(expr.Arguments[0], CodeConditionNotBool, "assert condition must be Bool, got %s", condType)
			}
			return &UnitType{}
		}
		// assert_eq / assert_ne (docs/spec/85-discipline.md section 5): two
		// values of one fixed-width integer, float, or Bool type; a failure
		// names both values. The operand type is recorded by position so the
		// backend picks the printing helper without re-deriving it.
		if ident.Value == "assert_eq" || ident.Value == "assert_ne" {
			if len(expr.Arguments) != 2 {
				tc.addTypeDiagnostic(expr, CodeAssertOperands, ident.Value+" expects exactly two arguments: got and want")
				return &UnitType{}
			}
			gotType := tc.checkExpression(expr.Arguments[0])
			wantType := tc.checkExpression(expr.Arguments[1])
			if gotType == nil || wantType == nil {
				return &UnitType{}
			}
			name, comparable := tc.assertOperandName(gotType)
			if !comparable {
				d := tc.addTypeDiagnostic(expr.Arguments[0], CodeAssertOperands, fmt.Sprintf("%s compares fixed-width integers, f32/f64, or Bool, got %s", ident.Value, gotType))
				d.AddHelp("compare a scalar the failure message can print; for records and views assert on a field or an element, or use assert with a Bool")
				return &UnitType{}
			}
			if !gotType.Equals(wantType) {
				d := tc.addTypeDiagnostic(expr, CodeAssertOperands, fmt.Sprintf("%s operands must have one type, got %s and %s", ident.Value, gotType, wantType))
				d.AddHelp("convert one operand explicitly; there is no implicit promotion between widths or between integers and floats")
				return &UnitType{}
			}
			tc.recordFloatWidth(ident.Token, name)
			return &UnitType{}
		}
	}

	// recv.member(args): a method call or uniform call syntax
	// (docs/spec/10-syntax.md section 13). Only the dotted form is one. An
	// index in callee position, `fs[i](x)`, is a call of the element,
	// whatever the index is: it used to be read as a method `i` of `fs`
	// when the index was a name, from before the tree told a dot from a
	// bracket, and was refused as a method call on something that has
	// none while `fs[0](x)` was a call. What that reading did run, a
	// method named in brackets after a value of a sum type, is kept for
	// the commands that ran it (checkBracketedMethodCall).
	if indexExpr, ok := expr.Function.(*ast.IndexExpression); ok {
		if methodName, ok := indexExpr.Index.(*ast.Identifier); ok {
			if indexExpr.Dot {
				return tc.checkDotCall(expr, indexExpr, methodName)
			}
			if result, isMethod := tc.checkBracketedMethodCall(expr, indexExpr, methodName); isMethod {
				return result
			}
		}
	}

	// Regular function call
	expr.CheckedBinding = ast.CallValue
	// Get the function identifier to retrieve the scheme for constraint checking
	var funcScheme *TypeScheme
	if funcIdent, ok := expr.Function.(*ast.Identifier); ok {
		if scheme, ok := tc.env.Get(funcIdent.Value); ok {
			funcScheme = scheme
		}
	}

	beforeCall := len(tc.Diagnostics())
	var funcType Type
	if signature, isSend := MessageSendCallee(expr.Function); isSend {
		// An Objective-C message send (docs/spec/92-ffi.md section 2.12):
		// the callee is objc_msgSend under the bracketed signature with the
		// receiver and selector prepended, checked below as an extern call.
		// The bracket holds a signature, which no value is indexed by, so
		// the callee is the library's form under any binding named `c`.
		markLibraryCall(expr)
		funcType = tc.checkMessageSendCallee(expr, signature)
	} else {
		// The name of the function called is not a value: a constrained
		// generic function is typed here by its scheme, and specialized
		// below once the call has met its contract
		// (checkGenericFunctionValue).
		outerCallee := tc.calleeName
		tc.calleeName, _ = expr.Function.(*ast.Identifier)
		funcType = tc.checkExpression(expr.Function)
		tc.calleeName = outerCallee
	}
	if funcType == nil {
		return nil
	}

	if accessor, ok := funcType.(*FieldAccessorType); ok {
		return tc.checkFieldAccessorInvocation(accessor.Field, expr)
	}
	// A call through a foreign function pointer (docs/spec/92-ffi.md
	// section 2.10) is checked as a call to an extern binding with the
	// annotated signature; the backend lowers it as a cast-and-call.
	var foreignFn *CFnType
	if cfn, isForeign := funcType.(*CFnType); isForeign {
		foreignFn = cfn
		funcType = &FunctionType{Parameters: cfn.Parameters, ReturnType: cfn.ReturnType}
	}
	fnType, ok := funcType.(*FunctionType)
	if !ok {
		tc.addCodedError(expr, CodeNotCallable, "attempting to call non-function type: %s", funcType)
		return nil
	}

	tc.recordDeclaredCallee(expr, funcScheme, foreignFn != nil)

	// Boundary spans (docs/spec/92-ffi.md section 2.5): in a call to an
	// extern binding, c.span_of(v) / c.span_mut_of(s) stands for two
	// consecutive parameters (c.Ptr, c.Size). paramPos maps each argument to
	// the parameter position it starts at; effectiveArgs counts positions.
	isExtern := false
	if funcIdent, ok := expr.Function.(*ast.Identifier); ok {
		isExtern = tc.externInScope(funcIdent.Value)
	}
	if foreignFn != nil {
		isExtern = true
	}
	paramPos := make([]int, len(expr.Arguments))
	effectiveArgs := 0
	spansValid := true
	for i, arg := range expr.Arguments {
		paramPos[i] = effectiveArgs
		if member, operand, isSpan := tc.BoundarySpanArgument(arg); isSpan {
			if !isExtern {
				d := tc.addTypeDiagnostic(arg, CodeExternOutsideDefinition,
					fmt.Sprintf("c.%s is only an argument to an extern binding", member))
				d.AddNote("a boundary span yields a c.Ptr, c.Size pair for the duration of one foreign call; Oak functions take the view or span itself (docs/spec/92-ffi.md section 2.5.2)")
				return nil
			}
			// The pair rule is checked before the arity, so a misplaced span
			// is reported as such rather than as a count mismatch.
			if !tc.checkBoundarySpan(arg, member, operand, fnType.Parameters, effectiveArgs) {
				spansValid = false
			}
			effectiveArgs += 2
			continue
		}
		// A C string from Oak bytes (docs/spec/92-ffi.md section 2.5.3)
		// stands for one c.String parameter of an extern binding.
		if operand, isCString := tc.CStringArgument(arg); isCString {
			if !isExtern {
				d := tc.addTypeDiagnostic(arg, CodeExternOutsideDefinition,
					"c.cstr is only an argument to an extern binding")
				d.AddNote("c.cstr(v) hands C the base pointer of a NUL-terminated view for the duration of one foreign call; Oak functions take the view itself (docs/spec/92-ffi.md section 2.5.3)")
				return nil
			}
			if !tc.checkCStringArgument(arg, operand, fnType.Parameters, effectiveArgs) {
				spansValid = false
			}
			effectiveArgs++
			continue
		}
		// An argument vector (docs/spec/92-ffi.md section 2.5.6) and an
		// out-parameter (section 2.5.7) each stand for one c.Ptr parameter
		// of an extern binding.
		if bytes, slots, isArgv := tc.ArgvArgument(arg); isArgv {
			if !isExtern {
				d := tc.addTypeDiagnostic(arg, CodeExternOutsideDefinition,
					"c.argv_of is only an argument to an extern binding")
				d.AddNote("c.argv_of(bytes, slots) forms a NUL-terminated pointer vector for the duration of one foreign call; Oak functions take the view and span themselves (docs/spec/92-ffi.md section 2.5.6)")
				return nil
			}
			if !tc.checkArgvArgument(arg, bytes, slots, fnType.Parameters, effectiveArgs) {
				spansValid = false
			}
			effectiveArgs++
			continue
		}
		if operand, isOut := tc.OutArgument(arg); isOut {
			if !isExtern {
				d := tc.addTypeDiagnostic(arg, CodeExternOutsideDefinition,
					"c.out is only an argument to an extern binding")
				d.AddNote("c.out(x) hands C the address of a local for the duration of one foreign call; Oak functions take a span or return a value (docs/spec/92-ffi.md section 2.5.7)")
				return nil
			}
			if !tc.checkOutArgument(arg, operand, fnType.Parameters, effectiveArgs) {
				spansValid = false
			}
			effectiveArgs++
			continue
		}
		effectiveArgs++
	}
	if !spansValid {
		return nil
	}

	// Check argument count. A variadic function requires at least its fixed
	// arity; every trailing argument checks against the element type.
	fixedParams := len(fnType.Parameters)
	var variadicElement Type
	if fnType.Variadic {
		fixedParams--
		if viewType, ok := fnType.Parameters[fixedParams].(*ArrayType); ok {
			variadicElement = viewType.ElementType
		}
		if len(expr.Arguments) < fixedParams {
			tc.addError(expr, "function expects at least %d arguments, got %d", fixedParams, len(expr.Arguments))
			tc.noteBuiltinNamedCallee(expr)
			return nil
		}
	} else if effectiveArgs != len(fnType.Parameters) {
		tc.addCodedError(expr, CodeArgumentCount, "function expects %d arguments, got %d", len(fnType.Parameters), effectiveArgs)
		tc.noteBuiltinNamedCallee(expr)
		return nil
	}

	// Infer one substitution while checking arguments. Generic parameters are
	// unified first; ordinary Oak assignability remains the fallback for concrete
	// types (for example, numeric widening).
	argTypes := make([]Type, len(expr.Arguments))
	// parameterTypes are the types the arguments are held to, as the
	// function declares them: an argument that does not return stands
	// where a value of that type would, under what the whole call binds
	// (never_flow.go).
	parameterTypes := make([]Type, len(expr.Arguments))
	bindings := make(Substitution)
	unifier := NewUnifier()
	validCall := !tc.hasErrorsSince(beforeCall)
	beforeArguments := len(tc.Diagnostics())
	for i, arg := range expr.Arguments {
		if _, _, isSpan := tc.BoundarySpanArgument(arg); isSpan {
			// Validated in the pre-pass above; it stands for the pair.
			argTypes[i] = &CType{Name: "Ptr"}
			continue
		}
		if _, isCString := tc.CStringArgument(arg); isCString {
			// Validated in the pre-pass above; it stands for a c.String.
			argTypes[i] = &CType{Name: "String"}
			continue
		}
		if _, _, isArgv := tc.ArgvArgument(arg); isArgv {
			// Validated in the pre-pass above; it stands for a c.Ptr.
			argTypes[i] = &CType{Name: "Ptr"}
			continue
		}
		if _, isOut := tc.OutArgument(arg); isOut {
			// Validated in the pre-pass above; it stands for a c.Ptr.
			argTypes[i] = &CType{Name: "Ptr"}
			continue
		}
		pos := paramPos[i]
		var parameterType Type
		if fnType.Variadic && pos >= fixedParams {
			if variadicElement == nil {
				continue
			}
			parameterType = variadicElement
		} else {
			parameterType = fnType.Parameters[pos]
		}
		parameterTypes[i] = parameterType
		expectedType := bindings.Apply(parameterType)
		argType, held := tc.receiverType(arg, expectedType)
		if !held {
			argType = tc.checkExpression(arg, expectedType)
		}
		if argType == nil {
			validCall = false
			continue
		}
		if _, wantsBuffer := expectedType.(*BufferType); wantsBuffer && isExtern {
			// A custody transition moves the buffer (docs/spec/92-ffi.md
			// section 2.8.5): the argument is the binding itself.
			if !isBufferPath(arg) {
				tc.addError(arg, "a custody transition takes the Buffer binding itself (or a record's Buffer field), not an expression")
				validCall = false
				continue
			}
		} else if tc.rejectBufferValue(arg, argType, "passed as an argument") {
			validCall = false
			continue
		}
		argTypes[i] = argType

		if argSub := unifier.Unify(expectedType, argType); argSub != nil {
			merged, compatible := mergeMonomorphicBindings([]Substitution{bindings, argSub})
			if !compatible {
				validCall = false
				tc.addError(expr.Arguments[i], "argument %d conflicts with an earlier type specialization", i+1)
				continue
			}
			// Unification discovers generic equations; it does not authorize
			// value flow. Recheck the substituted concrete types through the
			// same directional boundary as non-generic arguments.
			resolvedArgument := merged.Apply(argType)
			resolvedExpected := merged.Apply(expectedType)
			if !tc.isAssignable(resolvedArgument, resolvedExpected) {
				validCall = false
				tc.addCodedError(expr.Arguments[i], CodeTypeMismatch, "argument %d: expected %s, got %s", i+1, resolvedExpected, resolvedArgument)
				continue
			}
			bindings = merged
			continue
		}

		if !tc.isAssignable(argType, expectedType) {
			validCall = false
			tc.addCodedError(expr.Arguments[i], CodeTypeMismatch, "argument %d: expected %s, got %s", i+1, expectedType, argType)
		}
	}
	if tc.hasErrorsSince(beforeArguments) {
		validCall = false
	}

	if funcScheme != nil && len(funcScheme.Constraints) > 0 {
		before := len(tc.Diagnostics())
		tc.checkFunctionConstraintBindings(funcScheme, bindings, expr)
		if tc.hasErrorsSince(before) {
			validCall = false
		}
	}

	// A satisfied call to a constrained generic specializes it for emission
	// and is rewritten to the instantiation (typechecker/genericfn.go).
	if validCall && funcScheme != nil && len(funcScheme.Constraints) > 0 {
		if funcIdent, ok := expr.Function.(*ast.Identifier); ok {
			if template, isTemplate := tc.templateInScope(funcIdent.Value); isTemplate {
				tc.specializeConstrainedCall(expr, template, funcScheme, bindings)
			}
		}
	}

	// Commit every tagged variable participating in this direct or indirect
	// use only after the entire call, including constraints, succeeds.
	if validCall {
		tc.stageMonomorphicBindings(bindings)
	}

	for i, arg := range expr.Arguments {
		if parameterTypes[i] != nil {
			tc.noteNeverArgument(arg, argTypes[i], bindings.Apply(parameterTypes[i]))
			tc.refuseUnitArgument(arg, bindings.Apply(parameterTypes[i]))
		}
	}

	result = bindings.Apply(fnType.ReturnType)
	if _, returnsBuffer := result.(*BufferType); returnsBuffer && isExtern {
		// A custody transition's result is the moved buffer under its new
		// name: the call stands only as a Buffer declaration's initializer
		// (docs/spec/92-ffi.md section 2.8.5).
		if tc.custodyInitializer != ast.Expression(expr) {
			tc.addError(expr, "a custody transition initializes a Buffer binding: d: %s = %s(...)", result, expr.Function.String())
			return nil
		}
		tc.custodyInitializer = nil
	}
	if len(tc.globalIndexNames) > 0 && tc.isProgramCall(expr) {
		tc.killFacts(tc.globalIndexNames)
	}
	return result
}

// reinterpretScalars are the element types a scalar view may have.
var reinterpretScalars = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
	"f32": true, "f64": true,
}

// checkReinterpretCast checks the declared layout before reinterpreting a
// record view or span as scalars (docs/spec/50-borrowing.md section 8d).
// Density includes the stride between consecutive records. The declared
// alignment or an explicit borrow alignment must support the target scalar.
func (tc *TypeChecker) checkReinterpretCast(callee *ast.Identifier, targetSyntax ast.Expression, expr *ast.InvocationExpression) Type {
	name := callee.Value
	if len(expr.Arguments) != 1 {
		tc.addCodedError(expr, CodeArgumentCount, "%s expects exactly one argument", name)
		return nil
	}
	target := tc.parseTypeExpression(targetSyntax)
	prim, isPrim := target.(*PrimitiveType)
	if target == nil || !isPrim || !reinterpretScalars[prim.Name] {
		tc.addError(targetSyntax, "%s: the target is a fixed-width integer or floating-point type, got %s", name, targetSyntax.String())
		return nil
	}
	if tc.refinedReinterpretTarget(name, targetSyntax, prim) {
		return nil
	}
	srcType := tc.checkExpression(expr.Arguments[0])
	if srcType == nil {
		return nil
	}
	arr, isArray := srcType.(*ArrayType)
	switch {
	case !isArray || (!arr.IsSlice && !arr.IsSpan):
		tc.addError(expr.Arguments[0], "%s requires a view or span of records, got %s", name, srcType)
		return nil
	case name == "view_as" && !arr.IsSlice:
		tc.addError(expr.Arguments[0], "view_as takes a read-only view []R; span_as takes a span")
		return nil
	case name == "span_as" && !arr.IsSpan:
		tc.addError(expr.Arguments[0], "span_as takes a writable span [*]R; view_as takes a view")
		return nil
	}
	record, isRecord := arr.ElementType.(*RecordType)
	if !isRecord {
		tc.addError(expr.Arguments[0], "%s reinterprets a view of records, got a view of %s", name, arr.ElementType)
		return nil
	}
	if !tc.checkOpaqueProjection(expr.Token, record.Name, expr, "reinterpret") {
		return nil
	}
	shape, declared := tc.recordDeclaration(record.Name)
	if !declared || len(shape.FieldOrder) == 0 {
		tc.addError(expr.Arguments[0], "%s[%s] requires a declared record with fields", name, prim.Name)
		return nil
	}
	scalar := semir.FieldRepresentations[prim.Name]
	fields := make([]semir.RecordFieldRepresentation, 0, len(shape.FieldOrder))
	for _, field := range shape.FieldOrder {
		typ := record.Fields[field.Name]
		elements := int64(1)
		if array, ok := typ.(*ArrayType); ok && !array.IsSlice && !array.IsSpan && array.Length > 0 {
			typ = array.ElementType
			elements = array.Length
		}
		element, ok := typ.(*PrimitiveType)
		if !ok || normalizePrimitiveName(element.Name) != normalizePrimitiveName(prim.Name) {
			tc.addError(expr.Arguments[0], "%s[%s]: field %s of %s is %s; a scalar view needs every field to be %s or a fixed array of %s", name, prim.Name, field.Name, record.Name, record.Fields[field.Name], prim.Name, prim.Name)
			return nil
		}
		if tc.refinedReinterpretField(name, prim, expr.Arguments[0], record, field.Name, element) {
			return nil
		}
		if elements > int64(^uint32(0)/scalar.Size) {
			tc.addError(expr.Arguments[0], "%s[%s]: field %s of %s exceeds the record layout size limit", name, prim.Name, field.Name, record.Name)
			return nil
		}
		if field.Align != 0 && field.Align < scalar.Alignment {
			tc.addError(expr.Arguments[0], "%s[%s]: alignment of field %s is below the scalar alignment %d", name, prim.Name, field.Name, scalar.Alignment)
			return nil
		}
		fields = append(fields, semir.RecordFieldRepresentation{
			Name: field.Name, Size: uint32(elements) * scalar.Size, Alignment: max(scalar.Alignment, field.Align),
		})
	}
	spec := semir.RecordLayoutSpec{}
	if shape.Layout != nil {
		spec = semir.RecordLayoutSpec(*shape.Layout)
	}
	layout, err := semir.RecordLayoutWithSpec(fields, spec)
	if err != nil {
		tc.addError(expr.Arguments[0], "%s[%s]: %s requires contiguous scalar storage: %v", name, prim.Name, record.Name, err)
		return nil
	}
	if err := semir.CheckNoPadding(layout); err != nil {
		tc.addError(expr.Arguments[0], "%s[%s]: %s is %d bytes under its declared layout, %d more than its %s scalars: %v", name, prim.Name, record.Name, layout.Size, scalarViewPadding(layout), prim.Name, err)
		return nil
	}
	if max(layout.Alignment, arr.Align) < scalar.Alignment {
		tc.addError(expr.Arguments[0], "%s[%s]: %s does not guarantee scalar alignment %d", name, prim.Name, record.Name, scalar.Alignment)
		return nil
	}
	count := int64(layout.Size / scalar.Size)
	if tc.reinterpretFactors == nil {
		tc.reinterpretFactors = make(map[tokenKey]Reinterpretation)
	}
	tc.reinterpretFactors[positionKey(expr.Token)] = Reinterpretation{Factor: count, Element: prim.Name, Record: record.Name, target: targetSyntax}
	// The call is the builtin's under its plain name too: the callee was
	// the name applied to a type when the binding was reset, and every
	// stage behind the checker reads the binding and not the spelling.
	expr.Function = &ast.Identifier{Token: callee.Token, Value: name}
	expr.CheckedBinding = ast.CallIntrinsic
	return &ArrayType{Length: -1, IsSlice: name == "view_as", IsSpan: name == "span_as", ElementType: prim}
}

// Reinterpretation is what the backend needs of a view_as/span_as call:
// the nominal source record, target scalar and scalar count per record.
type Reinterpretation struct {
	Factor  int64
	Element string // underlying Oak scalar name
	Record  string
	// target is the target type as the program wrote it. The call is
	// respelled without it, so a check of the tree this check leaves is
	// handed it here (checked_program.go).
	target ast.Expression
}

// ReinterpretationAt reports the reinterpretation recorded for the
// view_as/span_as call at tok when it was checked.
func (tc *TypeChecker) ReinterpretationAt(tok token.Token) (Reinterpretation, bool) {
	r, ok := tc.reinterpretFactors[positionKey(tok)]
	return r, ok
}

// checkPrimitiveConstructor checks if an invocation is a primitive type constructor
// (e.g., u32(x), u64(y)) and returns the target type if valid
// argumentCountSite is where a constructor or a conversion called with the
// wrong number of arguments is reported: at the first argument when there
// is one, else at the call. `u32()` has no argument to point at, and was
// reported with no node, and so with no position.
func argumentCountSite(args []ast.Expression, call *ast.InvocationExpression) ast.Node {
	if len(args) > 0 {
		return args[0]
	}
	if call != nil {
		return call
	}
	return nil
}

func (tc *TypeChecker) checkPrimitiveConstructor(typeName string, args []ast.Expression, call *ast.InvocationExpression) Type {
	switch typeName {
	case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64",
		"int", "uint", "ptr", "uptr", "byte", "rune", "f32", "f64",
		"f16", "bf16", "f8e4m3", "f8e5m2":
	default:
		return nil
	}

	// Constructors take exactly one argument
	if len(args) != 1 {
		tc.addCodedError(argumentCountSite(args, call), CodeArgumentCount, "primitive constructor %s expects 1 argument, got %d", typeName, len(args))
		return nil
	}

	if IsFloatName(typeName) || IsStorageFloatName(typeName) {
		return tc.checkFloatConstructor(typeName, args[0], call)
	}

	// Check if argument is an integer literal (untyped)
	if intLit, ok := args[0].(*ast.IntegerLiteral); ok {
		// The constructor types the literal (typechecker/int_default.go).
		tc.typedByContext(intLit.Token)
		// Check if literal fits in target type
		if !tc.literalFits(intLit, typeName) {
			tc.addCodedError(intLit, CodeLiteralRange, "literal %s does not fit in type %s", intLit.Token.Literal, typeName)
			return nil
		}
		// Literal fits - return target type
		return &PrimitiveType{Name: typeName}
	}

	// Check argument type for typed values
	argType := tc.checkExpression(args[0])
	if argType == nil {
		return nil
	}

	// A matching c.* value converts back explicitly along the invertible
	// rows of the conversion table (docs/spec/92-ffi.md section 2.2).
	if cConversionToOak(typeName, argType) {
		return &PrimitiveType{Name: typeName}
	}

	// Untyped arithmetic over literals infers against the constructed type
	// (the same expected-type threading literals get elsewhere).
	if argPrimitive, isPrimitive := argType.(*PrimitiveType); isPrimitive && argPrimitive.Name == "int" {
		rechecked := tc.checkExpression(args[0], &PrimitiveType{Name: typeName})
		if rechecked != nil {
			argType = rechecked
		}
	}

	// Check if argument is a primitive type
	argPrim, ok := argType.(*PrimitiveType)
	// An integer constructor takes an integer. A floating-point operand
	// moves to an integer type through the named conversions only
	// (docs/spec/20-types.md section 11.3.4). The call keeps the
	// constructor's type, so the one mistake is reported once.
	if ok && (IsFloatName(argPrim.Name) || IsStorageFloatName(argPrim.Name)) {
		tc.rejectFloatOperandOfIntegerConstructor(typeName, argPrim.Name, args[0])
		return &PrimitiveType{Name: typeName}
	}
	// The widening rule below ranges over the machine integers (section
	// 11.1); a primitive it does not know would read there as an unsigned
	// integer of no width, which widens into every type.
	if !ok || tc.FixedWidthName(argPrim.Name) == "" {
		tc.addError(args[0], "primitive constructor %s requires a primitive integer argument, got %s", typeName, argType)
		return nil
	}

	// Normalize aliases for widening check
	normalizedTarget := typeName
	if typeName == "byte" {
		normalizedTarget = "u8"
	} else if typeName == "rune" {
		normalizedTarget = "u32"
	}

	// Check if widening is valid (same signedness, source is narrower or equal)
	if !tc.isValidWidening(argPrim.Name, normalizedTarget) {
		// The hint names only spellings the checker admits: narrowing within one
		// signedness has the trunc/saturating/checked forms; the same-width
		// cross-sign case has bits; a cross-sign change of width has neither
		// directly and goes through a same-signedness step first.
		crossSign := (argPrim.Name[0] == 'i') != (normalizedTarget[0] == 'i')
		sameWidth := tc.getTypeWidth(argPrim.Name) == tc.getTypeWidth(normalizedTarget)
		hint := ""
		switch {
		case !crossSign:
			hint = fmt.Sprintf("narrowing is explicit: %s_trunc_%s(x) wraps, %s_saturating_%s(x) clamps, %s_checked_%s(x) returns Result", typeName, argPrim.Name, typeName, argPrim.Name, typeName, argPrim.Name)
		case sameWidth:
			hint = fmt.Sprintf("a same-width change of signedness is explicit: %s_bits_%s(x) reinterprets the bits", typeName, argPrim.Name)
		default:
			hint = "a change of signedness is explicit: reinterpret at one width with {target}_bits_{source} and narrow or widen within one signedness"
		}
		tc.addCodedError(args[0], CodeConversion, "cannot widen %s to %s (must be same signedness and source must be narrower or equal); %s", argPrim.Name, typeName, hint)
		return nil
	}

	// Return the target type (preserve alias name if used)
	return &PrimitiveType{Name: typeName}
}

// literalFits checks whether an integer literal node fits the given primitive
// type; a wide literal (above 2^63 - 1, `IntegerLiteral.Wide`) fits only the
// unsigned types of 64 bits or more — `uint`/`uptr` when the configured data
// model makes them 64 bits. Transliterated in
// spec/lean/Oak/LiteralFitRefinement.lean (`literalFits`), which proves the
// decision equal to membership in the type's range
// (docs/spec/25-type-inference.md §3a); typechecker/literal_fit_refinement_test.go
// pins this text to that table.
func (tc *TypeChecker) literalFits(lit *ast.IntegerLiteral, typeName string) bool {
	if lit.Wide {
		switch tc.machineSizedName(typeName) {
		case "u64", "u128":
			return true
		}
		return false
	}
	return tc.literalFitsInType(lit.Value, typeName)
}

// machineSizedName resolves the aliases (`byte`, `rune`) and the machine-sized
// types (`int`, `uint`, `ptr`, `uptr`) to the fixed-width type of the
// configured data model — docs/spec/20-types.md §11: their widths are
// supplied by the target (`target.Target.DataModel`, 90-backend.md §2a). Every
// other name is returned as is. (`resolve` in Oak.LiteralFitRefinement.)
func (tc *TypeChecker) machineSizedName(typeName string) string {
	switch typeName {
	case "byte":
		return "u8"
	case "rune":
		return "u32"
	case "int":
		if tc.intSize == 32 {
			return "i32"
		}
		return "i64"
	case "uint":
		if tc.intSize == 32 {
			return "u32"
		}
		return "u64"
	case "ptr":
		if tc.ptrSize == 32 {
			return "i32"
		}
		return "i64"
	case "uptr":
		if tc.ptrSize == 32 {
			return "u32"
		}
		return "u64"
	}
	return typeName
}

// literalFitsInType checks if an integer literal value fits in the given
// primitive type (`literalFitsInType` in Oak.LiteralFitRefinement).
func (tc *TypeChecker) literalFitsInType(value int64, typeName string) bool {
	switch tc.machineSizedName(typeName) {
	case "u8":
		return value >= 0 && value <= 255
	case "u16":
		return value >= 0 && value <= 65535
	case "u32":
		return value >= 0 && value <= 4294967295
	case "u64", "u128":
		return value >= 0 // u64 and u128 hold any non-negative int64
	case "i8":
		return value >= -128 && value <= 127
	case "i16":
		return value >= -32768 && value <= 32767
	case "i32":
		return value >= -2147483648 && value <= 2147483647
	case "i64":
		return true // i64 can hold any int64
	default:
		return false
	}
}

// isValidWidening checks if widening from sourceType to targetType is valid
// Widening is valid if:
// - Both types have the same signedness (both signed or both unsigned)
// - Source type is narrower than or equal to target type
func (tc *TypeChecker) isValidWidening(sourceType, targetType string) bool {
	// Normalize aliases
	if sourceType == "byte" {
		sourceType = "u8"
	} else if sourceType == "rune" {
		sourceType = "u32"
	}
	if targetType == "byte" {
		targetType = "u8"
	} else if targetType == "rune" {
		targetType = "u32"
	}

	// A lossless cross-sign conversion is a valid explicit widening: an
	// unsigned source fits any strictly wider signed target.
	if !tc.isSignedType(sourceType) && tc.isSignedType(targetType) {
		return tc.getTypeWidth(sourceType) < tc.getTypeWidth(targetType)
	}

	// Check signedness using helper function
	sourceSigned := tc.isSignedType(sourceType)
	targetSigned := tc.isSignedType(targetType)
	if sourceSigned != targetSigned {
		return false
	}

	// Get widths
	sourceWidth := tc.getTypeWidth(sourceType)
	targetWidth := tc.getTypeWidth(targetType)

	// Source must be narrower than or equal to target
	return sourceWidth <= targetWidth
}

// getTypeWidth returns the bit width of a primitive type
// For platform types, assumes 64-bit platform (can be made configurable later)
func (tc *TypeChecker) getTypeWidth(typeName string) int {
	// Normalize aliases
	if typeName == "byte" {
		typeName = "u8"
	} else if typeName == "rune" {
		typeName = "u32"
	}
	switch typeName {
	case "u8", "i8":
		return 8
	case "u16", "i16":
		return 16
	case "u32", "i32":
		return 32
	case "u64", "i64":
		return 64
	case "u128":
		return 128
	case "int", "uint":
		// Platform types: use configured int size
		return tc.intSize
	case "ptr", "uptr":
		// Platform types: use configured ptr size
		return tc.ptrSize
	default:
		return 0
	}
}

// isSignedType checks if a type is signed
func (tc *TypeChecker) isSignedType(typeName string) bool {
	// Normalize aliases
	if typeName == "byte" {
		typeName = "u8"
	} else if typeName == "rune" {
		typeName = "u32"
	}
	// Fixed-width types
	if len(typeName) >= 2 && typeName[0] == 'i' {
		return true
	}
	if len(typeName) >= 2 && typeName[0] == 'u' {
		return false
	}
	// Platform types
	switch typeName {
	case "int", "ptr":
		return true
	case "uint", "uptr":
		return false
	}
	return false
}

// checkNarrowingFunction checks if an invocation is a narrowing function
// (e.g., u8_trunc_u32(x), u8_checked_u32(x), u8_saturating_u32(x))
// Pattern: {target}_{operation}_{source}
// Operations: trunc, checked, saturating
func (tc *TypeChecker) checkNarrowingFunction(funcName string, args []ast.Expression, call *ast.InvocationExpression) Type {
	// Parse function name: target_operation_source
	// Examples: u8_trunc_u32, u16_checked_u64, i8_saturating_i32
	targetType, operation, sourceType, ok := splitNarrowingFunctionName(funcName)
	if !ok {
		return nil // Not a narrowing function
	}

	// Validate that target and source are primitive types
	primitiveTypes := map[string]bool{
		"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
		"i8": true, "i16": true, "i32": true, "i64": true,
	}
	targetFloat := IsFloatName(targetType) || IsStorageFloatName(targetType)
	sourceFloat := IsFloatName(sourceType) || IsStorageFloatName(sourceType)
	if (!primitiveTypes[targetType] && !targetFloat) || (!primitiveTypes[sourceType] && !sourceFloat) {
		return nil
	}

	// Validate operation. `bits` is the same-width cross-sign
	// reinterpretation (two's complement bit pattern, total): the explicit
	// path between u32 and i32 that widening/narrowing deliberately lack.
	// `round` belongs to the floating-point rows (section 11.3.4).
	validOperations := map[string]bool{
		"trunc":      true,
		"checked":    true,
		"saturating": true,
		"bits":       true,
		"round":      true,
	}
	if !validOperations[operation] {
		return nil
	}

	// Narrowing functions take exactly one argument
	if len(args) != 1 {
		tc.addCodedError(argumentCountSite(args, call), CodeArgumentCount, "narrowing function %s expects 1 argument, got %d", funcName, len(args))
		return nil
	}

	if targetFloat || sourceFloat {
		return tc.checkFloatConversion(funcName, targetType, operation, sourceType, args[0], call)
	}
	if operation == "round" {
		tc.addCodedError(args[0], CodeConversion, "%s: round converts to a floating-point type; integers narrow with trunc, saturating, or checked", funcName)
		return nil
	}

	// Check the pair against the operation's own rule: narrowing ops need
	// a strictly wider same-signedness source; bits needs the same width
	// and opposite signedness.
	if operation == "bits" {
		sameWidth := tc.getTypeWidth(sourceType) == tc.getTypeWidth(targetType)
		crossSign := (sourceType[0] == 'i') != (targetType[0] == 'i')
		if !sameWidth || !crossSign {
			tc.addCodedError(args[0], CodeConversion, "invalid reinterpretation: %s_bits_%s requires the same width and opposite signedness", targetType, sourceType)
			return nil
		}
	} else if !tc.isValidNarrowing(sourceType, targetType) {
		tc.addCodedError(args[0], CodeConversion, "invalid narrowing: cannot narrow %s to %s (must be same signedness and source must be wider)", sourceType, targetType)
		return nil
	}

	// Check argument type matches source type, inferring untyped literals
	// against it.
	sourcePrim := &PrimitiveType{Name: sourceType}
	argType := tc.checkExpression(args[0], sourcePrim)
	if argType == nil {
		return nil
	}

	argPrim, ok := argType.(*PrimitiveType)
	if !ok || normalizePrimitiveName(argPrim.Name) != sourceType {
		tc.addError(args[0], "narrowing function %s expects argument of type %s, got %s", funcName, sourceType, argType)
		return nil
	}

	// Return type depends on operation
	if operation == "checked" {
		// Checked operations return Result[target, Overflow], of the
		// program's Result and Overflow (checked_forms.go).
		return tc.checkedFormType(call, funcName, &PrimitiveType{Name: targetType})
	}

	// Trunc and saturating return the target type directly
	return &PrimitiveType{Name: targetType}
}

// checkCastableConstructor checks if an invocation is a Castable constructor
// (e.g., string(x), byte(x)) where x implements Castable[target]
// Castable[T]: interface = fn (self) into() -> T
func (tc *TypeChecker) checkCastableConstructor(typeName string, args []ast.Expression, call *ast.InvocationExpression) Type {
	// Check if it's a type that supports Castable constructors
	castableTypes := map[string]bool{
		"string": true,
		"byte":   true, // byte is alias for u8
	}
	if !castableTypes[typeName] {
		return nil // Not a Castable constructor
	}

	// Constructors take exactly one argument
	if len(args) != 1 {
		tc.addCodedError(argumentCountSite(args, call), CodeArgumentCount, "Castable constructor %s expects 1 argument, got %d", typeName, len(args))
		return nil
	}

	// Check argument type
	argType := tc.checkExpression(args[0])
	if argType == nil {
		return nil
	}

	// Determine target type
	var targetType Type
	if typeName == "string" {
		targetType = &StringType{}
	} else if typeName == "byte" {
		targetType = &PrimitiveType{Name: "u8"}
	} else {
		return nil
	}

	// Check if argument type implements Castable[targetType]
	// For now, we'll check if the type has an `into()` method that returns the target type
	// In a full implementation, we'd check for the Castable interface constraint
	if !tc.implementsCastable(argType, targetType) {
		tc.addError(args[0], "type %s does not implement Castable[%s] (missing into() method)", argType, typeName)
		return nil
	}

	return targetType
}

// implementsCastable checks if a type implements Castable[T]
// Castable[T]: interface = fn (self) into() -> T
func (tc *TypeChecker) implementsCastable(argType, targetType Type) bool {
	// String implements Castable[string] (identity conversion)
	if _, ok := argType.(*StringType); ok {
		if _, ok := targetType.(*StringType); ok {
			return true
		}
	}

	// Check if the argument type has an `into()` method that returns the target type
	// This is a structural check: the type must have a method `into()` -> targetType
	var typeName string
	switch t := argType.(type) {
	case *ADTType:
		typeName = t.Name
	case *PrimitiveType:
		// Primitive types don't have methods
		return false
	case *RecordType:
		// Record types don't have methods (yet)
		return false
	default:
		return false
	}

	// Look up the `into()` method on the argument type
	methodKey := fmt.Sprintf("%s::into", typeName)
	methodScheme, ok := tc.env.Get(methodKey)
	if !ok {
		// Method not found - type doesn't implement Castable
		return false
	}

	// Instantiate the method scheme to get the actual method type
	unifier := NewUnifier()
	methodType := Instantiate(methodScheme, unifier)
	fnType, ok := methodType.(*FunctionType)
	if !ok {
		// Method is not a function type - invalid
		return false
	}

	// Check that the method takes no arguments (just self) and returns targetType
	if len(fnType.Parameters) != 0 {
		// Method should take no arguments (self is implicit in method call)
		return false
	}

	// Check that return type matches target type
	return fnType.ReturnType.Equals(targetType)
}

// splitNarrowingFunctionName parses a narrowing function name into (target, operation, source)
// without allocating. Returns ok=false if the name doesn't match the pattern.
func splitNarrowingFunctionName(name string) (target, operation, source string, ok bool) {
	// Pattern: {target}_{operation}_{source}
	// Examples: u8_trunc_u32, u16_checked_u64, i8_saturating_i32

	// Find the last underscore (separates operation and source)
	lastUnderscore := -1
	for i := len(name) - 1; i >= 0; i-- {
		if name[i] == '_' {
			lastUnderscore = i
			break
		}
	}
	if lastUnderscore == -1 {
		return "", "", "", false
	}

	source = name[lastUnderscore+1:]
	remaining := name[:lastUnderscore]

	// Find the first underscore (separates target and operation)
	firstUnderscore := -1
	for i := 0; i < len(remaining); i++ {
		if remaining[i] == '_' {
			firstUnderscore = i
			break
		}
	}
	if firstUnderscore == -1 {
		return "", "", "", false
	}

	target = remaining[:firstUnderscore]
	operation = remaining[firstUnderscore+1:]

	return target, operation, source, true
}

// isValidNarrowing checks if narrowing from sourceType to targetType is valid
// Narrowing is valid if:
// - Both types have the same signedness (both signed or both unsigned)
// - Source type is wider than target type
func (tc *TypeChecker) isValidNarrowing(sourceType, targetType string) bool {
	// Check signedness
	sourceSigned := sourceType[0] == 'i'
	targetSigned := targetType[0] == 'i'
	if sourceSigned != targetSigned {
		return false
	}

	// Get widths
	sourceWidth := tc.getTypeWidth(sourceType)
	targetWidth := tc.getTypeWidth(targetType)

	// Source must be wider than target (not equal)
	return sourceWidth > targetWidth
}

// checkMethodCall type checks a method call: recv.method(args)
// checkDotCall resolves recv.name(args) (docs/spec/10-syntax.md section
// 13). A method declared for an ADT receiver wins. Otherwise the form is
// uniform call syntax: name must be a function visible at the call site or
// an exported function of the package that declares the receiver's type,
// and the call is rewritten in place into name(recv, args...), an ordinary
// invocation for every later phase. Fields are never callable this way,
// and nothing is dispatched at run time: the callee is fixed here.
func (tc *TypeChecker) checkDotCall(expr *ast.InvocationExpression, access *ast.IndexExpression, member *ast.Identifier) Type {
	recvType := tc.checkExpression(access.Left)
	if recvType == nil {
		return nil
	}
	if adt, isADT := recvType.(*ADTType); isADT {
		if key := fmt.Sprintf("%s::%s", adt.Name, member.Value); func() bool { _, declared := tc.env.Get(key); return declared }() {
			// Record the resolution for the backend: the call stays in its
			// dotted shape (the receiver is not an argument), and codegen
			// lowers it to the method's C function. A method that a body
			// declares has none (method_lowering.go).
			if scheme, bound := tc.env.Get(key); bound {
				tc.refuseBodyMethodCall(scheme)
			}
			expr.ResolvedMethod = key
			return tc.checkMethodCall(access.Left, member.Value, expr.Arguments)
		}
	}
	if record, isRecord := recvType.(*RecordType); isRecord {
		if _, isField := record.Fields[member.Value]; isField {
			tc.addCodedError(member, CodeNotCallable, "%s is a field of %s, not a function: uniform call syntax never reads a field (docs/spec/10-syntax.md section 13); bind the field and call the value", member.Value, record.DisplayName())
			return nil
		}
	}
	callee, found := tc.uniformCallee(recvType, member)
	if !found {
		// The label names the function the call is a call of, and nothing
		// binds it: the plain call `name(recv, ...)` the form stands for is
		// refused as an undefined name, and so is this one
		// (docs/spec/10-syntax.md section 13, rule 4).
		reported := len(tc.Diagnostics())
		tc.addCodedError(member, CodeUndefinedName, "no method or function %s for %s: uniform call syntax needs a function %s visible here or exported by the package declaring %s (docs/spec/10-syntax.md section 13)", member.Value, recvType, member.Value, recvType)
		tc.noteLibraryNameTaken(access.Left, member, reported)
		return nil
	}
	expr.Function = &ast.Identifier{Token: member.Token, Value: callee}
	expr.Arguments = append([]ast.Expression{access.Left}, expr.Arguments...)
	// The receiver is the call's first argument now, and its type is in
	// hand (receiver.go).
	outer := tc.receiver
	tc.receiver = tc.checkedReceiver(access.Left, recvType)
	defer func() { tc.receiver = outer }()
	return tc.checkInvocationExpression(expr)
}

// noteLibraryNameTaken says, on the diagnostic reported since the list was
// reported entries long, why `arm64.rev32(x)` was not read as a call of
// the compiler-known library: the name before the dot is one the program
// declares, a record type or a binding, and a declaration takes a
// library's name where it is in scope (docs/spec/92-ffi.md section 2,
// docs/spec/83-modules.md section 3.4). Without the note the refusal reads
// as if the library lacked the member.
func (tc *TypeChecker) noteLibraryNameTaken(receiver ast.Expression, member *ast.Identifier, reported int) {
	base, named := receiver.(*ast.Identifier)
	all := tc.Diagnostics()
	if !named || member == nil || !CompilerKnownLibrary(base.Value) || len(all) <= reported {
		return
	}
	all[len(all)-1].AddNote(fmt.Sprintf("%s is a declaration of the program here, and a declaration takes the name of the compiler-known library %s where it is in scope: %s.%s is no call of the library (docs/spec/92-ffi.md section 2)", base.Value, base.Value, base.Value, member.Value))
}

// checkBracketedMethodCall types `s[weight](x)` where s is a value of a
// sum type that declares the method weight, and reports false for every
// other callee written with brackets, which is an index
// (docs/spec/10-syntax.md section 13).
//
// The checker and the interpreter read any name in brackets in callee
// position as a method, from before the tree told a dot from a bracket.
// For this one shape the reading worked: `oak vet` accepted the call, a
// session and `oak prove` ran the method, and no compiled lane lowered it,
// so a build stopped in the C compiler on a marker. A sum type has no
// elements, so the shape is no index either. Whether it is a form is not
// settled. Until it is, the commands that ran it run it, and it is refused
// for the compiled lanes (SetCompiledLaneChecks, docs/spec/90-backend.md
// section 5b) as the index it is written as, so that `oak vet` agrees with
// `oak build`.
func (tc *TypeChecker) checkBracketedMethodCall(expr *ast.InvocationExpression, access *ast.IndexExpression, member *ast.Identifier) (Type, bool) {
	recvType := tc.checkExpression(access.Left)
	if recvType == nil {
		return nil, true
	}
	adt, isSum := recvType.(*ADTType)
	if !isSum {
		return nil, false
	}
	key := fmt.Sprintf("%s::%s", adt.Name, member.Value)
	if _, declared := tc.env.Get(key); !declared {
		return nil, false
	}
	before := len(tc.Diagnostics())
	// The call is left as it is written, with no method recorded on it,
	// which is how it was left: the interpreter finds the method by the
	// value's type (evaluator.go), and every analysis after the checker
	// sees the call it saw.
	result := tc.checkMethodCall(access.Left, member.Value, expr.Arguments)
	if tc.CompiledLaneChecks() && !tc.hasErrorsSince(before) {
		d := tc.addTypeDiagnostic(access, CodeNotIndexable, fmt.Sprintf("index expression not supported for type: %s", recvType))
		d.AddNote(fmt.Sprintf("a name in brackets is an index for the compiled lanes, and %s has no elements; a command that generates no code calls the method %s, as it did before a bracket was told from a dot, and whether that is a form is not settled (docs/spec/10-syntax.md section 13, docs/spec/90-backend.md section 5b)", recvType, member.Value))
		d.AddHelp(fmt.Sprintf("write the method call with a dot: .%s(...)", member.Value))
		tc.noteCompiledLaneRefusal(d)
	}
	return result, true
}

// uniformCallee names the function recv.name(...) calls: the function an
// identifier of the label's spelling names at the call (the function's own
// binders, the enclosing package's functions, a selective or an open
// import, the prelude), else the exported function name of the package
// that declares the receiver's named type, under its internal name.
// Unexported functions of other packages are not reachable: the same `pub`
// boundary as a qualified call.
func (tc *TypeChecker) uniformCallee(recvType Type, member *ast.Identifier) (string, bool) {
	name := member.Value
	// A generic function whose signature applies a generic type to its own
	// parameters (get[T]: (b: Box[T]): T) has no type to bind before it is
	// instantiated: it is visible as a template.
	visible := func(callee string) bool {
		if _, bound := tc.env.Get(callee); bound {
			return true
		}
		_, isTemplate := tc.templateInScope(callee)
		return isTemplate
	}
	site := tc.packageOf(member.Token)
	if _, elaborated := tc.packageRenames[tc.rootPackage]; site == "" && elaborated {
		// Syntax that carries no package in a program of packages is the
		// compiler's own, written for the root.
		site = tc.rootPackage
	}
	if callee := tc.labelSpelling(site, name, visible); visible(callee) && tc.namedIn(site, callee, name) {
		return callee, true
	}
	typeName := ""
	switch t := recvType.(type) {
	case *RecordType:
		typeName = t.Name
		// An instance of a generic record is declared where its template
		// is. Its symbol (Box_i32 under the package's prefix) is not a
		// package-qualified name.
		if instance, isInstance := tc.recordInstantiationArgs[t.Name]; isInstance {
			typeName = instance.Template
		}
	case *ADTType:
		typeName = t.Name
	case *GenericType:
		typeName = t.Name
	}
	path, _, mangled := modules.Demangle(typeName)
	if !mangled {
		return "", false
	}
	exported, declared := tc.packageExports[path][name]
	if !declared || !exported.Exported || exported.Kind != modules.KindValue {
		return "", false
	}
	internal := modules.Mangle(path, name)
	if !visible(internal) {
		return "", false
	}
	return internal, true
}

// labelSpelling is the spelling an identifier `name` has at the call being
// checked, in the package site (packageOf). Elaboration gives a
// package's members, the names its imports bind and a callable spelled
// like a builtin an internal name wherever an identifier names them, and
// leaves a member label as it is written, because a label may be a field,
// a method or a variant (compiler/modules.go, compiler/builtin_shadow.go).
// A label that is the callee of a uniform call is a function's name, so it
// takes the spelling an identifier would have taken: looked up as it is
// written, `v.len()` did not find the root's `len`, nor `v.norm1()` a
// function its own package keeps private, and found a function of the
// root from inside any other package.
func (tc *TypeChecker) labelSpelling(site, name string, visible func(string) bool) string {
	// A callable binder of the body spelled like a builtin: a parameter or
	// a local of function type, a function declared in the body.
	shadow := ast.BuiltinShadowName(name)
	if tc.boundInBody(shadow) {
		return shadow
	}
	if renames, elaborated := tc.packageRenames[site]; elaborated {
		if internal, renamed := renames[name]; renamed {
			return internal
		}
		return name
	}
	// No table for the package. A program that was not elaborated as
	// packages is a bare source, whose tokens carry no package,
	// and its functions spelled like a builtin carry the internal spelling
	// all the same; a member of any other package has the internal name of
	// its package.
	if site == "" {
		if _, bound := tc.env.Get(shadow); bound {
			return shadow
		}
		return name
	}
	if internal := modules.Mangle(site, name); visible(internal) {
		return internal
	}
	return name
}

// namedIn reports whether callee, the spelling labelSpelling gave the label
// name, is a name of the package site. The members of the root keep their
// spellings in the one scope the checker has, and the root is no package
// that another one imports: its function is not what a label of another
// package names.
func (tc *TypeChecker) namedIn(site, callee, name string) bool {
	if site == "" || site == tc.rootPackage || callee != name || tc.boundInBody(name) {
		return true
	}
	_, ofRoot := tc.packageExports[tc.rootPackage][name]
	return !ofRoot
}

// boundInBody reports whether a scope inside the package's binds name at
// the place the checker is at: a parameter, a local, a binder, or a
// function declared in the body, generic or not.
func (tc *TypeChecker) boundInBody(name string) bool {
	if tc.globalEnv == nil {
		return false
	}
	for env := tc.env; env != nil && env != tc.globalEnv; env = env.outer {
		if _, bound := env.store[name]; bound {
			return true
		}
		if _, template := tc.localTemplates[env][name]; template {
			return true
		}
	}
	return false
}

func (tc *TypeChecker) checkMethodCall(recvExpr ast.Expression, methodName string, args []ast.Expression) Type {
	// Check receiver type
	recvType := tc.checkExpression(recvExpr)
	if recvType == nil {
		return nil
	}

	// Determine receiver type name
	var receiverTypeName string
	if adtType, ok := recvType.(*ADTType); ok {
		receiverTypeName = adtType.Name
	} else {
		tc.addError(recvExpr, "method calls only supported for ADT types, got %s", recvType)
		return nil
	}

	// Look up method: TypeName::methodName
	methodKey := fmt.Sprintf("%s::%s", receiverTypeName, methodName)
	methodScheme, ok := tc.env.Get(methodKey)
	if !ok {
		tc.addError(recvExpr, "method %s not found for type %s", methodName, receiverTypeName)
		return nil
	}

	// Instantiate the method scheme
	unifier := NewUnifier()
	methodType := Instantiate(methodScheme, unifier)
	fnType, ok := methodType.(*FunctionType)
	if !ok {
		tc.addCodedError(recvExpr, CodeNotCallable, "method %s is not a function type", methodName)
		return nil
	}

	// Check argument count (method has receiver as first parameter, so args should match parameters)
	if len(args) != len(fnType.Parameters) {
		tc.addCodedError(recvExpr, CodeArgumentCount, "method %s expects %d arguments, got %d", methodName, len(fnType.Parameters), len(args))
		return nil
	}

	// Check argument types
	for i, arg := range args {
		argType := tc.checkExpression(arg)
		if argType == nil {
			continue
		}
		expectedType := fnType.Parameters[i]
		if !tc.isAssignable(argType, expectedType) {
			tc.addCodedError(arg, CodeTypeMismatch, "method %s argument %d: expected %s, got %s", methodName, i+1, expectedType, argType)
		}
		// The argument was checked against nothing: one that does not
		// return stands where the parameter's value would (never_flow.go).
		tc.noteNeverArgument(arg, argType, expectedType)
		tc.refuseUnitArgument(arg, expectedType)
	}

	if len(tc.globalIndexNames) > 0 {
		tc.killFacts(tc.globalIndexNames)
	}
	return fnType.ReturnType
}

func (tc *TypeChecker) checkIndexAssignmentStatement(stmt *ast.IndexAssignmentStatement) {
	if stmt == nil || stmt.Target == nil {
		return
	}
	before := len(tc.Diagnostics())
	tc.checkStore(stmt)
	tc.refuseStoreIntoValue(stmt, before)
}

// storedValue is the root of a store's place when the store reaches no
// binding: the root is not a name, and no step from it to the stored
// element or field selects through a span. nil otherwise.
//
// A place is a name and the fields and elements read off it: `a[i]`,
// `r.f`, `rs[i].data[j]`. A span on the way selects storage of its own,
// whatever holds the span, so `rest(s)[i].n` and
// `(flag ? { span(&a) } | { span(&b) })[i]` are places too. What is left is
// the value of a call, a conditional, a match, a block or a literal with
// an element or a field named after it: `pick(a)[i]`, `make().n`,
// `(flag ? a | b)[i]`.
func (tc *TypeChecker) storedValue(target *ast.IndexExpression) ast.Expression {
	for place := target; ; {
		if !place.Dot {
			if array, ok := tc.env.CheckedExpressionType(place.Left).(*ArrayType); ok && array.IsSpan {
				return nil
			}
		}
		step, isStep := place.Left.(*ast.IndexExpression)
		if !isStep {
			if _, named := place.Left.(*ast.Identifier); named {
				return nil
			}
			return place.Left
		}
		place = step
	}
}

// refuseStoreIntoValue refuses, for the compiled lanes, a store that
// reaches no binding (storedValue; docs/spec/90-backend.md section 5b).
//
// What such a store means is not settled. The interpreter and the provers
// store into the array a conditional selects (`(flag ? a | b)[i] = v`
// writes `a`), and into a copy where the value comes from a call. A
// compiled lane holds the value in a temporary, so a build would store
// into a copy in both: `oak prove` would decide a theorem about the
// conditional that is false of the built program. Until the language
// says which it is, the commands that ran the store run it, and it is
// refused where code is generated, so that `oak vet` agrees with
// `oak build` and no verdict is about a program a build does not make.
func (tc *TypeChecker) refuseStoreIntoValue(stmt *ast.IndexAssignmentStatement, before int) {
	if !tc.CompiledLaneChecks() || tc.hasErrorsSince(before) {
		return
	}
	value := tc.storedValue(stmt.Target)
	if value == nil {
		return
	}
	held := "a value"
	if valueType := tc.env.CheckedExpressionType(value); valueType != nil {
		held = fmt.Sprintf("a value of type %s", valueType)
	}
	d := tc.addTypeDiagnostic(stmt, CodeStoreIntoValue, fmt.Sprintf("this store reaches no binding: it is made into %s that has no name", held))
	d.AddNote("the value of a call, a conditional, a match, a block or a literal is held by value where code is generated, so the store would be made in a temporary; a command that generates no code stores into the array a conditional selects, and what the store means is not settled (docs/spec/90-backend.md section 5b)")
	d.AddHelp("bind the value to a local first and store into the local, or store through a span")
	tc.noteCompiledLaneRefusal(d)
}

// checkStore types an element or field store: the place, the authority on
// the path to it, and the value.
func (tc *TypeChecker) checkStore(stmt *ast.IndexAssignmentStatement) {
	stmt.Target.Left = tc.resolveReturnPlace(stmt.Target.Left)
	seqType := tc.checkExpression(stmt.Target.Left)
	if seqType == nil {
		return
	}
	if arr, isArray := seqType.(*ArrayType); isArray && !stmt.Target.Dot {
		tc.recordIndexProof(stmt.Target, arr)
	}
	// Check the authority on the path to the stored element. A field or
	// an owned-array element inherits its containing place's authority.
	// A span provides its own writable access at the indirection.
	for place := stmt.Target; place != nil; {
		if !place.Dot {
			if array, ok := tc.env.CheckedExpressionType(place.Left).(*ArrayType); ok {
				if array.IsSlice {
					tc.addError(place.Left, "cannot write through a read-only view []%s; use a span ([*]T) or the owner", array.ElementType)
					return
				}
				if array.IsSpan {
					break
				}
			}
		}
		place, _ = place.Left.(*ast.IndexExpression)
	}
	// Record field assignment: p.x = value (docs/spec/40-records.md).
	if stmt.Target.Dot {
		record, isRecord := seqType.(*RecordType)
		fieldIdent, isIdent := stmt.Target.Index.(*ast.Identifier)
		if !isRecord || !isIdent {
			tc.addCodedError(stmt.Target.Left, CodeNotIndexable, "cannot assign a field of %s", seqType)
			return
		}
		if record.Name != "" && !tc.checkOpaqueProjection(stmt.Target.Token, record.Name, stmt.Target, "write a field of") {
			return
		}
		fieldType, declared := record.Fields[fieldIdent.Value]
		if !declared {
			tc.addCodedError(stmt.Target.Index, CodeUnknownField, "field %s not found in %s", fieldIdent.Value, record.DisplayName())
			return
		}
		if _, isBuffer := fieldType.(*BufferType); isBuffer {
			tc.addError(stmt.Target, "field %s holds a Buffer and is set once, by the record literal; move it out with a custody transition or c.disown instead (docs/spec/92-ffi.md section 2.8.6)", fieldIdent.Value)
			return
		}
		valueType := tc.checkExpression(stmt.Value, fieldType)
		if valueType != nil && !tc.isAssignable(valueType, fieldType) {
			tc.addCodedError(stmt.Value, CodeTypeMismatch, "cannot assign %s to field %s of type %s", valueType, fieldIdent.Value, fieldType)
		}
		return
	}

	arrType, ok := seqType.(*ArrayType)
	if !ok {
		tc.addCodedError(stmt.Target.Left, CodeNotIndexable, "cannot index-assign into %s", seqType)
		return
	}
	indexType := tc.checkExpression(stmt.Target.Index, &PrimitiveType{Name: "u32"})
	if arr, isArray := seqType.(*ArrayType); isArray && !stmt.Target.Dot && indexType != nil {
		// A store through a refined index is proven like a read
		// (typechecker/refinements.go).
		tc.recordRefinedIndexProof(stmt.Target, arr, indexType)
	}
	if indexType != nil {
		if !tc.isSequenceInteger(indexType) {
			tc.addCodedError(stmt.Target.Index, CodeTypeMismatch, "index must be an integer, got %s", indexType)
		}
	}
	valueType := tc.checkExpression(stmt.Value, arrType.ElementType)
	if valueType != nil && !tc.isAssignable(valueType, arrType.ElementType) {
		tc.addCodedError(stmt.Value, CodeTypeMismatch, "cannot assign %s to element type %s", valueType, arrType.ElementType)
	}
}

func (tc *TypeChecker) checkMatchExpression(expr *ast.MatchExpression, expectedType ...Type) Type {
	return tc.checkMatchExpressionContext(expr, false, expectedType...)
}

func (tc *TypeChecker) checkMatchExpressionContext(expr *ast.MatchExpression, statementPosition bool, expectedType ...Type) Type {
	var expected Type
	if len(expectedType) > 0 {
		expected = expectedType[0]
	}
	reported := len(tc.Diagnostics())
	scrutineeType := tc.checkExpression(expr.Scrutinee)
	if scrutineeType == nil {
		return nil
	}
	if ContainsAtomicStorage(scrutineeType) {
		tc.addError(expr.Scrutinee, "Atomic[T] cells cannot be matched as values; load the cell explicitly")
		return nil
	}
	// No position types the value a match inspects: a constructor written
	// there takes no instantiation (inferred_arguments.go). The value a
	// `try` inspects is its operand (propagation.go).
	inspected := "match scrutinee"
	if expr.Try.Lowered() {
		inspected = "try operand"
	}
	tc.requireDeterminedArguments(expr.Scrutinee, inspected, scrutineeType, nil)
	tc.requireTypedAccessor(expr.Scrutinee, inspected, scrutineeType)
	// A compiled lane has no storage for an inspected value of type `()`
	// (value_types.go).
	tc.refuseUnitScrutinee(expr.Scrutinee, scrutineeType)
	// Record the scrutinee's concrete type for the backend
	// (typechecker/mono.go): matches over Option[i32] dispatch on the
	// monomorphized type; matches over binding locals resolve without
	// name scans.
	if name, _, args, isADT := adtInstantiation(scrutineeType); isADT {
		tc.recordMatchResolution(expr, name, args)
	}

	// Check that match expression has at least one arm
	if len(expr.Arms) == 0 {
		tc.addError(expr, "match expression must have at least one arm")
		return nil
	}

	analysis := tc.analyzeMatch(expr, scrutineeType)
	// A match that stands for a `try` is the lowering's text: what the
	// function's result and the operand are is judged before its arms
	// are read, and said at the `try` (propagation.go).
	if expr.Try.Lowered() && !tc.tryPropagates(expr, scrutineeType, analysis, tc.hasErrorsSince(reported)) {
		// The value of the block is the function's result all the same:
		// what holds the try has nothing more to say.
		return tc.callable.result
	}
	tc.emitMatchAnalysisDiagnostics(expr, analysis)

	// Every arm is checked. An arm the analysis rules out (a redundant
	// one, or one the scrutinee's refinement makes impossible) is
	// semantically never: its type stays out of the join, so it does not
	// widen the result. What stands in it is still an expression of the
	// program, which every lane writes: it is checked as any other arm's,
	// and its errors are errors (ruled_out_arms.go).
	armTypes := []Type{}
	patternsReported := len(tc.Diagnostics())
	armsBefore := tc.deadSnapshot()
	armsAfter := armsBefore
	var waiting []armScope
	// makeNoValue are the bodies of the arms that count and are of type
	// never: where no position types the match, they stand where the
	// other arms put a value (never_flow.go).
	var makeNoValue []ast.Expression
	for armIndex, arm := range expr.Arms {
		// Create a new scoped environment for this match arm to support type narrowing
		armEnv := NewEnclosedTypeEnvironment(tc.env)
		oldEnv := tc.env
		tc.env = armEnv

		// Type check pattern and get narrowed type
		noted := len(tc.calledBinders)
		patternType := tc.checkPattern(arm.Pattern, scrutineeType)
		// A binder the pattern declares under a builtin's name for a
		// payload that is a function is the arm's to call
		// (called_binders.go): the body takes the binder's internal name
		// before it is read.
		tc.renameCalledBinders(noted, arm.Body)
		if patternType == nil {
			tc.env = oldEnv
			continue
		}
		// Type narrowing: use lattice narrowing
		narrowedType := NarrowType(scrutineeType, arm.Pattern)
		if armIndex < len(analysis.Arms) && !analysis.Arms[armIndex].Reachable {
			armTypes = append(armTypes, &NeverType{})
			if analysis.Arms[armIndex].Impossible {
				if tc.armOfAnotherInstance(scrutineeType, arm.Pattern) {
					// The arm is written for the instance that has the
					// variant, where its type is checked. Every lane writes
					// it in this instance too, so its body is read for the
					// errors every instance reports: a name or constructor
					// nothing declares must not pass vet. Its type is not
					// held to this instance's.
					ruledOut := armScope{arm: arm, env: armEnv, narrowed: scrutineeType, anotherInstance: true}
					if expected == nil && !statementPosition {
						waiting = append(waiting, ruledOut)
					} else {
						tc.excludedArm++
						tc.checkArmBody(expr, ruledOut, armsBefore, statementPosition, expected)
						tc.excludedArm--
						armsAfter = unionDead(armsAfter, tc.deadSnapshot())
					}
					tc.env = oldEnv
					continue
				}
				// The body is read as the arm of the sum type as it is
				// declared: the scrutinee is the variant the pattern
				// names.
				narrowedType = patternType
			}
			ruledOut := armScope{arm: arm, env: armEnv, narrowed: narrowedType}
			if expected == nil && !statementPosition {
				// No position types the match: the arm waits for the
				// type the arms that count give it.
				waiting = append(waiting, ruledOut)
			} else {
				tc.checkArmBody(expr, ruledOut, armsBefore, statementPosition, expected)
				armsAfter = unionDead(armsAfter, tc.deadSnapshot())
			}
			tc.env = oldEnv
			continue
		}

		armType := tc.checkArmBody(expr, armScope{arm: arm, env: armEnv, narrowed: narrowedType}, armsBefore, statementPosition, expected)
		armsAfter = unionDead(armsAfter, tc.deadSnapshot())
		armTypes = append(armTypes, armType)
		if _, never := armType.(*NeverType); never {
			makeNoValue = append(makeNoValue, arm.Body)
		}

		// Restore environment
		tc.env = oldEnv
	}

	// Compute the semantic join, weakening only the separate alignment fact
	// when every arm has the same view/span representation.
	returnType := joinValueFlowTypes(armTypes...)
	for _, ruledOut := range waiting {
		outer := tc.env
		tc.env = ruledOut.env
		if ruledOut.anotherInstance {
			tc.excludedArm++
		}
		tc.checkArmBody(expr, ruledOut, armsBefore, false, valueTypeOfArms(returnType))
		if ruledOut.anotherInstance {
			tc.excludedArm--
		}
		armsAfter = unionDead(armsAfter, tc.deadSnapshot())
		tc.env = outer
	}
	tc.failClosedUnreliableMatch(analysis, patternsReported)
	tc.restoreDead(armsAfter)
	if expected == nil && !statementPosition {
		// The match is a value of the type its other arms give it: an
		// arm that makes none stands where that value would.
		if into := valueTypeOfArms(returnType); into != nil {
			for _, body := range makeNoValue {
				tc.noteNeverFlowInto(body, into)
			}
		}
	}

	// Expected typing keeps branch-local widening, shape satisfaction, and
	// never elimination out of the runtime representation. A mismatch already
	// has a located arm diagnostic; returning the expected type is error
	// recovery and prevents an unrepresentable union from leaking downstream.
	if expected != nil {
		if _, allNever := returnType.(*NeverType); allNever {
			return returnType
		}
		return expected
	}
	// A statement conditional does not materialize the alternatives' values,
	// so its semantic join needs no runtime representation. Retain that join
	// as compiler metadata: established lowering paths use the selected arm's
	// type even though no enclosing value consumes it.
	if statementPosition {
		return returnType
	}

	// Without an expected representation, a heterogeneous join is useful to
	// the checker for diagnostics but is not a runtime value. Oak has not
	// specified implicit union tags or `any` boxing, so fail closed here.
	switch returnType.(type) {
	case *UnionType:
		tc.addError(expr, "match expression has branches with incompatible runtime types (semantic join %s has no implicit representation)", returnType)
	case *AnyType:
		if len(nonNeverDistinctTypes(armTypes)) > 1 {
			tc.addError(expr, "match expression requires runtime `any`, whose representation is not specified")
		}
	}

	if returnType == nil {
		return &NeverType{} // No branches matched - unreachable
	}
	return returnType
}

func nonNeverDistinctTypes(types []Type) []Type {
	result := make([]Type, 0, len(types))
	for _, typ := range types {
		if _, isNever := typ.(*NeverType); isNever {
			continue
		}
		distinct := true
		for _, existing := range result {
			if latticeAtomIdentical(typ, existing) {
				distinct = false
				break
			}
		}
		if distinct {
			result = append(result, typ)
		}
	}
	return result
}

func (tc *TypeChecker) checkPattern(pattern ast.Pattern, expectedType Type) Type {
	switch p := pattern.(type) {
	case *ast.WildcardPattern:
		return expectedType
	case *ast.BindingPattern:
		if p.Ascribed != nil {
			// `x: T = try e` (docs/spec/10-syntax.md section 2d): T must be
			// the payload's type.
			declared := tc.parseTypeExpression(p.Ascribed)
			if declared != nil && expectedType != nil && !latticeAtomIdentical(declared, expectedType) {
				tc.addError(p.Name, "try binds %s: %s, but the payload is %s", p.Name.Value, declared, expectedType)
				return nil
			}
		}
		// The binder of a payload that is a function is called by its
		// name in the arm (called_binders.go).
		tc.noteCalledBinder(p.Name, expectedType)
		tc.env.SetType(p.Name.Value, expectedType)
		return expectedType
	case *ast.LiteralPattern:
		// Integer pattern literals infer from the scrutinee's type, exactly
		// like expression literals infer from their expected type.
		if intLit, ok := p.Value.(*ast.IntegerLiteral); ok {
			if prim, ok := expectedType.(*PrimitiveType); ok {
				if tc.literalFits(intLit, prim.Name) {
					return expectedType
				}
				tc.addCodedError(p.Value, CodeLiteralRange, "pattern literal %s does not fit in scrutinee type %s", intLit.Token.Literal, expectedType)
				return nil
			}
		}
		litType := tc.checkExpression(p.Value)
		if litType == nil {
			return nil
		}
		if !litType.Equals(expectedType) {
			if conditionalArm(p) {
				tc.addCodedError(p.Value, CodeConditionNotBool, "condition of `?` must be Bool, got %s", expectedType)
				return nil
			}
			tc.addCodedError(p.Value, CodeTypeMismatch, "pattern literal type %s does not match expected type %s", litType, expectedType)
			return nil
		}
		if str, isString := p.Value.(*ast.StringLiteral); isString {
			// A string pattern compares contents: the backend tests it with
			// the string equality, which it emits when one is recorded.
			if tc.equalityTypes == nil {
				tc.equalityTypes = map[tokenKey]string{}
			}
			tc.equalityTypes[positionKey(str.Token)] = "string"
		}
		return expectedType
	case *ast.VariantPattern:
		adtName, _, typeArgs, isADT := adtInstantiation(expectedType)
		if isADT {
			if p.TypeName != nil && p.TypeName.Value != adtName {
				tc.addError(p.TypeName, "pattern constructor %s.%s does not belong to scrutinee type %s", p.TypeName.Value, p.Variant.Value, adtName)
				return nil
			}
			adtDef, exists := tc.adtTypes[adtName]
			if !exists {
				tc.addCodedError(p, CodeUnknownType, "ADT type %s not found", adtName)
				return nil
			}
			if !tc.checkOpaqueProjection(p.Token, adtName, p, "match") {
				return nil
			}
			variant, found := tc.findADTVariant(adtName, p.Variant.Value)
			if !found {
				tc.addCodedError(p, CodeUnknownVariant, "variant %s not found in ADT %s", p.Variant.Value, adtName)
				return nil
			}
			bindings, _, reachable := tc.variantIndexBindings(adtDef, variant, typeArgs)
			if !reachable {
				bindings = map[string]Type{}
			}
			if p.Payload != nil {
				if variant.Payload == "" {
					tc.addCodedError(p, CodeVariantPayload, "variant %s of ADT %s does not accept a payload", variant.Name, adtName)
					return nil
				}
				expectedPayload := tc.instantiatedVariantPayload(adtName, variant, bindings)
				if expectedPayload == nil || tc.checkPattern(p.Payload, expectedPayload) == nil {
					return nil
				}
			} else if variant.Payload != "" {
				tc.addCodedError(p, CodeVariantPayload, "variant %s of ADT %s requires a payload of type %s", variant.Name, adtName, variant.Payload)
				return nil
			}
			return &NarrowedADTVariantType{ADTName: adtName, VariantName: variant.Name, TypeArgs: typeArgs}
		}

		// Literal-tag ADTs may still narrow primitive scrutinees.
		if tc.isNumericType(expectedType) || expectedType.Equals(&StringType{}) {
			for adtName, adtDef := range tc.adtTypes {
				if tc.writtenOutInstance(adtName) {
					continue // as for a constructor (checkVariantExpression)
				}
				for _, variant := range adtDef.Variants {
					if variant.Name == p.Variant.Value && variant.Literal != nil {
						litType := tc.getLiteralType(variant.Literal)
						if litType != nil && litType.Equals(expectedType) {
							return &NarrowedADTVariantType{ADTName: adtName, VariantName: variant.Name}
						}
					}
				}
			}
		}
		tc.addError(p, "variant pattern used on non-ADT type: %s", expectedType)
		return nil
	default:
		if node, ok := pattern.(ast.Node); ok {
			tc.addError(node, "unknown pattern type: %T", pattern)
		} else {
			tc.addError(nil, "unknown pattern type: %T", pattern)
		}
		return nil
	}
}

func (tc *TypeChecker) checkVariantExpression(expr *ast.VariantExpression, expected Type) Type {
	adtTypeName := ""
	if expr.TypeName != nil {
		adtTypeName = expr.TypeName.Value
	} else if name, _, _, ok := adtInstantiation(expected); ok {
		adtTypeName = name
	} else {
		for name, adtDef := range tc.adtTypes {
			// An instance written out as a declaration is no sum of its
			// own: the constructor names a variant of the declaration it
			// is an instance of (checked_program.go).
			if !tc.labelNamesSum(name, expr.Token) || tc.writtenOutInstance(name) {
				continue
			}
			for _, variant := range adtDef.Variants {
				if variant.Name == expr.Variant.Value {
					if adtTypeName != "" && adtTypeName != name {
						tc.addError(expr, "cannot infer ADT type for ambiguous variant .%s", expr.Variant.Value)
						return nil
					}
					adtTypeName = name
				}
			}
		}
	}
	if adtTypeName == "" {
		tc.addError(expr, "cannot infer ADT type for variant .%s", expr.Variant.Value)
		return nil
	}

	adtDef, ok := tc.adtTypes[adtTypeName]
	if !ok {
		tc.addCodedError(expr, CodeUnknownType, "ADT type %s not found", adtTypeName)
		return nil
	}
	if !tc.checkOpaqueProjection(expr.Token, adtTypeName, expr, "construct") {
		return nil
	}
	variant, found := tc.findADTVariant(adtTypeName, expr.Variant.Value)
	if !found {
		tc.addCodedError(expr, CodeUnknownVariant, "variant %s not found in ADT %s", expr.Variant.Value, adtTypeName)
		return nil
	}
	tc.recordVariantDeclaration(expr, adtTypeName)

	var bindings map[string]Type
	refinedExpected := expected
	// recorded is the argument list the constructor's instance was
	// recorded with, where the position gave one.
	var recorded []Type
	if name, _, args, hasExpectedADT := adtInstantiation(expected); hasExpectedADT && name == adtTypeName {
		// Record the type this constructor was checked against
		// (typechecker/mono.go), so the backend calls the right
		// constructor without name guessing.
		tc.recordVariantResolution(expr, adtTypeName, args)
		recorded = args
		var resultSubstitution Substitution
		var reachable bool
		bindings, resultSubstitution, reachable = tc.variantIndexBindings(adtDef, variant, args)
		if !reachable {
			if tc.excludedArm == 0 {
				d := tc.addTypeDiagnostic(expr, CodeGADTResultMismatch, "constructor result does not inhabit the expected indexed ADT")
				d.AddNote(fmt.Sprintf("%s.%s is declared to produce %s, but this context expects %s",
					adtTypeName, variant.Name, variantResultString(adtDef, variant), expected))
				d.AddHelp("choose a constructor whose declared result indices match the expected type")
				return nil
			}
			// The arm is the arm of the instance that has the variant:
			// whether the constructor inhabits this instance is decided
			// there. Here it is read for its names and payload, and it is
			// recorded against this instance, whose lane writes the arm.
			bindings, resultSubstitution = map[string]Type{}, nil
		}
		refinedExpected = resultSubstitution.Apply(expected)
	} else if expr.TypeName == nil && len(adtDef.TypeParams) == 0 {
		// A sum type without parameters is the one instantiation it has,
		// and a label that found it without an expected type has it for
		// every realization: a backend that looked the variant's name up
		// among the sum types of the whole program found two where
		// another package declares a variant of that name
		// (docs/spec/30-adts-patterns.md section 2, labelNamesSum).
		tc.recordVariantResolution(expr, adtTypeName, nil)
	}

	if expr.Payload != nil {
		if variant.Payload == "" {
			tc.addCodedError(expr, CodeVariantPayload, "variant %s of ADT %s does not accept a payload", variant.Name, adtTypeName)
			return nil
		}
		expectedPayload := tc.instantiatedVariantPayload(adtTypeName, variant, bindings)
		reportedBefore := len(tc.Diagnostics())
		actualPayload := tc.checkExpression(expr.Payload, expectedPayload)
		if actualPayload == nil && tc.hasErrorsSince(reportedBefore) {
			// The payload did not check and has said why. A mismatch
			// against the type it does not have is a second report of
			// that cause (docs/spec/15-diagnostics.md section 9), and it
			// printed the missing type as a formatting verb without its
			// value: "expected Fail, got %!s(<nil>)".
			return nil
		}
		if expectedPayload == nil || actualPayload == nil || !tc.isAssignable(actualPayload, expectedPayload) {
			// Either type can be missing here without an error of its
			// own: the declared payload type did not resolve, or the
			// payload has no type. Each is named by what the source says.
			var expected, actual interface{} = variant.Payload, "an expression without a type"
			if expectedPayload != nil {
				expected = expectedPayload
			}
			if actualPayload != nil {
				actual = actualPayload
			}
			tc.addCodedError(expr.Payload, CodeTypeMismatch, "variant %s payload: expected %s, got %s", variant.Name, expected, actual)
			return nil
		}
		// A payload of type `()` is evaluated where it stands and not
		// stored: one that only statements can make has no place there
		// on a compiled lane (value_types.go).
		tc.refuseUnitArgument(expr.Payload, expectedPayload)
	} else if variant.Payload != "" {
		tc.addCodedError(expr, CodeVariantPayload, "variant %s of ADT %s requires a payload of type %s", variant.Name, adtTypeName, variant.Payload)
		return nil
	}

	result := tc.variantResultType(adtDef, variant, refinedExpected)
	// The constructor is a value of the instance its type names, whatever
	// gave it that type: the position, or, where no position types it,
	// its own result when that fixes every index (`x := Expr.Int(5)` is
	// an Expr[i64], docs/spec/30-adts-patterns.md section 9). The record
	// of the instance a constructor was checked against is what a backend
	// calls (section 1a), and it was written only where the position
	// expected an instance: without one the C backend wrote the
	// constructor of the declaration, which it never emits, or found an
	// instance by the variant's name.
	if instance, isInstance := result.(*GenericType); isInstance && instance.Name == adtTypeName && len(instance.TypeArgs) != 0 && !typeListsEqual(instance.TypeArgs, recorded) {
		// In the arm of another instance the position's instance is the
		// one the lane writes; the declared result belongs to the other.
		if tc.excludedArm == 0 || len(recorded) == 0 {
			tc.recordVariantResolution(expr, adtTypeName, instance.TypeArgs)
		}
	}
	return result
}

func (tc *TypeChecker) checkRecordLiteral(expr *ast.RecordLiteral, expectedType ...Type) Type {
	expr.CheckedTypeName = ""
	if expr.Extension != nil {
		tc.addError(expr, "extensible record syntax is a type constraint, not a record value")
		return nil
	}
	// If this is a type-qualified literal (TypeName{ ... }), look up the type
	if expr.TypeName != nil {
		typeName := expr.TypeName.Value
		namedType, ok := tc.env.GetType(typeName)
		// The name is a binding's where the environment has it. An
		// instance of a template is found by the template, below, and its
		// symbol may be spelled like a binding that is not it.
		named := expr.TypeName
		if !ok {
			named = nil
			// A literal of a record template takes its type arguments from
			// context (docs/spec/10-syntax.md section 2c applied to records):
			// the expected type must be an instantiation of the same
			// template, and the literal is retyped to that instantiation so
			// every later phase sees a concrete record.
			if _, isTemplate := tc.recordTemplates[typeName]; isTemplate {
				var expected Type
				if len(expectedType) > 0 {
					expected = expectedType[0]
				}
				instance := tc.templateLiteralInstance(typeName, expected)
				if instance == nil {
					tc.addError(expr.TypeName, "record literal %s needs its type arguments from context: annotate the binding, parameter, or return type with %s[...]", typeName, typeName)
					return nil
				}
				expr.TypeName = &ast.Identifier{Token: expr.TypeName.Token, Value: instance.Name}
				namedType, ok = instance, true
			} else {
				tc.addCodedError(expr.TypeName, CodeUnknownType, "type %s not found", typeName)
				return nil
			}
		}
		if !tc.checkOpaqueProjection(expr.Token, typeName, expr.TypeName, "construct") {
			return nil
		}
		// A literal is named by a type: the binding of a value is none
		// for the compiled lanes (type_names.go).
		tc.refuseValueNameAsType(named, namedType)
		// Convert the named type to a RecordType if possible
		// Record types defined as "Name: type = { ... }" are stored as RecordType in the environment
		// ADT types with a single record variant are also stored as RecordType
		if recordType, ok := namedType.(*RecordType); ok {
			// Constructing a record makes a value of its type
			// (docs/spec/20-types.md section 3.2). The literal keeps that
			// type after the report, so what reads it is not reported a
			// second time for having no type.
			tc.requireValueType(expr, "record literal "+typeName, recordType, false)
			// Direct record type
			expectedType = []Type{recordType}
		}
	}

	// If expected type is a RecordType, use it for context-based inference
	var expectedRecord *RecordType
	if len(expectedType) > 0 {
		if recType, ok := expectedType[0].(*RecordType); ok {
			expectedRecord = recType
		}
	}

	fields := make(map[string]Type)
	holdsBuffer := false
	// A field can contain a block that changes the facts available to
	// later fields. Check values in the same order they execute.
	for name, fieldExpr := range expr.FieldValues {
		// Check if this looks like a type definition context
		// In type definitions, field expressions are type annotations (identifiers like u8, i32)
		// In value contexts, field expressions are values
		// If the field expression is an identifier and we have an expected type, try parsing as type first
		if ident, ok := fieldExpr.(*ast.Identifier); ok {
			// Check if it's a primitive type name
			primitiveTypes := map[string]bool{
				"i8": true, "i16": true, "i32": true, "i64": true,
				"u8": true, "u16": true, "u32": true, "u64": true,
				"f32": true, "f64": true, "f16": true, "bf16": true, "f8e4m3": true, "f8e5m2": true,
				"string": true, "Bool": true, "byte": true, "()": true,
			}
			// A binding of that name in scope is what the identifier
			// means (docs/spec/83-modules.md section 3.4: a local
			// binding or a parameter before anything else): a
			// parameter, a local or the binder of a match arm may be
			// spelled like a primitive type, and the field holds its
			// value, at its type. Read as the type the spelling names,
			// `P { x: u8 }` with a parameter `u8: u64` gave a field of
			// type u8 a u64 with no conversion written, which the C
			// backend truncated and the interpreter keeps whole
			// (evaluator.evalRecordLiteral evaluates the binding), and
			// a binding spelled `i32` was refused for a field of its
			// own type. An identifier that no binding has keeps the
			// reading it had.
			if _, bound := tc.env.Get(ident.Value); primitiveTypes[ident.Value] && !bound {
				// This is a type annotation, not a value - parse as type
				fieldType := tc.parseTypeExpression(fieldExpr)
				if fieldType != nil {
					// The literal is read as the shape it spells, which a
					// session shows; a compiled lane has no value for the
					// field (type_names.go).
					tc.reportTypeNameAsValue(ident, ident.Value, "the value of a field is evaluated")
					fields[name] = fieldType
					continue
				}
			}
		}

		// Use expected field type for context-based inference
		var expectedFieldType Type
		if expectedRecord != nil {
			if fieldType, ok := expectedRecord.Fields[name]; ok {
				expectedFieldType = fieldType
			}
		}
		if _, wantsBuffer := expectedFieldType.(*BufferType); wantsBuffer {
			// A Buffer field takes the Buffer binding itself and moves it
			// into the record (docs/spec/92-ffi.md section 2.8.6); the
			// borrow checker consumes the binding.
			if _, isIdent := fieldExpr.(*ast.Identifier); !isIdent {
				tc.addError(fieldExpr, "field %s takes the Buffer binding itself, not an expression: bind the buffer first, then name it (docs/spec/92-ffi.md section 2.8.6)", name)
				continue
			}
			holdsBuffer = true
		}
		fieldType := tc.checkExpression(fieldExpr, expectedFieldType)
		if fieldType == nil {
			continue
		}
		// Check for duplicate field names
		if _, exists := fields[name]; exists {
			tc.addError(expr, "record literal: duplicate field name %s", name)
			continue
		}
		fields[name] = fieldType
	}
	if holdsBuffer && tc.bufferRecordInitializer != ast.Expression(expr) {
		tc.addError(expr, "a record holding a Buffer is built only as the initializer of a named binding, w: %s = %s { ... }, so the buffer keeps exactly one live name (docs/spec/92-ffi.md section 2.8.6)", expr.TypeName.String(), expr.TypeName.String())
		return nil
	}
	tc.bufferRecordInitializer = nil

	// Against a declared record type, the literal must cover the fields
	// exactly: no unknown fields, no missing fields, each value at its
	// declared type. The literal's type is the declared type (nominal name
	// and declaration order flow to the backend).
	if expectedRecord != nil {
		valid := true
		unknown := make([]string, 0)
		for name := range fields {
			if _, declared := expectedRecord.Fields[name]; !declared {
				unknown = append(unknown, name)
			}
		}
		sort.Strings(unknown)
		for _, name := range unknown {
			tc.addCodedError(expr, CodeUnknownField, "record literal: %s has no field %s", expectedRecord.DisplayName(), name)
			valid = false
		}
		for _, name := range expectedRecord.orderedFieldNames() {
			declared := expectedRecord.Fields[name]
			given, present := fields[name]
			if !present {
				tc.addCodedError(expr, CodeMissingField, "record literal: missing field %s of %s", name, expectedRecord.DisplayName())
				valid = false
				continue
			}
			if given != nil && !tc.isAssignable(given, declared) {
				tc.addCodedError(expr, CodeTypeMismatch, "record literal: field %s expects %s, got %s", name, declared, given)
				valid = false
			}
		}
		if !valid {
			return nil
		}
		expr.CheckedTypeName = expectedRecord.Name
		return expectedRecord
	}

	// Canonicalize empty record {} to Unit
	if len(fields) == 0 {
		return &UnitType{}
	}

	return &RecordType{Fields: fields}
}

// checkIndexExpression types `Type.Variant`, `p.x` and `text[i]`, which
// are one node, and writes which of the three it read on the expression
// where it types it as one (ast.IndexReading). The names of sum types, of
// generic types and of types that are another type are not in the scope
// of values, so a parameter, a local or the binder of a pattern may carry
// the name of one, and only the reading made here says which of the two
// the name before a dot or a bracket is. The interpreter asks the record
// and no table of names (evaluator/index_reading.go).
func (tc *TypeChecker) checkIndexExpression(expr *ast.IndexExpression) Type {
	expr.Left = tc.resolveReturnPlace(expr.Left)
	// The expression is read again for each instance of a generic function
	// and for each context an operand is tried in: the record is of the
	// reading that types it.
	expr.Read = ast.IndexUnread
	if expr.TypeForm == ast.IndexGenericType {
		tc.addError(expr, "type application %s cannot be used as a value", expr)
		return nil
	}
	// Check if this is Type.Variant (ADT constructor) rather than field access
	// If left is an identifier (type name) and we have an ADT with that name, treat as variant
	// We check this BEFORE checking leftType because type names aren't in the value environment
	if leftIdent, ok := expr.Left.(*ast.Identifier); ok && expr.Dot {
		adtTypeName := leftIdent.Value
		if adtDef, ok := tc.adtTypes[adtTypeName]; ok {
			if !tc.checkOpaqueProjection(expr.Token, adtTypeName, expr, "name a variant of") {
				return nil
			}
			// This is Type.Variant - convert to VariantExpression for checking
			if variantIdent, ok := expr.Index.(*ast.Identifier); ok {
				variantName := variantIdent.Value
				// Check if this variant exists in the ADT
				// adtDef is *object.ADTType, variants are []*object.ADTVariantDef
				for _, v := range adtDef.Variants {
					if v.Name == variantName {
						// Valid variant - return the ADT type
						expr.Read = ast.IndexVariant
						return &ADTType{Name: adtTypeName}
					}
				}
				tc.addCodedError(expr, CodeUnknownVariant, "variant %s not found in ADT %s", variantName, adtTypeName)
				return nil
			}
		}
	}

	// Not an ADT constructor, check as normal index expression
	leftType := tc.checkExpression(expr.Left)
	if leftType == nil {
		return nil
	}
	if arr, isArray := leftType.(*ArrayType); isArray && !expr.Dot {
		tc.recordIndexProof(expr, arr)
	}
	if _, isBuffer := leftType.(*BufferType); isBuffer && !expr.Dot {
		tc.addError(expr, "a Buffer[T] is indexed through a borrow: bind v: []T = view(&b) (or span(&b)) and index that (docs/spec/92-ffi.md section 2.8)")
		return nil
	}

	// A constrained type variable exposes only fields guaranteed by its semantic
	// record-shape requirements, never fields that happen to exist on one caller.
	if typeVar, ok := leftType.(*TypeVar); ok && expr.Dot {
		ident, isIdent := expr.Index.(*ast.Identifier)
		if !isIdent {
			tc.addError(expr, "generic record field access requires identifier, got %T", expr.Index)
			return nil
		}
		if fieldType, guaranteed := tc.constrainedFieldType(typeVar, ident.Value); guaranteed {
			expr.Read = ast.IndexField
			return fieldType
		}
		tc.addError(expr, "field %s is not guaranteed by constraints on type parameter %s", ident.Value, typeVar.Name)
		return nil
	}

	// Handle record field access: record.field
	if recordType, ok := leftType.(*RecordType); ok && expr.Dot {
		if recordType.Name != "" && !tc.checkOpaqueProjection(expr.Token, recordType.Name, expr, "read a field of") {
			return nil
		}
		// A record literal that takes no type from its position is a value
		// of an anonymous shape, which no compiled lane represents
		// (docs/spec/20-types.md section 3.2). The field keeps its type
		// after the report, so the expression around it is checked as
		// written and this is the one error.
		if _, literal := expr.Left.(*ast.RecordLiteral); literal {
			tc.requireValueType(expr.Left, "record literal", recordType, false)
		}
		if ident, ok := expr.Index.(*ast.Identifier); ok {
			fieldName := ident.Value
			if fieldType, ok := recordType.Fields[fieldName]; ok {
				expr.Read = ast.IndexField
				return fieldType
			}
			tc.addCodedError(expr, CodeUnknownField, "field %s not found in record type %s", fieldName, recordType)
			return nil
		}
		tc.addError(expr, "record field access requires identifier, got %T", expr.Index)
		return nil
	}

	// Handle array indexing: array[index]
	if arrayType, ok := leftType.(*ArrayType); ok && !expr.Dot {
		indexType := tc.checkExpression(expr.Index, &PrimitiveType{Name: "u32"})
		if indexType == nil {
			return nil
		}
		// Index must be an integer type
		if !tc.isSequenceInteger(indexType) {
			tc.addCodedError(expr.Index, CodeTypeMismatch, "array index must be numeric type, got %s", indexType)
			return nil
		}
		// An index of a refined type is below the refinement's bound
		// wherever it came from — a call, a field, a binding
		// (typechecker/refinements.go).
		tc.recordRefinedIndexProof(expr, arrayType, indexType)
		// Index should ideally be unsigned, but we allow any numeric for now
		// In the future, we could require u32 specifically for array indices
		expr.Read = ast.IndexElement
		return arrayType.ElementType
	}

	tc.addCodedError(expr, CodeNotIndexable, "index expression not supported for type: %s", leftType)
	return nil
}

// isSequenceInteger records whether this program has any bounds wider than
// a machine word. Ordinary programs need no expression type lookups during
// index and slice lowering.
func (tc *TypeChecker) isSequenceInteger(typ Type) bool {
	if prim, ok := typ.(*PrimitiveType); ok && prim.Name == "u128" {
		tc.hasWideSequenceBound = true
	}
	return tc.isNumericType(typ)
}

// WideSequenceBound tests the checked source operand by AST identity, including
// generic instantiations which may share a source position.
func (tc *TypeChecker) WideSequenceBound(bound ast.Expression) bool {
	if tc == nil || !tc.hasWideSequenceBound {
		return false
	}
	typ, ok := tc.env.CheckedExpressionType(bound).(*PrimitiveType)
	return ok && typ.Name == "u128"
}

func (tc *TypeChecker) checkSliceExpression(expr *ast.SliceExpression) Type {
	expr.Seq = tc.resolveReturnPlace(expr.Seq)
	seqType := tc.checkExpression(expr.Seq)
	if seqType == nil {
		return nil
	}

	// Check low and high bounds if provided
	if expr.Low != nil {
		lowType := tc.checkExpression(expr.Low, &PrimitiveType{Name: "u32"})
		if lowType == nil {
			return nil
		}
		if !tc.isSequenceInteger(lowType) {
			tc.addCodedError(expr.Low, CodeTypeMismatch, "slice low bound must be numeric type, got %s", lowType)
			return nil
		}
	}

	if expr.High != nil {
		highType := tc.checkExpression(expr.High, &PrimitiveType{Name: "u32"})
		if highType == nil {
			return nil
		}
		if !tc.isSequenceInteger(highType) {
			tc.addCodedError(expr.High, CodeTypeMismatch, "slice high bound must be numeric type, got %s", highType)
			return nil
		}
	}

	// Handle slicing of arrays, views, and spans
	if arrayType, ok := seqType.(*ArrayType); ok {
		// Slicing an owned array [N]T produces a View []T
		// Slicing a View []T produces a View []T
		// Slicing a Span [*]T produces a Span [*]T
		if arrayType.IsSpan {
			// Span -> Span
			return &ArrayType{
				ElementType: arrayType.ElementType,
				Length:      -1,
				IsSlice:     false,
				IsSpan:      true,
			}
		} else if arrayType.IsSlice {
			// View -> View
			return &ArrayType{
				ElementType: arrayType.ElementType,
				Length:      -1,
				IsSlice:     true,
				IsSpan:      false,
			}
		} else {
			// Owned array [N]T -> View []T
			tc.notePackedBorrow("slice", expr.Seq, arrayType)
			return &ArrayType{
				ElementType: arrayType.ElementType,
				Length:      -1,
				IsSlice:     true,
				IsSpan:      false,
			}
		}
	}

	tc.addCodedError(expr, CodeNotIndexable, "slice expression not supported for type: %s", seqType)
	return nil
}

func (tc *TypeChecker) checkVariableDeclaration(stmt *ast.VariableDeclaration) {
	// The initializer under check, so forms admitted only in binding
	// position (inbound buffer borrows) can recognize it.
	savedInitializer := tc.initializerUnderCheck
	tc.initializerUnderCheck = stmt.Value
	defer func() { tc.initializerUnderCheck = savedInitializer }()
	defer func() {
		if stmt != nil && stmt.Name != nil {
			if info := tc.env.borrowMetadata(); info != nil {
				if scheme, ok := tc.env.Get(stmt.Name.Value); ok && scheme != nil {
					info.declarations[stmt] = scheme.Type
				}
			}
		}
	}()
	defer tc.recordInferredIntBinding(stmt)
	beforeDeclaration := len(tc.Diagnostics())
	tc.beginMonomorphicTransaction()
	defer func() {
		tc.finishMonomorphicTransaction(!tc.hasErrorsSince(beforeDeclaration))
	}()

	if stmt == nil || stmt.Name == nil {
		// Defense in depth against parser error-recovery artifacts.
		return
	}
	// A declaration that is refused still introduces its name, with the
	// type it declares. The uses of the name are then checked against that
	// type, and none of them is "undefined variable" for the one cause
	// that has been reported (docs/spec/15-diagnostics.md section 9).
	var declared Type
	scope := tc.env
	defer func() {
		if declared == nil || scope == nil || !tc.hasErrorsSince(beforeDeclaration) {
			return
		}
		if _, bound := scope.store[stmt.Name.Value]; !bound {
			scope.SetType(stmt.Name.Value, declared)
		}
	}()
	// The defining declaration of a predeclared global is not a redeclaration.
	if tc.env == tc.globalEnv && tc.predeclaredGlobals[stmt.Name.Value] {
		delete(tc.predeclaredGlobals, stmt.Name.Value)
	} else if tc.shadowsVisibleBinding(stmt.Name.Value, stmt.Name.Token) || tc.respelledOverBinding(stmt.Name) {
		// Check if variable already exists in the declaring package's scope
		// (docs/spec/83-modules.md section 7; shadowsVisibleBinding).
		// Variable already exists - redefinition is not allowed
		// Use assignment statement (x = value) instead of variable declaration (x: type = value)
		// The message names the variable as the program wrote it: a
		// lowering may have spelled it apart (respelledOverBinding).
		if stmt.Type != nil {
			tc.addCodedError(stmt.Name, CodeRedeclared, "variable %s already declared; cannot redeclare with type annotation. Use assignment (x = value) instead", writtenName(stmt.Name))
		} else {
			tc.addCodedError(stmt.Name, CodeRedeclared, "variable %s already declared; Oak does not allow shadowing or redefinition", writtenName(stmt.Name))
		}
		if stmt.Name.Value != writtenName(stmt.Name) {
			// The uses of a declaration that was spelled apart carry its
			// spelling, which nothing binds once the declaration is
			// refused: it is introduced with the type it declares, as any
			// refused declaration is (above), so that no use of it is one
			// more error, under a name the program did not write.
			if stmt.Type != nil {
				declared = tc.parseTypeExpression(stmt.Type)
			} else if stmt.Value != nil {
				declared = tc.checkExpression(stmt.Value)
			}
		}
		return
	}

	// Variable doesn't exist - check if this is a declaration without type annotation
	// If it has no type and no value, that's an error
	if stmt.Type == nil && stmt.Value == nil {
		tc.addError(stmt.Name, "variable %s: no type annotation and no initializer", stmt.Name.Value)
		return
	}

	// Variable doesn't exist - this is a declaration
	// HM-style: let-bound variables get generalized types
	if stmt.Type != nil {
		// Explicit type annotation: parse and use it. A `c.Fn[...]`
		// annotation is admitted only here, for a local binding inside an
		// unsafe block that `c.fn_at` initializes (docs/spec/92-ffi.md
		// section 2.10); parseCFnType rejects it everywhere else.
		if _, isCFn := CFnTypeExpression(stmt.Type); isCFn && tc.env != tc.globalEnv {
			if call, isCall := stmt.Value.(*ast.InvocationExpression); isCall && ForeignFunctionAtCall(call) {
				tc.cFnAnnotationAllowed = true
			}
		}
		varType := tc.parseTypeExpression(stmt.Type)
		tc.cFnAnnotationAllowed = false
		if varType == nil {
			tc.addError(stmt.Type, "variable %s: invalid type annotation", stmt.Name.Value)
			return
		}
		// A local of function type is called by its name, also where
		// only the checker reads the annotation as one: a type parameter
		// that an instance gives a function type (called_binders.go).
		tc.noteCalledLocal(stmt, varType)
		declared = varType
		if stmt.Value == nil {
			if tc.zeroContainsNever(varType) {
				tc.addError(stmt.Name, "variable %s: uninhabited type never requires an initializer; never has no zero value", stmt.Name.Value)
				return
			}
			if path, callable := tc.zeroContainsCallable(varType); callable {
				tc.addTypeDiagnostic(stmt.Name, CodeCallableInitializer,
					fmt.Sprintf("variable %s: callable storage %s%s requires an explicit initializer; functions have no zero value", stmt.Name.Value, stmt.Name.Value, path))
				return
			}
			// A zero-initialized binding whose type holds a refinement is
			// admitted only when zero satisfies the predicate: nothing else
			// may produce a refined value (typechecker/refinements.go).
			if found := tc.zeroOutsideRefinement(varType); found != nil {
				tc.reportZeroOutsideRefinement(stmt, varType, found)
				return
			}
			// The zero value of a sum type is its first variant, and an
			// instance of an indexed sum type may exclude that variant: no
			// construction makes such a value, and zero initialization
			// may not either (indexed_instances.go).
			if found := tc.zeroExcludedVariant(varType); found != nil {
				tc.reportZeroExcludedVariant(stmt, varType, found)
				return
			}
		}
		// A binding holds a value, so its type is a value type
		// (docs/spec/20-types.md section 3.2). The name keeps its declared
		// type, so the uses that follow are not reported a second time.
		if !tc.requireValueType(stmt.Type, "variable "+stmt.Name.Value, varType, stmt.Value != nil) {
			tc.env.SetType(stmt.Name.Value, varType)
			return
		}
		tc.refuseUnitBinding(stmt, varType)
		savedDeclared := tc.initializerDeclaredType
		tc.initializerDeclaredType = varType
		defer func() { tc.initializerDeclaredType = savedDeclared }()

		// A target constant (`NAME: c.Int = c.const("ID", "<h.h>")`) is a
		// top-level binding whose value the target's C headers define
		// (docs/spec/92-ffi.md section 2.11): its shape is checked here
		// and its initializer is never checked as an expression.
		if call, isTargetConstant := TargetConstantCall(stmt.Value); isTargetConstant {
			// The initializer is the library's form by its place and is
			// read by no scope: it is marked as the library's here
			// (markLibraryCall).
			markLibraryCall(call)
			if tc.env != tc.globalEnv {
				d := tc.addTypeDiagnostic(stmt, CodeTargetConstant,
					fmt.Sprintf("target constant %s must be a top-level binding", stmt.Name.Value))
				d.AddNote("a c.const binding is static storage the C compiler initializes from the header's definition; declare it at package level and read it from functions (docs/spec/92-ffi.md section 2.11)")
			} else {
				tc.checkTargetConstant(stmt, call, varType)
			}
			tc.env.Set(stmt.Name.Value, GeneralizeWithFacts(varType, tc.env, GeneralizationFacts{}))
			return
		}

		if ContainsAtomicStorage(varType) && !atomicStorageBorrow(varType) {
			// Atomic-bearing storage (a cell, a record with cell fields, an
			// array of cells) is zero-initialized declaration only: it is
			// storage identity, never a copied value. A span of it is a
			// borrow (docs/spec/65-machine-memory.md section 1) and binds
			// like any span.
			if stmt.Value != nil {
				tc.addError(stmt, "Atomic[T] storage is zero-initialized at declaration; initialize with atomic_store_* afterward, and never copy it")
				return
			}
		}
		if ContainsBufferStorage(varType) {
			// A Buffer binding is created by c.own and nothing else
			// (docs/spec/92-ffi.md section 2.8): never copied from another
			// binding, never inside an array. A record holding a Buffer
			// field is built by its literal, from Buffer bindings, and
			// likewise never copied (section 2.8.6).
			_, direct := varType.(*BufferType)
			_, transition := tc.custodyTransitionCall(stmt.Value)
			_, isRecord := varType.(*RecordType)
			_, isLiteral := stmt.Value.(*ast.RecordLiteral)
			if isRecord && isLiteral {
				tc.bufferRecordInitializer = stmt.Value
			} else if isRecord {
				tc.addError(stmt, "variable %s: a record holding a Buffer is built only by its literal from Buffer bindings, and cannot be copied (docs/spec/92-ffi.md section 2.8.6)", stmt.Name.Value)
				return
			} else if !direct || stmt.Value == nil || (!isForeignOwnCall(stmt.Value) && !transition) {
				tc.addError(stmt, "variable %s: a Buffer[T] binding is created only by c.own[T](ptr, count) inside an unsafe block or by a custody transition extern, and cannot be copied or nested (docs/spec/92-ffi.md section 2.8)", stmt.Name.Value)
				return
			}
			if transition {
				tc.custodyInitializer = stmt.Value
			}
		}

		// If there's an initializer, check that it matches the type (with coercion)
		// Pass expected type for context-based inference (e.g., for integer literals)
		var initializerBindings Substitution
		beforeInitializer := len(tc.Diagnostics())
		if stmt.Value != nil {
			valueType := tc.checkExpression(stmt.Value, varType)
			if valueType != nil {
				// Use unification to check compatibility
				unifier := NewUnifier()
				sub := unifier.Unify(valueType, varType)
				if sub == nil {
					// Try assignability check as fallback
					if !tc.isAssignable(valueType, varType) {
						tc.addCodedError(stmt, CodeTypeMismatch, "variable %s: expected type %s, got %s", stmt.Name.Value, varType, valueType)
					}
				} else {
					// Unification discovers generic equations; the substituted
					// types must still pass the directional value-flow boundary.
					resolvedValue := sub.Apply(valueType)
					resolvedVariable := sub.Apply(varType)
					if !tc.isAssignable(resolvedValue, resolvedVariable) {
						tc.addCodedError(stmt, CodeTypeMismatch, "variable %s: expected type %s, got %s", stmt.Name.Value, resolvedVariable, resolvedValue)
					} else {
						// Commit equations for a blocked initializer only after
						// the complete declaration succeeds.
						varType = resolvedVariable
						initializerBindings = sub
					}
				}
			}
		}

		if initializerBindings != nil && !tc.hasErrorsSince(beforeInitializer) {
			tc.stageMonomorphicBindings(initializerBindings)
		}

		// Generalize the type (quantify over free type variables)
		scheme := GeneralizeWithFacts(varType, tc.env, deriveGeneralizationFacts(varType, stmt.Value, tc.env, tc))
		tc.env.Set(stmt.Name.Value, scheme)
	} else {
		// Type inference from initializer (HM-style)
		if stmt.Value != nil {
			if stmt.ReturnPlace {
				stmt.Value = tc.resolveReturnPlace(stmt.Value)
			}
			inferredType := tc.checkReturnOperandInitializer(stmt)
			var originalPlace ast.Expression
			if stmt.ReturnPlace && ownedReturnPlace(stmt.Value, inferredType) {
				originalPlace = stmt.Value
				stmt.Value = returnPlaceEvaluation(stmt.Token, originalPlace)
				stmt.ReturnPlace = false
				stmt.Type = &ast.Identifier{Token: stmt.Token, Value: "i32"}
				inferredType = tc.checkExpression(stmt.Value, &PrimitiveType{Name: "i32"})
			}
			if inferredType != nil {
				if accessor, unresolved := inferredType.(*FieldAccessorType); unresolved {
					tc.addCodedError(stmt.Value, CodeUndeterminedTypeParameter, "field accessor .%s needs an explicit function type or a contextual function argument", accessor.Field)
					return
				}
				if ContainsAtomicStorage(inferredType) && !atomicStorageBorrow(inferredType) {
					tc.addError(stmt.Value, "Atomic[T] storage cannot be inferred/copied into a value binding; declare a named Atomic[T] cell")
					return
				}
				if tc.rejectBufferValue(stmt.Value, inferredType, "copied into another binding") {
					return
				}
				// The inferred type is the type of a value as well
				// (docs/spec/20-types.md section 3.2).
				if !tc.requireValueType(stmt.Value, "variable "+stmt.Name.Value, inferredType, true) {
					tc.env.SetType(stmt.Name.Value, inferredType)
					return
				}
				tc.refuseUnitBinding(stmt, inferredType)
				// This is where a binding's inferred type is accepted. A
				// generic sum type it names without arguments has no
				// instantiation on a compiled lane
				// (inferred_arguments.go).
				tc.requireDeterminedArguments(stmt.Name, "variable "+stmt.Name.Value, inferredType, stmt)
				tc.requireTypedAccessor(stmt.Name, "variable "+stmt.Name.Value, inferredType)
				// A local that holds a function is called by its name,
				// however its type was found (called_binders.go).
				tc.noteCalledLocal(stmt, inferredType)
				// Generalize: convert to a type scheme
				scheme := GeneralizeWithFacts(inferredType, tc.env, deriveGeneralizationFacts(inferredType, stmt.Value, tc.env, tc))
				tc.env.Set(stmt.Name.Value, scheme)
				if originalPlace != nil {
					if tc.returnPlaces == nil {
						tc.returnPlaces = make(map[*TypeScheme]ast.Expression)
					}
					tc.returnPlaces[scheme] = originalPlace
				}
			}
		} else {
			tc.addError(stmt.Name, "variable %s: no type annotation and no initializer", stmt.Name.Value)
		}
	}
}

// isAssignable is the single ordinary value-flow boundary. It composes the
// proved semantic lattice with the separately specified representation-aware
// relations; semantic subtyping never silently chooses a runtime layout.
func (tc *TypeChecker) isAssignable(valueType, varType Type) bool {
	// Either side may be read from a declaration that names a record
	// declared after it (forward_records.go).
	valueType, varType = tc.declaredRecords(valueType), tc.declaredRecords(varType)
	// Each decision stands alone: what the compiled lanes refused in an
	// earlier one is not this one's (value_types.go).
	tc.valueTypes.refusedFlow = nil
	switch value := valueType.(type) {
	case *NeverType:
		// Bottom flows to every target (Oak.TypeLattice.bottom_le).
		return true
	case *PrimitiveType:
		target, ok := varType.(*PrimitiveType)
		if !ok {
			return false
		}
		if value == nil || target == nil {
			return value == target
		}
		if value.Equals(target) {
			return true
		}
		// A refined target requires its own predicate. Only fixed-width
		// integers of the same signedness support implicit widening.
		if target.Refinement != "" && value.Refinement != target.Refinement {
			return false
		}
		from, to := tc.getBitWidth(value.Name), tc.getBitWidth(target.Name)
		return from != 0 && from <= to && value.Name[0] == target.Name[0]
	default:
		return tc.representationPreservingAssignable(valueType, varType)
	}
}

// representationPreservingAssignable contains the static compatibility
// relations which keep one runtime representation. It is deliberately
// directional and recursive; Type.Equals is broader and cannot safely decide
// lattice identity or nested value flow.
func (tc *TypeChecker) representationPreservingAssignable(valueType, targetType Type) bool {
	if !tc.languageAdmitsFlow(valueType, targetType) {
		return false
	}
	// Two declared records are two representations, and the C backend
	// converts neither to the other: a restriction of the compiled lanes,
	// until the language decides the flow (docs/spec/20-types.md section
	// 5.1; value_types.go). The language admits this flow, so the refusal
	// is the lanes' alone, and the diagnostic that reports it is marked as
	// theirs (explainRecordFlow).
	if tc.compiledLanesRefuseFlow(valueType, targetType) {
		tc.valueTypes.refusedFlow = &refusedRecordFlow{value: valueType.(*RecordType), target: targetType.(*RecordType)}
		return false
	}
	return true
}

// languageAdmitsFlow is representationPreservingAssignable without the
// restriction of the compiled lanes: the relation of the language.
func (tc *TypeChecker) languageAdmitsFlow(valueType, targetType Type) bool {
	if latticeAtomIdentical(valueType, targetType) {
		return true
	}

	if narrowed, ok := valueType.(*NarrowedADTVariantType); ok {
		switch target := targetType.(type) {
		case *ADTType:
			return len(narrowed.TypeArgs) == 0 && narrowed.ADTName == target.Name
		case *GenericType:
			return narrowed.ADTName == target.Name &&
				latticeTypeListsIdentical(narrowed.TypeArgs, target.TypeArgs, false)
		}
	}

	if target, ok := targetType.(*RecordType); ok && !target.Struct {
		source, sourceIsRecord := valueType.(*RecordType)
		if !sourceIsRecord || (!target.Open && len(source.Fields) != len(target.Fields)) {
			return false
		}
		for name, required := range target.Fields {
			actual, present := source.Fields[name]
			if !present || !latticeAtomIdentical(actual, required) {
				return false
			}
		}
		return true
	}

	if value, ok := valueType.(*ArrayType); ok && (value.IsSlice || value.IsSpan) {
		target, targetIsArray := targetType.(*ArrayType)
		return targetIsArray && (target.IsSlice || target.IsSpan) &&
			value.Length == target.Length && value.IsSlice == target.IsSlice &&
			value.IsSpan == target.IsSpan &&
			latticeAtomIdentical(value.ElementType, target.ElementType) &&
			alignmentFactFlows(value.Align, target.Align)
	}

	if value, ok := valueType.(*FunctionType); ok {
		target, targetIsFunction := targetType.(*FunctionType)
		return targetIsFunction && sameTypeModuloAlignment(value, target) &&
			tc.alignmentAssignable(value, target)
	}

	return false
}

// sameTypeModuloAlignment recognizes only the representation-identical
// function signatures for which alignmentAssignable supplies the directional
// contract order. Other compatibility relations do not become function
// variance implicitly.
func sameTypeModuloAlignment(left, right Type) bool {
	switch left := left.(type) {
	case *ArrayType:
		right, ok := right.(*ArrayType)
		return ok && left.Length == right.Length && left.IsSlice == right.IsSlice &&
			left.IsSpan == right.IsSpan && latticeAtomIdentical(left.ElementType, right.ElementType)
	case *FunctionType:
		right, ok := right.(*FunctionType)
		if !ok || left.Variadic != right.Variadic || len(left.Parameters) != len(right.Parameters) {
			return false
		}
		for index := range left.Parameters {
			if !sameTypeModuloAlignment(left.Parameters[index], right.Parameters[index]) {
				return false
			}
		}
		return sameTypeModuloAlignment(left.ReturnType, right.ReturnType)
	default:
		return latticeAtomIdentical(left, right)
	}
}

func (tc *TypeChecker) checkAssignmentStatement(stmt *ast.AssignmentStatement) {
	before := len(tc.Diagnostics())
	tc.beginMonomorphicTransaction()
	defer func() {
		tc.finishMonomorphicTransaction(!tc.hasErrorsSince(before))
	}()

	// Assignment: x = expr
	// Rule: x must already be bound in the current scope, otherwise it's a compile-time error
	// This prevents accidental "silent declaration by typo" (e.g., cont = 1 vs count = 1)
	varScheme, ok := tc.env.Get(stmt.Name.Value)
	if !ok {
		tc.addCodedError(stmt.Name, CodeUndefinedName, "undefined variable: %s", stmt.Name.Value)
		return
	}
	if tc.CompiledLaneChecks() && tc.declaredFunctions[varScheme] {
		// A declared function is code, not storage: the compiled lanes emit
		// its name as a C function designator, so an assignment has nothing
		// to store into. A command that generates no code runs the
		// assignment in its environment, as it did
		// (docs/spec/90-backend.md section 5b).
		d := tc.addTypeDiagnostic(stmt.Name, CodeFunctionNotAssignable,
			fmt.Sprintf("function %s is not assignable", stmt.Name.Value))
		d.AddNote("a function declaration binds a code pointer; the compiled lanes emit its name as a C function designator, which no assignment can store into")
		d.AddHelp(fmt.Sprintf("bind the function to a variable, `value := %s`, and assign to the variable", stmt.Name.Value))
		tc.noteCompiledLaneRefusal(d)
		return
	}
	// The name of a type holds no value to replace (type_names.go).
	tc.refuseTypeNameAsValue(stmt.Name, stmt.Name.Value, varScheme, "a value is assigned")

	// Variable exists - this is a real assignment
	// Instantiate the scheme to get the actual type
	unifier := NewUnifier()
	varType := Instantiate(varScheme, unifier)
	if _, isBuffer := varType.(*BufferType); isBuffer {
		tc.addError(stmt, "Buffer[T] bindings are not reassignable: a buffer is created once by c.own and ended by c.disown (docs/spec/92-ffi.md section 2.8)")
		return
	}
	if _, atomic := varType.(*AtomicType); atomic {
		tc.addError(stmt, "Atomic[T] cells are not assignable; use an atomic_store_* operation")
		return
	}
	if _, isTargetConstant := tc.targetConstants[stmt.Name.Value]; isTargetConstant {
		// A target constant is the target's value, read-only static
		// storage (docs/spec/92-ffi.md section 2.11).
		d := tc.addTypeDiagnostic(stmt, CodeTargetConstant,
			fmt.Sprintf("target constant %s is not assignable", stmt.Name.Value))
		d.AddNote("a c.const binding holds the value the target's header defines; bind a mutable copy if you need one")
		return
	}
	if tc.IsMeasured(stmt.Name.Value) {
		// A measured constant is the load's value, fixed for the run
		// (docs/spec/60-effects-allocation.md section 10b).
		d := tc.addTypeDiagnostic(stmt, CodeMeasuredConstant,
			fmt.Sprintf("measured constant %s is not assignable", stmt.Name.Value))
		d.AddNote("a measured constant takes its value once, at load, within its declared range; bind a mutable copy if you need one")
		return
	}

	// Check that assigned value matches variable type (with coercion)
	valueType := tc.checkExpression(stmt.Value, varType) // Pass expected type for context-based inference
	if valueType != nil {
		if !tc.isAssignable(valueType, varType) {
			// Provide helpful error message with suggestion for narrowing
			if varPrim, ok := varType.(*PrimitiveType); ok {
				if valuePrim, ok := valueType.(*PrimitiveType); ok {
					// Both are primitives - check if this is a narrowing case
					if varPrim.Name[0] == valuePrim.Name[0] { // Same signedness
						varWidth := tc.getTypeWidth(varPrim.Name)
						valueWidth := tc.getTypeWidth(valuePrim.Name)
						if varWidth < valueWidth {
							// This is a narrowing case - suggest narrowing function
							tc.addCodedError(stmt, CodeTypeMismatch, "assignment: variable %s has type %s, cannot assign %s (use %s_trunc_%s(...) or %s_checked_%s(...) for narrowing)",
								stmt.Name.Value, varType, valueType, varPrim.Name, valuePrim.Name, varPrim.Name, valuePrim.Name)
							return
						}
					}
				}
			}
			tc.addCodedError(stmt, CodeTypeMismatch, "assignment: variable %s has type %s, cannot assign %s", stmt.Name.Value, varType, valueType)
		}
	}
	if valueType != nil && !tc.hasErrorsSince(before) {
		tc.recordScalarGlobalWrite(stmt, valueType)
	}
}

func (tc *TypeChecker) checkFunctionStatement(stmt *ast.FunctionStatement) {
	if stmt != nil && stmt.Name != nil && (stmt.Name.Value == "str_from_utf8" || stmt.Name.Value == "str_bytes") {
		tc.addError(stmt.Name, "%s is a reserved string-view builtin", stmt.Name.Value)
		return
	}
	before := len(tc.Diagnostics())
	tc.beginMonomorphicTransaction()
	defer func() {
		tc.finishMonomorphicTransaction(!tc.hasErrorsSince(before))
	}()

	// Check for nil function statement
	if stmt == nil {
		return
	}
	if stmt.Theorem && !tc.checkTheoremShape(stmt) {
		return
	}

	// Check for nil function name
	if stmt.Name == nil {
		tc.addError(stmt, "function statement: missing function name")
		return
	}

	// A refinement is constructed by a call of its name wherever the type
	// is in scope, so a function declared inside a body does not take the
	// name (refinements.go).
	if tc.refusesRefinementName(stmt) {
		return
	}
	if _, instance := tc.specializationNames[stmt.Name.Value]; instance {
		tc.instanceBodies++
		defer func() { tc.instanceBodies-- }()
	}
	if !tc.insideBody() {
		tc.changedByFunctions = nil
		tc.widenedBindings = nil
	}

	// Extern bindings have no Oak body: validate the boundary signature and
	// register the declared type (docs/spec/92-ffi.md section 2.3). Nested
	// bindings that the predeclare pass never saw are validated here.
	if stmt.ExternSymbol != "" {
		if !tc.checkedExterns[stmt] {
			tc.checkedExterns[stmt] = true
			tc.checkExternFunction(stmt)
		}
		return
	}

	// A function declared inside a body has its region parameters erased
	// here, where one of the package has them erased before any
	// declaration is checked (typechecker/regions.go).
	if tc.insideBody() {
		tc.eraseLocalFunctionRegions(stmt)
	}

	// An extensible-record parameter describes a family of concrete ABIs,
	// not one layout. Register a representation template and check each
	// concrete call-site specialization through the ordinary safety gates.
	if stmt.Receiver == nil && hasOpenRowParameters(stmt) {
		tc.registerRowFunctionTemplate(stmt)
		// A template is held to the scope it is declared in, as the
		// function it is at a type is (typechecker/genericfn.go).
		tc.holdTemplateToItsScope(stmt)
		// A template declared inside a body may not read a binding of the
		// function around it, where code is generated: as the function it
		// is at a type (typechecker/closures.go).
		tc.checkLocalFunctionCaptures(stmt)
		return
	}

	// A definition-less declaration is legal only as the typed interface of
	// an asm unit's function (docs/spec/94-assembler.md §2); the compilation
	// marks it AsmBacked when the unit's matching signature exists.
	if stmt.Body == nil {
		if stmt.AsmBacked {
			tc.checkAsmBoundary(stmt)
			return
		}
		tc.addError(stmt, "function %s needs a definition ('= expression', a brace block) or an asm unit providing its body", stmt.Name.Value)
		return
	}
	if stmt.AsmBacked {
		// An Oak fallback body beside an asm unit: the signature must still
		// be an asm-boundary signature; the body is checked as usual below.
		tc.checkAsmBoundary(stmt)
	}

	// An UNCONSTRAINED generic function declaration is a template:
	// registered, never checked generically — each instantiation is
	// specialized and checked with concrete types
	// (typechecker/genericfn.go), the record-template precedent applied to
	// functions. Constraint-carrying generics ([T: Position]) keep the
	// constraint-checking path and its structured diagnostics; their
	// monomorphization is the recorded next step.
	if len(stmt.TypeParams) > 0 && stmt.Receiver == nil && !typeParamsConstrained(stmt.TypeParams) {
		tc.registerFunctionTemplate(stmt)
		// Its binders are held to the scope it stands in, here, where
		// that scope is (holdTemplateToItsScope).
		tc.holdTemplateToItsScope(stmt)
		tc.checkLocalFunctionCaptures(stmt)
		return
	}
	// declarationOnly marks a package-level constrained generic whose body
	// is checked at its declaration but whose declaration leaves the
	// program for its specializations (local_instances.go).
	declarationOnly := false
	// A CONSTRAINED generic function keeps the contract path below — its
	// body is checked once against the constraint (a field outside the
	// contract is a declaration-time error) and every call checks its
	// argument (OAK-T0104) — and is additionally a template: each satisfied
	// call specializes it for emission (typechecker/genericfn.go).
	if len(stmt.TypeParams) > 0 && stmt.Receiver == nil {
		// The body below is checked against the contract, but a
		// package-level constrained generic is a template that leaves
		// the program for its specializations, which carry no local
		// declaration (genericfn.go): a local instance this check makes
		// is not placed in the tree (local_instances.go).
		declarationOnly = !tc.insideBody()
		tc.registerFunctionTemplate(stmt)
	}

	// Extract type parameters and constraints
	typeVars := []string{}
	constraints := []Constraint{}

	if stmt.TypeParams != nil {
		for _, tp := range stmt.TypeParams {
			typeVars = append(typeVars, tp.Name.Value)

			// Extract constraint if present
			// Constraints can be single interfaces or intersections (A & B & C)
			if tp.Constraint != nil && !isConstParameter(tp) {
				interfaces := tc.extractInterfacesFromConstraint(tp.Constraint)
				if len(interfaces) > 0 {
					constraints = append(constraints, Constraint{
						Var:        tp.Name.Value,
						Interfaces: interfaces,
					})
				}
			}
		}
	}

	// Create new environment for function parameters and bind source-level
	// type variables before resolving the signature. Constraint metadata stays
	// checker-local and does not participate in representation or type identity.
	funcEnv := NewEnclosedTypeEnvironment(tc.env)
	bindConstrainedTypeVars(funcEnv, typeVars, constraints)
	if !tc.validateGenericConstraints(constraints, funcEnv, stmt) {
		return
	}

	// If this is a method, add receiver to the environment
	if stmt.Receiver != nil {
		// Check for shadowing: receiver name must not conflict with outer scope
		if tc.shadowsVisibleBinding(stmt.Receiver.Name.Value, stmt.Receiver.Name.Token) {
			tc.addCodedError(stmt.Receiver.Name, CodeRedeclared, "receiver '%s' already declared in outer scope; Oak does not allow shadowing", stmt.Receiver.Name.Value)
			return
		}
		receiverType := tc.parseTypeExpressionInEnv(stmt.Receiver.Type, funcEnv)
		if receiverType == nil {
			tc.addError(stmt.Receiver.Type, "method %s: invalid receiver type", stmt.Name.Value)
			return
		}
		// A receiver is the method's first parameter.
		tc.requireValueType(stmt.Receiver.Type, fmt.Sprintf("receiver %s of %s", stmt.Receiver.Name.Value, stmt.Name.Value), receiverType, false)
		funcEnv.SetType(stmt.Receiver.Name.Value, receiverType)
		// A method the code generator has no function for
		// (method_lowering.go).
		tc.refuseUnloweredMethod(stmt)
	}

	// Parse parameter types from function signature
	paramTypes := []Type{}
	paramNames := make(map[string]bool)
	for _, param := range stmt.Parameters {
		// Check for shadowing: parameter name must not conflict with outer scope or other parameters.
		// A specialization re-checks a template body that already passed
		// this rule in its own declaration scope; globals declared between
		// the template and the instantiating call are not shadowing.
		if !tc.checkingSpecialization && (tc.shadowsVisibleBinding(param.Name.Value, param.Name.Token) || tc.respelledOverBinding(param.Name)) {
			tc.addCodedError(param.Name, CodeRedeclared, "parameter '%s' already declared in outer scope; Oak does not allow shadowing", writtenName(param.Name))
			return
		}
		if paramNames[param.Name.Value] {
			tc.addCodedError(param.Name, CodeRedeclared, "duplicate parameter name '%s'; Oak does not allow shadowing", param.Name.Value)
			return
		}
		paramNames[param.Name.Value] = true
		paramType := tc.parseTypeExpressionInEnv(param.Type, funcEnv)
		if paramType == nil {
			// Default to i32 if type parsing fails
			paramType = &PrimitiveType{Name: "i32"}
		}
		if ContainsAtomicStorage(paramType) && !atomicStorageBorrow(paramType) {
			tc.addError(param.Type, "Atomic[T] storage cannot be passed by value; borrow it as a span of cells or of records holding cells (`[*]Atomic[u32]`, `[*]Cursor`) — docs/spec/65-machine-memory.md section 1")
			return
		}
		if tc.rejectBufferValue(param.Type, paramType, "a parameter") {
			return
		}
		// A parameter receives a value (docs/spec/20-types.md section 3.2).
		tc.requireValueType(param.Type, fmt.Sprintf("parameter %s of %s", param.Name.Value, stmt.Name.Value), paramType, false)
		// A compiled lane has no storage for one of type `()`
		// (value_types.go).
		tc.refuseUnitParameter(param.Type, writtenName(param.Name), paramType)
		if param.Variadic {
			// The body sees the trailing parameter as a read-only view of a
			// caller-owned argument array (docs/spec/10-syntax.md).
			paramType = &ArrayType{Length: -1, IsSlice: true, ElementType: paramType}
		}
		paramTypes = append(paramTypes, paramType)
		funcEnv.SetType(param.Name.Value, paramType)
	}
	isVariadic := len(stmt.Parameters) > 0 && stmt.Parameters[len(stmt.Parameters)-1].Variadic

	// Parse return type
	returnType := tc.parseTypeExpressionInEnv(stmt.ReturnType, funcEnv)
	// The result as the declaration gave it: nil where it gave none, or
	// one that did not resolve and has said why (propagation.go).
	declaredResult := returnType
	if returnType == nil {
		returnType = &UnitType{}
	}
	if ContainsAtomicStorage(returnType) {
		tc.addError(stmt.ReturnType, "Atomic[T] storage cannot be returned by value in v1")
		return
	}
	if tc.rejectBufferValue(stmt.ReturnType, returnType, "returned") {
		return
	}
	// A result is a value, or never (docs/spec/20-types.md section 3.2).
	if stmt.ReturnType != nil {
		tc.requireValueType(stmt.ReturnType, fmt.Sprintf("function %s: result", stmt.Name.Value), returnType, true)
	}

	// Pre-bind the declared signature so the body can reference itself:
	// recursion is legal, with its stack discipline governed separately
	// (docs/spec/85-discipline.md). A method's name is no binding in its own
	// body: the method is reached through a receiver, and an unqualified
	// call uses the package function (docs/spec/83-modules.md §2). Bound
	// here, the name hid that function behind the method's signature, so
	// `down(k)` inside `fn (c: Counter) down` was checked as the method and
	// run as the function. The binding is kept so that a call can be told
	// to resolve to it (ast.CallSelf).
	outerSelf := tc.selfSignature
	tc.selfSignature = nil
	if stmt.Receiver == nil {
		funcEnv.SetType(stmt.Name.Value, &FunctionType{
			Parameters: paramTypes,
			ReturnType: returnType,
			Variadic:   isVariadic,
		})
		tc.selfSignature = funcEnv.store[stmt.Name.Value]
		tc.noteDeclaredFunction(tc.selfSignature)
	}
	// A function declared inside a body may not read a binding of the
	// function around it (typechecker/closures.go).
	tc.checkLocalFunctionCaptures(stmt)

	// Save current environment and switch to function environment
	oldEnv := tc.env
	tc.env = funcEnv

	// Type check function body, inferring literals against the declared
	// return type.
	savedLoopDepth := tc.loopDepth
	tc.loopDepth = 0
	outerFacts := tc.enterCallableFacts(stmt.Parameters, paramTypes)
	outerCallable := tc.enterCallable(declaredResult)
	if declarationOnly {
		// The local instances this body makes have no declaration to be
		// placed after (local_instances.go). They are still checked here,
		// for the contract's diagnostics.
		tc.declarationOnlyBodies++
		defer func() { tc.declarationOnlyBodies-- }()
	}
	bodyType := tc.checkExpression(stmt.Body, returnType)
	tc.callable = outerCallable
	tc.selfSignature = outerSelf
	tc.extentFacts = outerFacts
	tc.loopDepth = savedLoopDepth
	if bodyType == nil {
		bodyType = &UnitType{}
	}

	// Check the body through the same expected-position relation as arguments,
	// initializers, assignments, and match arms. In particular, never is
	// bottom and a refined value may flow to its base representation.
	if tc.valueFailed(stmt.Body) {
		// The body's value did not check and has said why. It is not the
		// unit value, and there is no type to hold the result to: "expected
		// return type i32, got ()" would be the same cause again
		// (failed.go, docs/spec/15-diagnostics.md section 9).
	} else if !tc.isAssignable(bodyType, returnType) {
		if bodyType.Equals(returnType) && !tc.alignmentAssignable(bodyType, returnType) {
			// The declared fact on a returned view or span is a claim about
			// the body, checked like any other position (docs/spec/50-borrowing.md
			// section 2a): a declaration may not claim more than the borrow gives.
			tc.addError(stmt, "function %s: returns %s, but the body yields %s: a declaration may not claim more than the borrow gives", stmt.Name.Value, returnType, bodyType)
		} else {
			// A specialization is named as the source applies its template,
			// drop[u8], not by its symbol (docs/spec/15-diagnostics.md
			// section 4).
			tc.addCodedError(whereValueEnds(stmt.Body, bodyType, stmt), CodeTypeMismatch, "function %s: expected return type %s, got %s", tc.SourceSpellingOfName(stmt.Name.Value), returnType, bodyType)
			tc.helpFunctionTypeBinding(stmt, bodyType, returnType)
		}
	} else if !tc.alignmentAssignable(bodyType, returnType) {
		// The declared fact on a returned view or span is a claim about
		// the body, checked like any other position (docs/spec/50-borrowing.md
		// section 2a): a declaration may not claim more than the borrow gives.
		tc.addError(stmt, "function %s: returns %s, but the body yields %s: a declaration may not claim more than the borrow gives", stmt.Name.Value, returnType, bodyType)
	}

	// Restore environment
	tc.env = oldEnv

	// Preserve any persistent state committed by callers that appeared before
	// this declaration; finalization must not reopen a barred generic.
	key := CallableBindingName(stmt)
	predeclared, _ := tc.env.Get(key)

	// Store function type in environment
	funcType := &FunctionType{
		Parameters: paramTypes,
		ReturnType: returnType,
		Variadic:   isVariadic,
	}

	// A named function is a closure binding too. Captured authority and unsafe
	// assumptions gate both inferred and explicitly declared quantification.
	functionFacts := functionStatementCaptureFacts(stmt, funcEnv)
	funcScheme := GeneralizeWithFacts(funcType, tc.env, functionFacts)

	// Explicit type parameters remain quantified only when the closure evidence
	// permits generalization; annotations never erase authority barriers.
	if len(typeVars) > 0 || len(constraints) > 0 {
		quantified := typeVars
		if !functionFacts.Safe() {
			quantified = nil
		}
		funcScheme = &TypeScheme{
			TypeVars:               quantified,
			Constraints:            constraints,
			Type:                   funcScheme.Type,
			GeneralizationBarriers: funcScheme.GeneralizationBarriers,
			Monomorphic:            funcScheme.Monomorphic,
		}
	}

	if predeclared != nil && predeclared.Monomorphic != nil &&
		funcScheme.GeneralizationBarriers != 0 {
		predeclared.Constraints = constraints
		predeclared.GeneralizationBarriers |= funcScheme.GeneralizationBarriers
		funcScheme = predeclared
	}
	tc.env.Set(key, funcScheme)
	tc.noteBodyMethod(stmt, funcScheme)
	if tc.insideBody() {
		// The name of a function declared inside a body is a function to
		// what follows it there, not a value the body holds
		// (typechecker/closures.go).
		tc.noteDeclaredFunction(funcScheme)
		// Its signature is kept by its declaration for the borrow
		// checker, which reads a function of the package by name. A
		// template checked against its contract has none: its instances
		// are the functions.
		if info := tc.env.borrowMetadata(); info != nil && stmt.Receiver == nil && len(stmt.TypeParams) == 0 {
			if info.localFunctions == nil {
				info.localFunctions = make(map[*ast.FunctionStatement]*FunctionType)
			}
			info.localFunctions[stmt] = funcType
		}
	} else if stmt.Receiver == nil {
		// A function of the package is code, not storage: the compiled
		// lanes emit its name as a C function designator, so an assignment
		// to it is refused where code is generated (typechecker.go).
		tc.noteDeclaredFunction(funcScheme)
	}
}

func (tc *TypeChecker) checkADTType(stmt *ast.ADTType) {
	// A refinement declaration is a named base type with a predicate
	// (typechecker/refinements.go), never a sum type.
	if stmt.Refinement != nil {
		tc.checkRefinementType(stmt)
		return
	}
	// Check if this is a record type definition: Name: type = { field: Type, ... }
	// Record type definitions are parsed as ADTType with a single variant that has a record literal
	if len(stmt.Variants) == 1 {
		variant := stmt.Variants[0]
		// Check if the variant has a record literal (this indicates a record type definition)
		if variant.Literal != nil {
			if recordLit, ok := variant.Literal.(*ast.RecordLiteral); ok {
				// A generic record declaration is a template: fields are
				// validated per instantiation (typechecker/mono.go).
				if len(stmt.TypeParams) > 0 {
					if tc.recordTemplates == nil {
						tc.recordTemplates = make(map[string]*ast.ADTType)
					}
					tc.recordTemplates[stmt.Name.Value] = stmt
					return
				}
				// This is a record type definition
				tc.checkRecordTypeDefinition(stmt.Name.Value, recordLit)
				// Store the record type in the environment with its nominal
				// name, so the backend can emit the declared struct.
				recordType := tc.parseRecordTypeFromLiteral(recordLit)
				if named, isRecord := recordType.(*RecordType); isRecord {
					named.Name = stmt.Name.Value
				}
				if recordType != nil {
					tc.env.Set(stmt.Name.Value, typeNameScheme(Generalize(recordType, tc.env)))
				}
				return
			}
			// Check if this is an intersection expression (type composition)
			if infixExpr, ok := variant.Literal.(*ast.InfixExpression); ok && infixExpr.Operator == "&" {
				// This is an intersection type: Type1 & Type2 & { ... }
				// Parse it as a type expression and normalize to a record type
				intersectionType := tc.parseTypeExpression(variant.Literal)
				if intersectionType == nil {
					return
				}
				// If it's an IntersectionType, we need to normalize it to a RecordType
				if intersection, ok := intersectionType.(*IntersectionType); ok {
					// Collect all record types from the intersection and merge them
					recordType := tc.normalizeIntersectionToRecord(intersection, variant.Literal)
					if recordType != nil {
						// Composition forms a semantic record and selects no
						// representation (docs/spec/40-records.md section
						// 10): the name is a constraint on every lane, and
						// no compiled lane stores a value of it
						// (value_types.go).
						tc.noteComposedRecord(stmt.Name.Value, recordType)
						tc.env.Set(stmt.Name.Value, typeNameScheme(Generalize(recordType, tc.env)))
					}
				} else if recordType, ok := intersectionType.(*RecordType); ok {
					// Already a record type
					tc.env.Set(stmt.Name.Value, typeNameScheme(Generalize(recordType, tc.env)))
				}
				return
			}
		}
		// Check if this is a type alias: Name: type = TypeName
		// If the variant has no name or the name matches the type name, it might be an alias
		if VariantNamesDeclaration(variant, stmt.Name.Value) && variant.Payload != nil && variant.Literal == nil {
			// This might be a type alias, but we'll handle it as an ADT for now
		}
	}

	// What remains is a sum type. A const parameter on one has no instance
	// on any lane, and a payload that applies View or Span to the sum
	// type's own parameter is a template (type_arguments.go).
	tc.checkConstParameterOfSum(stmt)
	tc.noteTemplateRegions(stmt)

	// Register the ADT type in the typechecker's adtTypes map FIRST
	// This allows variant checking to reference the ADT type
	adtType := &object.ADTType{
		Name:       stmt.Name.Value,
		TypeParams: make([]string, 0, len(stmt.TypeParams)),
		Variants:   []*object.ADTVariantDef{},
	}
	for _, param := range stmt.TypeParams {
		adtType.TypeParams = append(adtType.TypeParams, param.Name.Value)
	}

	for _, variant := range stmt.Variants {
		variantDef := &object.ADTVariantDef{Name: variant.Name.Value, Excluded: variant.Excluded}
		if variant.Payload != nil {
			variantDef.Payload = variant.Payload.String()
			variantDef.PayloadType = variant.Payload
		}

		if variant.Result == nil {
			variantDef.ResultName = stmt.Name.Value
			variantDef.ResultIndices = append([]string(nil), adtType.TypeParams...)
		} else {
			resultName, indices, err := constructorResultSyntax(variant.Result)
			if err != nil || resultName != stmt.Name.Value || len(indices) != len(adtType.TypeParams) {
				d := tc.addTypeDiagnostic(variant.Result, CodeGADTResultInvalid, "invalid indexed constructor result")
				d.AddNote(fmt.Sprintf("constructor %s must return %s with %d type indices", variant.Name.Value, stmt.Name.Value, len(adtType.TypeParams)))
				d.AddHelp("write the result as the enclosing ADT applied to exactly its declared type indices")
			} else {
				variantDef.ResultName = resultName
				variantDef.ResultIndices = indices
			}
		}
		adtType.Variants = append(adtType.Variants, variantDef)
	}

	tc.adtTypes[stmt.Name.Value] = adtType
	tc.adtPayloadTypes[stmt.Name.Value] = make(map[string]Type)
	tc.declareSumTemplate(stmt)

	// Now verify the ADT is well-formed (after registration)
	variantNames := make(map[string]bool)

	for _, variant := range stmt.Variants {
		variantName := variant.Name.Value

		// Check for duplicate variants
		if variantNames[variantName] {
			tc.addError(stmt, "ADT %s: duplicate variant %s", stmt.Name.Value, variantName)
			continue
		}
		variantNames[variantName] = true

		// Check payload type if present
		if variant.Payload != nil {
			payloadType := tc.declaredPayloadType(stmt, variant.Payload)
			if ContainsAtomicStorage(payloadType) {
				tc.addError(variant.Payload, "Atomic[T] cannot be embedded in ADT payloads in v1")
			}
			if payloadType == nil {
				tc.addError(variant.Payload, "ADT %s variant %s: invalid payload type", stmt.Name.Value, variantName)
			} else {
				// A payload is stored in the sum's value
				// (docs/spec/20-types.md section 3.2).
				tc.requireValueType(variant.Payload, fmt.Sprintf("ADT %s variant %s: payload", stmt.Name.Value, variantName), payloadType, false)
				tc.adtPayloadTypes[stmt.Name.Value][variantName] = payloadType
			}
		}

		// Check literal tag if present
		// Skip if this is a record type definition (record literal in type context)
		if variant.Literal != nil {
			// Don't check record literals as expressions - they're type definitions
			if _, isRecordLiteral := variant.Literal.(*ast.RecordLiteral); isRecordLiteral {
				// This is a record type definition, skip expression checking
				continue
			}
			// Don't check intersection expressions as value expressions - they're type compositions
			if infixExpr, ok := variant.Literal.(*ast.InfixExpression); ok && infixExpr.Operator == "&" {
				// This is an intersection type expression - skip expression checking
				// It will be handled when we process the type definition
				continue
			}
			literalType := tc.checkExpression(variant.Literal)
			if literalType == nil {
				tc.addError(variant.Literal, "ADT %s variant %s: invalid literal tag", stmt.Name.Value, variantName)
			} else {
				// Verify literal tag type consistency across variants
				tc.checkADTVariantLiteralTag(stmt.Name.Value, variantName, variant.Literal, literalType)
			}
		}
	}

	// Check that ADT has at least one variant
	if len(stmt.Variants) == 0 {
		tc.addError(stmt, "ADT %s: must have at least one variant", stmt.Name.Value)
		return
	}
}

// checkRecordTypeDefinition type checks a record type definition
func (tc *TypeChecker) checkRecordTypeDefinition(typeName string, recordLit *ast.RecordLiteral) {
	if tc.recordDecls == nil {
		tc.recordDecls = map[string]*ast.RecordLiteral{}
	}
	tc.recordDecls[typeName] = recordLit
	// A packed container places fields densely; a raised member alignment
	// contradicts that placement. Rejected here, fail-closed in the backend.
	if recordLit.Layout != nil && recordLit.Layout.Packed {
		for _, field := range recordLit.FieldOrder {
			if field.Align != 0 {
				tc.addError(field.Value, "record type %s: field %s declares align inside a packed record; packing and raised member alignment contradict", typeName, field.Name)
			}
		}
	}
	// Typed field tags check against declared schemas (typechecker/tags.go).
	for _, field := range recordLit.FieldOrder {
		tc.checkFieldTags(typeName, field)
	}
	// Check that all fields have valid type annotations
	fieldNames := make(map[string]bool)
	for _, fieldName := range recordLit.FieldNames() {
		fieldExpr := recordLit.Fields[fieldName]
		// Check for duplicate field names
		if fieldNames[fieldName] {
			// Use the record literal as the node if available, otherwise nil
			tc.addError(nil, "record type %s: duplicate field name %s", typeName, fieldName)
			continue
		}
		fieldNames[fieldName] = true

		// Parse field type from the expression
		// In a record type definition, fieldExpr should be a type expression (identifier)
		fieldType := tc.parseTypeExpression(fieldExpr)
		// A record may hold a Buffer[T, S] as a field (docs/spec/92-ffi.md
		// section 2.8.6): the record then carries the custody. Deeper
		// nesting — a record of records, an array — stays outside.
		if _, directBuffer := fieldType.(*BufferType); !directBuffer && tc.rejectBufferValue(fieldExpr, fieldType, "a record field") {
			return
		}
		if !atomicFieldShapeLegal(fieldType) {
			tc.addError(fieldExpr, "Atomic[T] may be a field or an owned array of cells; deeper embeddings are not supported in v1")
		}
		// A packed record places fields densely, so an Atomic[T] field can
		// land unaligned — misaligned C11 _Atomic access is undefined
		// behavior and never lock-free. Rejected outright.
		if recordLit.Layout != nil && recordLit.Layout.Packed && fieldType != nil && ContainsAtomicStorage(fieldType) {
			tc.addError(fieldExpr, "record type %s: packed records cannot contain atomic storage (field %s); misaligned atomics are undefined behavior", typeName, fieldName)
		}
		// A field is stored in the record's value
		// (docs/spec/20-types.md section 3.2).
		if fieldType != nil {
			tc.requireFieldType(fieldExpr, fmt.Sprintf("record type %s field %s", typeName, fieldName), fieldType)
		}
		if fieldType == nil {
			// fieldExpr might be an expression, try to use it as a node
			if node, ok := fieldExpr.(ast.Node); ok {
				tc.addError(node, "record type %s field %s: invalid type", typeName, fieldName)
			} else {
				tc.addError(nil, "record type %s field %s: invalid type", typeName, fieldName)
			}
		}
	}
}

// parseRecordTypeFromLiteral parses a RecordType from a record literal used
// in a type definition, preserving declaration order (layout-significant:
// docs/spec/40-records.md).
func (tc *TypeChecker) parseRecordTypeFromLiteral(recordLit *ast.RecordLiteral) Type {
	fields := make(map[string]Type)
	order := make([]string, 0, len(recordLit.FieldOrder))
	for _, field := range recordLit.FieldOrder {
		fieldType := tc.parseTypeExpression(field.Value)
		if fieldType == nil {
			return nil
		}
		fields[field.Name] = fieldType
		order = append(order, field.Name)
	}
	// Defense in depth: fields that reached the map without an order entry
	// (older construction paths) are appended deterministically.
	if len(order) < len(recordLit.Fields) {
		missing := make([]string, 0)
		for fieldName := range recordLit.Fields {
			if _, present := fields[fieldName]; !present {
				missing = append(missing, fieldName)
			}
		}
		sort.Strings(missing)
		for _, fieldName := range missing {
			fieldType := tc.parseTypeExpression(recordLit.Fields[fieldName])
			if fieldType == nil {
				return nil
			}
			fields[fieldName] = fieldType
			order = append(order, fieldName)
		}
	}

	// A declaration with no fields keeps its record type: a named empty
	// struct is nominally distinct from Unit and from every other empty
	// struct (docs/spec/40-records.md section 11, docs/spec/20-types.md
	// section 2), which is what lets it serve as a phantom marker. No
	// compiled lane stores a value of it (value_types.go).
	//
	// The struct keyword commits the declaration to concrete ordered
	// representation — and, once named, to nominal identity. A plain
	// { ... } declaration stays a structural shape.
	return &RecordType{Fields: fields, Order: order, Struct: recordLit.Token.TokenKind == token.STRUCT}
}

// checkADTVariantLiteralTag checks that literal tags in ADT variants are consistent
func (tc *TypeChecker) checkADTVariantLiteralTag(adtName, variantName string, literal ast.Expression, literalType Type) {
	// Check if this ADT already has variants with literal tags
	// All literal tags in an ADT must have the same type
	if adtDef, ok := tc.adtTypes[adtName]; ok {
		var expectedLiteralType Type
		for _, variant := range adtDef.Variants {
			if variant.Literal != nil {
				// We need to get the type of the literal
				// For now, we'll check consistency when we encounter multiple variants
				if expectedLiteralType == nil {
					expectedLiteralType = literalType
				} else if !literalType.Equals(expectedLiteralType) {
					tc.addError(literal, "ADT %s: variant %s literal tag type %s does not match expected type %s",
						adtName, variantName, literalType, expectedLiteralType)
					return
				}
			}
		}
	}
}

// checkIfStatement types the statement-position conditional
// (docs/spec/10-syntax.md): Bool condition, both branches checked.
func (tc *TypeChecker) checkIfStatement(stmt *ast.IfStatement) {
	conditionType := tc.checkExpression(stmt.Condition)
	if conditionType != nil && !conditionType.Equals(&BoolType{}) {
		tc.addCodedError(stmt.Condition, CodeConditionNotBool, "if condition must be Bool, got %s", conditionType)
	}
	// Each branch starts from the same fact state; kills in one branch do
	// not reach the other, and their union applies after the statement.
	before := tc.deadSnapshot()
	after := before
	if stmt.Consequence != nil {
		mark := tc.enterFactScope(stmt.Condition)
		tc.checkBlockStatement(stmt.Consequence)
		tc.popExtentFacts(mark)
		after = unionDead(after, tc.deadSnapshot())
		tc.restoreDead(before)
	}
	switch alternative := stmt.Alternative.(type) {
	case nil:
	case *ast.IfStatement:
		tc.checkIfStatement(alternative)
	case *ast.BlockStatement:
		tc.checkBlockStatement(alternative)
	default:
		tc.addError(stmt, "if statement: invalid else branch %T", stmt.Alternative)
	}
	tc.restoreDead(unionDead(after, tc.deadSnapshot()))
}

func (tc *TypeChecker) checkWhileStatement(stmt *ast.WhileStatement) {
	before := len(tc.Diagnostics())
	tc.beginMonomorphicTransaction()
	defer func() {
		tc.finishMonomorphicTransaction(!tc.hasErrorsSince(before))
	}()

	// The condition's facts are derived with the bindings as they are on
	// entry; a loop that assigns a binding anywhere then invalidates the
	// enclosing facts about it before the condition runs, because an
	// earlier statement of the body executes again after the assignment
	// (typechecker/extents.go).
	conditionFacts := tc.loopConditionFacts(stmt)
	if len(tc.globalIndexNames) > 0 && tc.containsProgramCall(stmt) {
		// A call anywhere in the loop may write a global index on some
		// iteration before the condition is re-evaluated: the enclosing
		// facts over globals die, and the condition establishes none.
		tc.killFacts(tc.globalIndexNames)
		kept := conditionFacts[:0:0]
		for _, fact := range conditionFacts {
			if !fact.dependsOn(tc.globalIndexNames) {
				kept = append(kept, fact)
			}
		}
		conditionFacts = kept
	}
	tc.killFactsAssignedByExcept(stmt, tc.lowerBoundsSurviving(stmt, conditionFacts), tc.upperBoundsSurviving(stmt, conditionFacts))
	conditionType := tc.checkExpression(stmt.Condition)
	if conditionType != nil && !conditionType.Equals(&BoolType{}) {
		tc.addCodedError(stmt.Condition, CodeConditionNotBool, "while condition must be bool, got %s", conditionType)
	}

	// The loop condition dominates the body on every iteration: `i < len(v)`
	// bounds v[i] until the body assigns i (typechecker/extents.go).
	mark := tc.pushExtentFacts(conditionFacts)
	// The body is its own scope: a name declared inside the loop is not
	// visible after it, so a later block may declare the same name.
	outerEnv := tc.env
	tc.env = NewEnclosedTypeEnvironment(outerEnv)
	tc.loopDepth++
	tc.checkBlockStatement(stmt.Body)
	tc.loopDepth--
	tc.env = outerEnv
	tc.popExtentFacts(mark)
	// The loop's exit establishes a lower bound for the rest of the block
	// (typechecker/extents.go, loopExitFact).
	if exit := tc.loopExitFact(stmt); len(exit) > 0 {
		tc.pushExtentFacts(exit)
	}
}

func (tc *TypeChecker) checkBlockStatement(block *ast.BlockStatement) {
	// A brace block is a scope (docs/spec/10-syntax.md section 4c): names
	// declared inside it end with it, and sibling blocks may reuse a name.
	// Assignments still reach the declaring scope through the chain.
	outerEnv := tc.env
	tc.env = NewEnclosedTypeEnvironment(outerEnv)
	defer func() { tc.env = outerEnv }()
	defer tc.enterOrder(block)()
	// Type check all statements in the block. A view/span declaration with
	// literal bounds establishes its extent for the rest of the block
	// (typechecker/extents.go); the facts pop with the block.
	mark := len(tc.extentFacts)
	defer tc.popExtentFacts(mark)
	for i, stmt := range block.Statements {
		// A statement that calls a program function may have a global
		// index written under it: the facts over globals die first.
		tc.killGlobalIndexFacts(stmt)
		tc.checkStatementOfBlock(block, i)
		tc.killFactsAfterStatement(stmt)
		if decl, isDecl := stmt.(*ast.VariableDeclaration); isDecl {
			tc.enterDeclarationFacts(decl, block.Statements[i+1:])
		}
		// `assert(cond)` establishes its condition for the rest of the
		// block (typechecker/extents.go enterAssertFacts).
		if es, isExpr := stmt.(*ast.ExpressionStatement); isExpr && es.Expression != nil {
			if cond, isAssert := assertCondition(es.Expression); isAssert {
				tc.enterAssertFacts(cond, block.Statements[i+1:])
			}
		}
	}
}

// assertFactsOf recognizes the statement `assert(cond)` and returns the
// condition it establishes for the statements after it.
func assertFactsOf(stmt ast.Statement) (ast.Expression, bool) {
	es, isExpr := stmt.(*ast.ExpressionStatement)
	if !isExpr || es.Expression == nil {
		return nil, false
	}
	return assertCondition(es.Expression)
}

// killFactsAfterStatement invalidates the facts an assignment statement
// breaks, once its right-hand side (which still saw them) is checked.
// Loops kill on entry (checkWhileStatement) and branches kill inside their
// own blocks, so only direct assignments are handled here.
func (tc *TypeChecker) killFactsAfterStatement(stmt ast.Statement) {
	switch s := stmt.(type) {
	case *ast.AssignmentStatement:
		remembered := tc.factsFromCondition(s.Value) // the right-hand side saw the old binding
		tc.killFactsAssignedBy(stmt)
		tc.rememberBoolFacts(s.Name, remembered)
	case *ast.VariableDeclaration:
		var remembered []extentFact
		if s.Value != nil {
			remembered = tc.factsFromCondition(s.Value)
		}
		tc.killFactsAssignedBy(stmt)
		tc.rememberBoolFacts(s.Name, remembered)
	case *ast.IndexAssignmentStatement:
		tc.killFactsAssignedBy(stmt)
	}
}

func (tc *TypeChecker) checkBlockExpression(block *ast.BlockStatement, expectedType ...Type) Type {
	return tc.checkBlockExpressionContext(block, false, expectedType...)
}

// checkBlockExpressionContext type checks a block expression and returns the
// type of its last expression. Statement position propagates only through the
// block's tail, so a nested conditional used by a call argument remains a
// value expression and still requires a runtime representation.
func (tc *TypeChecker) checkBlockExpressionContext(block *ast.BlockStatement, statementPosition bool, expectedType ...Type) Type {
	defer tc.enterOrder(block)()
	var expected Type
	if len(expectedType) > 0 {
		expected = expectedType[0]
	}
	if len(block.Statements) == 0 {
		return &UnitType{}
	}
	if block.DeferredFrom > 0 && block.DeferredFrom <= len(block.Statements) {
		return tc.checkDeferredBlock(block, expected)
	}

	// Type check all statements except the last. Declarations with literal
	// extents establish facts for the rest of the block, tail included
	// (typechecker/extents.go); the facts pop with the block.
	mark := len(tc.extentFacts)
	defer tc.popExtentFacts(mark)
	for i := 0; i < len(block.Statements)-1; i++ {
		// A statement that calls a program function may have a global
		// index written under it: the facts over globals die first, here
		// as in checkBlockStatement. A function body, a conditional's arm,
		// and a value block are checked here, and they kept a guard's
		// fact across `smash()`, which set the index past the span: the
		// store after it was emitted unchecked.
		tc.killGlobalIndexFacts(block.Statements[i])
		tc.checkStatementOfBlock(block, i)
		tc.killFactsAfterStatement(block.Statements[i])
		if decl, isDecl := block.Statements[i].(*ast.VariableDeclaration); isDecl {
			tc.enterDeclarationFacts(decl, block.Statements[i+1:])
		}
		if cond, isAssert := assertFactsOf(block.Statements[i]); isAssert {
			tc.enterAssertFacts(cond, block.Statements[i+1:])
		}
	}

	// The last statement should be an expression statement. A trailing
	// discard (`_ = expr`, docs/spec/85-discipline.md section 6) is a
	// statement, never the block's value: the block is unit.
	lastStmt := block.Statements[len(block.Statements)-1]
	tc.killGlobalIndexFacts(lastStmt)
	if exprStmt, ok := lastStmt.(*ast.ExpressionStatement); ok && !exprStmt.Discard {
		var tailType Type
		switch {
		case statementPosition:
			tailType = tc.checkExpressionContext(exprStmt.Expression, true)
		case expected != nil:
			tailType = tc.checkExpression(exprStmt.Expression, expected)
		default:
			tailType = tc.checkExpression(exprStmt.Expression)
		}
		if tailType == nil && tc.valueFailed(exprStmt.Expression) {
			// The block's value is the expression that did not check
			// (failed.go).
			tc.markFailed(block)
		}
		return tailType
	}

	// If the last statement is not an expression, return unit
	tc.checkStatement(lastStmt)
	tc.killFactsAfterStatement(lastStmt)
	return &UnitType{}
}

// checkDeferredBlock checks a block whose parser-moved deferred statements
// start at DeferredFrom (docs/spec/10-syntax.md section 4b). A tail that
// is a value is bound to a temporary of its checked type before the
// deferred statements run and yielded after them, so every later phase
// sees the value computed first; a unit tail simply precedes them.
func (tc *TypeChecker) checkDeferredBlock(block *ast.BlockStatement, expected Type) Type {
	from := block.DeferredFrom
	block.DeferredFrom = 0
	mark := len(tc.extentFacts)
	defer tc.popExtentFacts(mark)
	checkAsStatement := func(i int) {
		tc.killGlobalIndexFacts(block.Statements[i])
		tc.checkStatementOfBlock(block, i)
		tc.killFactsAfterStatement(block.Statements[i])
		if decl, isDecl := block.Statements[i].(*ast.VariableDeclaration); isDecl {
			tc.enterDeclarationFacts(decl, block.Statements[i+1:])
		}
		if cond, isAssert := assertFactsOf(block.Statements[i]); isAssert {
			tc.enterAssertFacts(cond, block.Statements[i+1:])
		}
	}
	tailIndex := from - 1
	for i := 0; i < tailIndex; i++ {
		checkAsStatement(i)
	}
	tail, isValue := block.Statements[tailIndex].(*ast.ExpressionStatement)
	if !isValue || tail.Expression == nil || tail.Discard {
		for i := tailIndex; i < len(block.Statements); i++ {
			checkAsStatement(i)
		}
		return &UnitType{}
	}
	errorsBefore := len(tc.Diagnostics())
	var tailType Type
	tc.killGlobalIndexFacts(tail)
	if expected != nil {
		tailType = tc.checkExpression(tail.Expression, expected)
	} else {
		tailType = tc.checkExpression(tail.Expression)
	}
	unitLike := tailType == nil
	switch tailType.(type) {
	case *UnitType, *NeverType:
		unitLike = true
	}
	if unitLike || tc.hasErrorsSince(errorsBefore) {
		for i := tailIndex + 1; i < len(block.Statements); i++ {
			checkAsStatement(i)
		}
		if tailType == nil {
			// The block's value is the expression that did not check: the
			// block has no value either, though it reads as unit here
			// (failed.go).
			if tc.valueFailed(tail.Expression) {
				tc.markFailed(block)
			}
			return &UnitType{}
		}
		return tailType
	}
	annotation := typeExpressionFor(tailType, tail.Token)
	if annotation == nil {
		tc.addError(tail.Expression, "defer in a block whose value has type %s is not supported yet; bind the value to a named variable before the deferred statements run", tailType)
		return tailType
	}
	name := fmt.Sprintf("defer_result_%d__", tc.deferResults)
	tc.deferResults++
	nameToken := tail.Token
	nameToken.TokenKind = token.IDENT
	nameToken.Literal = name
	decl := &ast.VariableDeclaration{
		Token: tail.Token,
		Name:  &ast.Identifier{Token: nameToken, Value: name},
		Type:  annotation,
		Value: tail.Expression,
	}
	yield := &ast.ExpressionStatement{Token: tail.Token, Expression: &ast.Identifier{Token: nameToken, Value: name}}
	rewritten := make([]ast.Statement, 0, len(block.Statements)+1)
	rewritten = append(rewritten, block.Statements[:tailIndex]...)
	rewritten = append(rewritten, decl)
	rewritten = append(rewritten, block.Statements[from:]...)
	rewritten = append(rewritten, yield)
	block.Statements = rewritten
	// The tail was checked once above; bind its type without checking the
	// initializer again, then check the deferred statements and the yield.
	tc.env.SetType(name, tailType)
	if info := tc.env.borrowMetadata(); info != nil {
		info.declarations[decl] = tailType
	}
	for i := tailIndex + 1; i < len(block.Statements)-1; i++ {
		checkAsStatement(i)
	}
	if expected != nil {
		return tc.checkExpression(yield.Expression, expected)
	}
	return tc.checkExpression(yield.Expression)
}

// RecordInstantiation records how an instantiated record was built.
type RecordInstantiation struct {
	Template string
	Args     []Type
}

// RecordInstantiationOf returns the template and arguments of an
// instantiated record type by its mangled name.
func (tc *TypeChecker) RecordInstantiationOf(mangled string) (RecordInstantiation, bool) {
	inst, ok := tc.recordInstantiationArgs[mangled]
	return inst, ok
}

// templateLiteralInstance resolves the instantiation a template literal
// denotes from its expected type: an instantiated record of the same
// template, or nil.
func (tc *TypeChecker) templateLiteralInstance(template string, expected Type) *RecordType {
	record, isRecord := expected.(*RecordType)
	if !isRecord || record == nil || record.Name == "" {
		return nil
	}
	inst, known := tc.recordInstantiationArgs[record.Name]
	if !known || inst.Template != template {
		return nil
	}
	return record
}

func (tc *TypeChecker) checkUnsafeBlock(stmt *ast.UnsafeBlock) {
	// Type check body (same as regular block). Unsafe blocks do not change
	// the typing rules; they admit the forms that state an assumption, such
	// as inbound buffer borrows (docs/spec/92-ffi.md section 2.7).
	tc.unsafeDepth++
	tc.checkBlockStatement(stmt.Body)
	tc.unsafeDepth--
}

// typeExpressionFor renders a checked type back into the type-annotation
// syntax the backend reads: primitive and declared names as identifiers,
// arrays as [N]T, views as []T, spans as [*]T. Types with no annotation
// spelling (anonymous records, functions, generics) yield nil, and the
// caller leaves the literal untyped.
func typeExpressionFor(t Type, tok token.Token) ast.Expression {
	switch t := t.(type) {
	case *PrimitiveType:
		return &ast.Identifier{Token: tok, Value: t.StorageSpelling()}
	case *BoolType:
		return &ast.Identifier{Token: tok, Value: "Bool"}
	case *RecordType:
		if t.Name == "" {
			return nil
		}
		return &ast.Identifier{Token: tok, Value: t.Name}
	case *ADTType:
		return &ast.Identifier{Token: tok, Value: t.Name}
	case *ArrayType:
		element := typeExpressionFor(t.ElementType, tok)
		if element == nil {
			return nil
		}
		switch {
		case t.IsSlice:
			return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Align: t.Align, Token: tok, Left: element, Index: &ast.Identifier{Token: tok, Value: ""}}
		case t.IsSpan:
			return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Align: t.Align, Token: tok, Left: element, Index: &ast.Identifier{Token: tok, Value: "*"}}
		default:
			return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Align: t.Align, Token: tok, Left: element, Index: &ast.IntegerLiteral{Token: tok, Value: t.Length}}
		}
	}
	return nil
}

func (tc *TypeChecker) checkArrayLiteral(expr *ast.ArrayLiteral, expectedType ...Type) Type {
	var expected Type
	if len(expectedType) > 0 {
		expected = expectedType[0]
	}

	// Check if this is a typed array literal: [N]Type{ ... }
	if expr.Type != nil {
		// Parse the array type from the Type field (which is an IndexExpression)
		expectedArrayType := tc.parseTypeExpression(expr.Type)
		if expectedArrayType == nil {
			return nil
		}

		expectedArray, ok := expectedArrayType.(*ArrayType)
		if !ok {
			tc.addError(expr, "expected array type in typed array literal, got %s", expectedArrayType)
			return nil
		}

		// Check that the number of elements matches the array size. A
		// view has none, and neither has a span. The type of a span on a
		// list literal is one a check wrote there (below): the syntax has
		// no form `[*]T{ ... }`, and a span over a list literal is the
		// literal read where a span is expected (docs/spec/10-syntax.md
		// section 2c). A check of the tree that check left reads the
		// literal as it was read, under the span. Held to a count, the
		// literal of `t: [*]u8 = [1, 2, 3]` was refused there for having
		// three elements and not -1 (checked_program.go).
		if !expectedArray.IsSlice && !expectedArray.IsSpan && int64(len(expr.Elements)) != expectedArray.Length {
			tc.addCodedError(expr, CodeArrayLength, "array literal has %d elements, expected %d", len(expr.Elements), expectedArray.Length)
			return nil
		}

		// Check each element type matches the expected element type
		for i, elem := range expr.Elements {
			elemType := tc.checkExpression(elem, expectedArray.ElementType)
			if elemType == nil {
				continue
			}

			// Check if element type is assignable to expected element type
			if !tc.isAssignable(elemType, expectedArray.ElementType) {
				if i < len(expr.Elements) {
					tc.addCodedError(expr.Elements[i], CodeTypeMismatch, "array element %d: expected type %s, got %s", i, expectedArray.ElementType, elemType)
				} else {
					tc.addCodedError(expr, CodeTypeMismatch, "array element %d: expected type %s, got %s", i, expectedArray.ElementType, elemType)
				}
			}
		}

		return expectedArray
	}

	// An untyped literal inherits an expected array/view shape. This gives
	// every element the declared context (notably sized integer literals) and
	// preserves owned-array length instead of degrading [N]T to []T. The
	// resolved shape is stamped onto the literal as its type annotation, so
	// the backend emits a compound literal usable in any expression position
	// (argument, return, field) exactly as if the author had written
	// [N]T{ ... } or []T{ ... } (docs/spec/10-syntax.md section 2c).
	if expectedArray, ok := expected.(*ArrayType); ok {
		if !expectedArray.IsSlice && !expectedArray.IsSpan &&
			int64(len(expr.Elements)) != expectedArray.Length {
			tc.addCodedError(expr, CodeArrayLength, "array literal has %d elements, expected %d", len(expr.Elements), expectedArray.Length)
			return nil
		}
		for i, elem := range expr.Elements {
			elemType := tc.checkExpression(elem, expectedArray.ElementType)
			if elemType != nil && !tc.isAssignable(elemType, expectedArray.ElementType) {
				tc.addCodedError(elem, CodeTypeMismatch, "array element %d: expected type %s, got %s", i, expectedArray.ElementType, elemType)
			}
		}
		if expr.Type == nil {
			if shape := typeExpressionFor(expectedArray, expr.Token); shape != nil {
				if expectedArray.IsSlice || expectedArray.IsSpan {
					expr.Type = shape
				} else {
					expr.Type = &ast.IndexExpression{TypeForm: ast.IndexArrayType, Token: expr.Token, Left: typeExpressionFor(expectedArray.ElementType, expr.Token), Index: &ast.IntegerLiteral{Token: expr.Token, Value: int64(len(expr.Elements))}}
				}
			}
		}
		return expectedArray
	}

	// Untyped array literal: [ expr1, expr2, ... ] or []
	// For empty array [], use expected type if available
	if len(expr.Elements) == 0 {
		// Empty array [] - must have type annotation or expected type
		if expected != nil {
			// Check if expected type is an array/slice type
			if arrayType, ok := expected.(*ArrayType); ok {
				// [] is syntactic sugar for []Type{} - set the type on the AST node
				// Create the type expression for []Type
				elementTypeExpr := declarationAnnotation(arrayType.ElementType, expr.Token)
				if elementTypeExpr == nil {
					elementTypeExpr = &ast.Identifier{
						Token: expr.Token,
						Value: arrayType.ElementType.String(),
					}
				}
				// Create IndexExpression for []Type (empty index means slice)
				sliceTypeExpr := &ast.IndexExpression{
					TypeForm: ast.IndexArrayType, Token: expr.Token,
					Left:  elementTypeExpr,
					Index: &ast.Identifier{Token: expr.Token, Value: ""}, // empty string = slice
				}
				expr.Type = sliceTypeExpr
				return arrayType
			} else {
				tc.addError(expr, "empty array literal [] cannot be assigned to non-array type %s", expected)
				return nil
			}
		} else {
			// No type annotation and no expected type - error
			tc.addError(expr, "empty array literal [] requires type annotation (e.g., []u8{} or a: []u8 = [])")
			return nil
		}
	}

	// Check all elements have compatible types
	firstType := tc.checkExpression(expr.Elements[0])
	if firstType == nil {
		return nil
	}

	// Promote to the widest type if needed
	commonType := firstType
	for i := 1; i < len(expr.Elements); i++ {
		elemType := tc.checkExpression(expr.Elements[i])
		if elemType == nil {
			continue
		}
		if !latticeAtomIdentical(elemType, commonType) {
			// Try to find a common type (promotion)
			if tc.isNumericType(elemType) && tc.isNumericType(commonType) {
				commonType = tc.promoteNumericTypes(expr.Elements[i], CodeTypeMismatch, commonType, elemType)
				if commonType == nil {
					if i+1 < len(expr.Elements) {
						tc.addCodedError(expr.Elements[i+1], CodeTypeMismatch, "array element %d: incompatible types %s and %s", i+1, firstType, elemType)
					} else {
						tc.addCodedError(expr, CodeTypeMismatch, "array element %d: incompatible types %s and %s", i+1, firstType, elemType)
					}
					commonType = firstType // Fallback
				}
			} else {
				if i+1 < len(expr.Elements) {
					tc.addCodedError(expr.Elements[i+1], CodeTypeMismatch, "array element %d: expected type %s, got %s", i+1, commonType, elemType)
				} else {
					tc.addCodedError(expr, CodeTypeMismatch, "array element %d: expected type %s, got %s", i+1, commonType, elemType)
				}
			}
		}
	}

	return &ArrayType{
		ElementType: commonType,
		IsSlice:     true, // Array literals create slices for now
	}
}

// ArrayType represents array or slice types
type ArrayType struct {
	ElementType Type
	Length      int64 // >= 0 for fixed arrays, -1 for slices/spans
	IsSlice     bool  // true for []T, false for [N]T or [*]T
	IsSpan      bool  // true for [*]T, false otherwise
	// Align is the alignment fact of a view or span (docs/spec/50-borrowing.md
	// section 2a): its base address is a multiple of Align, known from the
	// owner it was borrowed from or declared on the type. Zero when none is
	// known. A representation-free fact: the C struct is the same.
	Align uint32
}

func (t *ArrayType) String() string {
	if t.IsSpan {
		if t.Align != 0 {
			return fmt.Sprintf("[* align %d]%s", t.Align, t.ElementType.String())
		}
		return fmt.Sprintf("[*]%s", t.ElementType.String())
	}
	if t.IsSlice {
		if t.Align != 0 {
			return fmt.Sprintf("[align %d]%s", t.Align, t.ElementType.String())
		}
		return fmt.Sprintf("[]%s", t.ElementType.String())
	}
	return fmt.Sprintf("[%d]%s", t.Length, t.ElementType.String())
}

func (t *ArrayType) Equals(other Type) bool {
	if otherArray, ok := other.(*ArrayType); ok {
		if t.IsSpan != otherArray.IsSpan {
			return false
		}
		// Equality is structural: the alignment fact is not part of the
		// shape, and its direction is assignability's rule (alignedInto).
		return t.ElementType.Equals(otherArray.ElementType) &&
			t.Length == otherArray.Length &&
			t.IsSlice == otherArray.IsSlice
	}
	return false
}

// alignmentAssignable is the alignment half of assignability alone: false
// only when both types are views or spans and the value's fact is weaker
// than the required one.
func (tc *TypeChecker) alignmentAssignable(valueType, varType Type) bool {
	switch value := valueType.(type) {
	case *ArrayType:
		target, targetIsArray := varType.(*ArrayType)
		if !targetIsArray || !(value.IsSlice || value.IsSpan) || !(target.IsSlice || target.IsSpan) {
			return true
		}
		return alignmentFactFlows(value.Align, target.Align)
	case *FunctionType:
		// A function value stands where a function type is required when
		// each argument the target supplies flows into the value's
		// parameter (contravariant: a value requiring [* align 4096]u8
		// cannot stand where ([*]u8) -> T is expected) and the value's
		// result flows into the target's (covariant).
		target, targetIsFunction := varType.(*FunctionType)
		if !targetIsFunction || len(value.Parameters) != len(target.Parameters) {
			return true
		}
		for i, parameter := range value.Parameters {
			if !tc.alignmentAssignable(target.Parameters[i], parameter) {
				return false
			}
		}
		return tc.alignmentAssignable(value.ReturnType, target.ReturnType)
	}
	return true
}

// alignedInto reports whether a view or span with this alignment fact may
// stand where `target` is required: the same kind and element, and a fact
// at least as strong (alignments are powers of two, so at least as large
// means a multiple). A target without a fact takes any.
func (t *ArrayType) alignedInto(target *ArrayType) bool {
	if t.IsSpan != target.IsSpan || t.IsSlice != target.IsSlice || t.Length != target.Length || !latticeAtomIdentical(t.ElementType, target.ElementType) {
		return false
	}
	return alignmentFactFlows(t.Align, target.Align)
}

// GenericType represents a generic type application: Option[T], Result[T, E], etc.
type GenericType struct {
	Name     string // "Option", "Result", etc.
	TypeArgs []Type // Type arguments: [T], [T, E], etc.
}

func (t *GenericType) String() string {
	var out string
	out += t.Name
	if len(t.TypeArgs) > 0 {
		out += "["
		for i, arg := range t.TypeArgs {
			if i > 0 {
				out += ", "
			}
			out += arg.String()
		}
		out += "]"
	}
	return out
}

func (t *GenericType) Equals(other Type) bool {
	if otherGen, ok := other.(*GenericType); ok {
		if t.Name != otherGen.Name || len(t.TypeArgs) != len(otherGen.TypeArgs) {
			return false
		}
		for i, arg := range t.TypeArgs {
			if !arg.Equals(otherGen.TypeArgs[i]) {
				return false
			}
		}
		return true
	}
	return false
}

// parseTypeExpression parses a type from an AST expression
// Handles identifiers, intersections (A & B), and other type expressions
func (tc *TypeChecker) parseTypeExpression(expr ast.Expression) Type {
	// A type takes exactly the arguments its declaration lists
	// (docs/spec/20-types.md section 11.0a). Every position a type is
	// written in resolves through here, so this is the one place the rule
	// is held (type_arguments.go).
	if !tc.checkTypeArguments(expr) {
		return nil
	}
	// A foreign function signature `c.Fn[(params) -> ret]` (docs/spec/
	// 92-ffi.md section 2.10) resolves before generic application: type
	// position always means the library unless a local binding shadows `c`.
	if fnExpr, isCFn := CFnTypeExpression(expr); isCFn {
		if _, bound := tc.env.Get("c"); !bound {
			return tc.parseCFnType(expr.(*ast.IndexExpression), fnExpr)
		}
	}
	// Phantom-encoded strings resolve before generic ADT application:
	// Str[Utf8] is a built-in phantom type, not a user generic.
	if indexExpr, ok := expr.(*ast.IndexExpression); ok {
		if strType := tc.parseStrEncodingType(indexExpr); strType != nil {
			return strType
		}
		// Record-template applications (Ring[u8, 16]) resolve before array
		// syntax: template knowledge is the const-parameter disambiguator
		// (typechecker/mono.go).
		// An application of a generic refinement to literals (IrqId[4]) —
		// a record template's substituted field, or any late type —
		// specializes on demand (typechecker/refinement_templates.go).
		if refined := tc.refinementTemplateApplication(indexExpr); refined != nil {
			return tc.parseTypeExpression(refined)
		}
		if instantiated, isTemplate := tc.resolveRecordTemplateApplication(indexExpr); isTemplate {
			return instantiated
		}
	}
	// Array-type syntax is never a generic application: its index position
	// holds a size or the span/slice marker, not a type argument.
	if !isArrayTypeSyntax(expr) {
		if generic, recognized := tc.parseGenericTypeApplication(expr); recognized {
			return generic
		}
	}

	// Handle intersection types: A & B & C
	// Use collectIntersectionTypes to properly flatten nested intersections
	if infix, ok := expr.(*ast.InfixExpression); ok && infix.Operator == "&" {
		types := []Type{}
		tc.collectIntersectionTypes(expr, &types)
		if len(types) == 0 {
			return nil
		}
		// If only one type after collection, return it directly (not an intersection)
		if len(types) == 1 {
			return types[0]
		}
		return &IntersectionType{Types: types}
	}

	// Const parameters: integer literals appear as type arguments
	// (Ring[u8, 16] — docs/spec/20-types.md).
	if intLit, ok := expr.(*ast.IntegerLiteral); ok {
		return valueArgumentOf(intLit)
	}

	if ident, ok := expr.(*ast.Identifier); ok {
		// Library-qualified types (c.Int32, ...) resolve before anything
		// else: type position always means the library (docs/spec/92-ffi.md).
		if libraryType, isLibrary := tc.libraryQualifiedType(ident); isLibrary {
			return libraryType
		}
		// A parameter of the sum type whose declaration is being resolved
		// is the parameter, whatever else is spelled that way
		// (sum_instances.go, templateParameter).
		if parameter := tc.templateParameter(ident); parameter != nil {
			return parameter
		}
		// Check if it's a primitive type
		switch ident.Value {
		case "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "u128", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2":
			return &PrimitiveType{Name: ident.Value}
		case "int", "uint", "ptr", "uptr":
			// Platform-dependent types
			return &PrimitiveType{Name: ident.Value}
		case "byte":
			// byte is an alias for u8
			return &PrimitiveType{Name: "u8"}
		case "rune":
			// rune is the canonical refined u32 (docs/spec/70-strings.md section 9)
			return &PrimitiveType{Name: "u32"}
		case "string":
			return &StringType{}
		case "Bool":
			return &BoolType{}
		case "()":
			return &UnitType{}
		case "never":
			return &NeverType{}
		case "any":
			return &AnyType{}
		case "Atomic":
			tc.addError(ident, "Atomic requires exactly one carrier: Atomic[u8|u16|u32|u64|i8|i16|i32|i64]")
			return nil
		default:
			// Check if it's a type alias in the environment
			if aliasType, ok := tc.env.GetType(ident.Value); ok {
				// The binding of a value is no type for the compiled
				// lanes (type_names.go).
				tc.refuseValueNameAsType(ident, aliasType)
				return aliasType
			}
			// Assume it's an ADT type, and report it at the end of the
			// program if no such type was ever declared (unknown_types.go).
			if !tc.namesAType(ident.Value) {
				tc.noteUnresolvedTypeName(ident)
			}
			// A record declared later takes the name's place where the
			// type is read (forward_records.go).
			tc.noteNamedBeforeDeclared(ident.Value)
			return &ADTType{Name: ident.Value}
		}
	}

	if fnExpr, ok := expr.(*ast.FunctionTypeExpression); ok {
		params := make([]Type, 0, len(fnExpr.Parameters))
		for _, param := range fnExpr.Parameters {
			paramType := tc.parseTypeExpression(param)
			if paramType == nil {
				return nil
			}
			tc.refuseUnitParameterOfType(param, paramType)
			params = append(params, paramType)
		}
		var returnType Type = &UnitType{}
		if fnExpr.Return != nil {
			returnType = tc.parseTypeExpression(fnExpr.Return)
			if returnType == nil {
				return nil
			}
		}
		return &FunctionType{Parameters: params, ReturnType: returnType}
	}

	// Handle array types: [N]T or []T
	if indexExpr, ok := expr.(*ast.IndexExpression); ok {
		// Phantom-encoded strings: Str[Utf8] etc. (docs/spec/70-strings.md).
		if strType := tc.parseStrEncodingType(indexExpr); strType != nil {
			return strType
		}
		// Check if left side is an array literal syntax or identifier
		// For [N]T, the parser represents it as IndexExpression with IntegerLiteral in Index
		// For []T, it's represented as IndexExpression with empty Identifier in Index
		elementType := tc.parseTypeExpression(indexExpr.Left)
		if elementType == nil {
			return nil
		}

		if intLit, ok := indexExpr.Index.(*ast.IntegerLiteral); ok {
			// Fixed-size array: [N]T
			return &ArrayType{
				Length:      intLit.Value,
				IsSlice:     false,
				IsSpan:      false,
				ElementType: elementType,
			}
		} else if ident, ok := indexExpr.Index.(*ast.Identifier); ok {
			if ident.Value == "*" {
				// Span type: [*]T
				return &ArrayType{
					Length:      -1,
					IsSlice:     false,
					IsSpan:      true,
					ElementType: elementType,
					Align:       alignmentFact(indexExpr.Align),
				}
			} else if ident.Value == "" {
				// Slice type: []T (empty identifier means slice)
				return &ArrayType{
					Length:      -1,
					IsSlice:     true,
					IsSpan:      false,
					ElementType: elementType,
					Align:       alignmentFact(indexExpr.Align),
				}
			}
		} else if indexExpr.Left == nil {
			// Legacy: Slice type: []T (represented as IndexExpression with nil left, index is the element type)
			elementType := tc.parseTypeExpression(indexExpr.Index)
			if elementType == nil {
				return nil
			}
			return &ArrayType{
				Length:      -1,
				IsSlice:     true,
				IsSpan:      false,
				ElementType: elementType,
			}
		}
	}

	// Handle record types: { field: Type, ... }
	if recordLit, ok := expr.(*ast.RecordLiteral); ok {
		fields := make(map[string]Type)
		for _, name := range recordLit.FieldNames() {
			fieldExpr := recordLit.Fields[name]
			// In a type annotation, fieldExpr should be a type expression
			fieldType := tc.parseTypeExpression(fieldExpr)
			if fieldType == nil {
				return nil
			}
			fields[name] = fieldType
		}
		row := ""
		if recordLit.Extension != nil {
			row = recordLit.Extension.Value
		}
		return &RecordType{Fields: fields, Open: recordLit.Extension != nil, Row: row}
	}

	// Handle function types: fn(Type1, Type2) -> Type3
	// This would require the parser to represent function types as FunctionLiteral
	// For now, function types in annotations are not fully supported

	return nil
}

// collectIntersectionTypes recursively collects all types in an intersection expression
// This is a helper that avoids infinite recursion by not calling parseTypeExpression
// for intersection expressions - it only calls it for non-intersection base types
func (tc *TypeChecker) collectIntersectionTypes(expr ast.Expression, types *[]Type) {
	if infixExpr, ok := expr.(*ast.InfixExpression); ok && infixExpr.Operator == "&" {
		// Recursively collect from left and right
		tc.collectIntersectionTypes(infixExpr.Left, types)
		tc.collectIntersectionTypes(infixExpr.Right, types)
	} else {
		// Base case: parse the type (this won't recurse into intersections since
		// we've already handled the & operator case in parseTypeExpression)
		typ := tc.parseTypeExpressionNonIntersection(expr)
		if typ != nil {
			*types = append(*types, typ)
		}
	}
}

// parseTypeExpressionNonIntersection parses a type expression but stops at intersections
// This is used by collectIntersectionTypes to avoid infinite recursion
func (tc *TypeChecker) parseTypeExpressionNonIntersection(expr ast.Expression) Type {
	// Don't handle intersections here - that's done by the caller
	if infix, ok := expr.(*ast.InfixExpression); ok && infix.Operator == "&" {
		// This shouldn't happen if called correctly, but handle gracefully
		return nil
	}

	// The member of an intersection is held to its declaration like any
	// other written type (type_arguments.go).
	if !tc.checkTypeArguments(expr) {
		return nil
	}

	// A foreign function signature `c.Fn[(params) -> ret]` (docs/spec/
	// 92-ffi.md section 2.10), unless a local binding shadows `c`.
	if fnExpr, isCFn := CFnTypeExpression(expr); isCFn {
		if _, bound := tc.env.Get("c"); !bound {
			return tc.parseCFnType(expr.(*ast.IndexExpression), fnExpr)
		}
	}

	// Record-template applications (Ring[u8, 16]): typechecker/mono.go.
	if indexExpr, ok := expr.(*ast.IndexExpression); ok {
		// An application of a generic refinement to literals (IrqId[4]) —
		// a record template's substituted field, or any late type —
		// specializes on demand (typechecker/refinement_templates.go).
		if refined := tc.refinementTemplateApplication(indexExpr); refined != nil {
			return tc.parseTypeExpression(refined)
		}
		if instantiated, isTemplate := tc.resolveRecordTemplateApplication(indexExpr); isTemplate {
			return instantiated
		}
	}

	// Handle all other type expressions (same as parseTypeExpression but without intersection handling)
	// Library-qualified types (c.Int32, ...): docs/spec/92-ffi.md.
	if ident, ok := expr.(*ast.Identifier); ok {
		if libraryType, isLibrary := tc.libraryQualifiedType(ident); isLibrary {
			return libraryType
		}
		// A parameter of the sum type whose declaration is being resolved
		// is the parameter, whatever else is spelled that way
		// (sum_instances.go, templateParameter).
		if parameter := tc.templateParameter(ident); parameter != nil {
			return parameter
		}
		// Check if it's a primitive type
		switch ident.Value {
		case "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "u128", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2":
			return &PrimitiveType{Name: ident.Value}
		case "int", "uint", "ptr", "uptr":
			// Platform-dependent types
			return &PrimitiveType{Name: ident.Value}
		case "byte":
			return &PrimitiveType{Name: "u8"}
		case "rune":
			// rune is the canonical refined u32 (docs/spec/70-strings.md section 9)
			return &PrimitiveType{Name: "u32"}
		case "string":
			return &StringType{}
		case "Bool":
			return &BoolType{}
		case "()":
			return &UnitType{}
		case "never":
			return &NeverType{}
		case "any":
			return &AnyType{}
		case "Atomic":
			tc.addError(ident, "Atomic requires exactly one carrier: Atomic[u8|u16|u32|u64|i8|i16|i32|i64]")
			return nil
		default:
			// Check if it's a type alias in the environment
			if aliasType, ok := tc.env.GetType(ident.Value); ok {
				return aliasType
			}
			// Assume it's an ADT type, and report it at the end of the
			// program if no such type was ever declared (unknown_types.go).
			if !tc.namesAType(ident.Value) {
				tc.noteUnresolvedTypeName(ident)
			}
			// A record declared later takes the name's place where the
			// type is read (forward_records.go).
			tc.noteNamedBeforeDeclared(ident.Value)
			return &ADTType{Name: ident.Value}
		}
	}

	if fnExpr, ok := expr.(*ast.FunctionTypeExpression); ok {
		params := make([]Type, 0, len(fnExpr.Parameters))
		for _, param := range fnExpr.Parameters {
			paramType := tc.parseTypeExpressionNonIntersection(param)
			if paramType == nil {
				return nil
			}
			tc.refuseUnitParameterOfType(param, paramType)
			params = append(params, paramType)
		}
		var returnType Type = &UnitType{}
		if fnExpr.Return != nil {
			returnType = tc.parseTypeExpressionNonIntersection(fnExpr.Return)
			if returnType == nil {
				return nil
			}
		}
		return &FunctionType{Parameters: params, ReturnType: returnType}
	}

	// Handle array types: [N]T or []T
	if indexExpr, ok := expr.(*ast.IndexExpression); ok {
		// Phantom-encoded strings: Str[Utf8] etc. (docs/spec/70-strings.md).
		if strType := tc.parseStrEncodingType(indexExpr); strType != nil {
			return strType
		}
		elementType := tc.parseTypeExpressionNonIntersection(indexExpr.Left)
		if elementType == nil {
			return nil
		}

		if intLit, ok := indexExpr.Index.(*ast.IntegerLiteral); ok {
			// Fixed-size array: [N]T
			return &ArrayType{
				Length:      intLit.Value,
				IsSlice:     false,
				IsSpan:      false,
				ElementType: elementType,
			}
		} else if ident, ok := indexExpr.Index.(*ast.Identifier); ok {
			if ident.Value == "*" {
				// Span type: [*]T
				return &ArrayType{
					Length:      -1,
					IsSlice:     false,
					IsSpan:      true,
					ElementType: elementType,
					Align:       alignmentFact(indexExpr.Align),
				}
			} else if ident.Value == "" {
				// Slice type: []T
				return &ArrayType{
					Length:      -1,
					IsSlice:     true,
					IsSpan:      false,
					ElementType: elementType,
					Align:       alignmentFact(indexExpr.Align),
				}
			}
		} else if indexExpr.Left == nil {
			// Legacy: Slice type: []T
			elementType := tc.parseTypeExpressionNonIntersection(indexExpr.Index)
			if elementType == nil {
				return nil
			}
			return &ArrayType{
				Length:      -1,
				IsSlice:     true,
				IsSpan:      false,
				ElementType: elementType,
			}
		}
	}

	// Handle record types: { field: Type, ... }
	if recordLit, ok := expr.(*ast.RecordLiteral); ok {
		fields := make(map[string]Type)
		for _, name := range recordLit.FieldNames() {
			fieldExpr := recordLit.Fields[name]
			fieldType := tc.parseTypeExpressionNonIntersection(fieldExpr)
			if fieldType == nil {
				return nil
			}
			fields[name] = fieldType
		}
		row := ""
		if recordLit.Extension != nil {
			row = recordLit.Extension.Value
		}
		return &RecordType{Fields: fields, Open: recordLit.Extension != nil, Row: row}
	}

	return nil
}

// implementsIntersection checks if a type implements all interfaces in an intersection type
// This is used when checking intersection constraints: T: A & B & C
func (tc *TypeChecker) implementsIntersection(concreteType Type, intersection *IntersectionType) bool {
	for _, requiredType := range intersection.Types {
		if !tc.implementsInterface(concreteType, requiredType) {
			return false
		}
	}
	return true
}

// normalizeIntersectionToRecord normalizes an IntersectionType to a single RecordType
// by merging all record types in the intersection
func (tc *TypeChecker) normalizeIntersectionToRecord(intersection *IntersectionType, written ast.Node) *RecordType {
	mergedFields := make(map[string]Type)

	for _, typ := range intersection.Types {
		// If it's a record type, merge its fields
		if recordType, ok := typ.(*RecordType); ok {
			for fieldName, fieldType := range recordType.Fields {
				// Check for conflicts
				if existingType, exists := mergedFields[fieldName]; exists {
					if !latticeAtomIdentical(existingType, fieldType) {
						tc.addError(written, "intersection type: field %s has conflicting types %s and %s", fieldName, existingType, fieldType)
						return nil
					}
				} else {
					mergedFields[fieldName] = fieldType
				}
			}
		} else if adtType, ok := typ.(*ADTType); ok {
			// If it's an ADT type, try to get its record type from the environment
			// Look up the type in the environment - it should be stored as a RecordType
			if namedType, ok := tc.env.GetType(adtType.Name); ok {
				if recordType, ok := namedType.(*RecordType); ok {
					for fieldName, fieldType := range recordType.Fields {
						if existingType, exists := mergedFields[fieldName]; exists {
							if !latticeAtomIdentical(existingType, fieldType) {
								tc.addError(written, "intersection type: field %s has conflicting types %s and %s", fieldName, existingType, fieldType)
								return nil
							}
						} else {
							mergedFields[fieldName] = fieldType
						}
					}
				}
			}
		} else {
			// Non-record type in intersection - this is an error for type definitions
			tc.addError(written, "intersection type contains non-record type %s", typ)
			return nil
		}
	}

	return &RecordType{Fields: mergedFields}
}

// checkIntersectionConstraint checks if a type satisfies an intersection constraint
// Used when checking qualified types with intersection constraints
func (tc *TypeChecker) checkIntersectionConstraint(concreteType Type, constraintExpr ast.Expression) bool {
	// Parse the constraint expression to get intersection type
	constraintType := tc.parseTypeExpression(constraintExpr)
	if constraintType == nil {
		return false
	}

	// If it's an intersection, check all components
	if intersection, ok := constraintType.(*IntersectionType); ok {
		return tc.implementsIntersection(concreteType, intersection)
	}

	// Single interface constraint
	return tc.implementsInterface(concreteType, constraintType)
}

// implementsInterface checks if a concrete type implements an interface
// This is a structural check: the type must have methods matching the interface
func (tc *TypeChecker) implementsInterface(concreteType Type, interfaceType Type) bool {
	// If it's the same type, return true
	if latticeAtomIdentical(concreteType, interfaceType) {
		return true
	}

	// Semantic record shapes are static field requirements. Candidate order,
	// extra fields, and runtime representation are intentionally irrelevant.
	if requiredRecord, ok := interfaceType.(*RecordType); ok {
		candidateRecord, ok := tc.asRecordType(concreteType)
		return ok && recordSatisfiesShape(candidateRecord, requiredRecord)
	}

	// Otherwise this is the existing method-interface relation.
	iface, ok := interfaceType.(*InterfaceType)
	if !ok {
		// Not an interface type - can't implement it
		return false
	}

	// Get the concrete type name for method lookup
	var concreteTypeName string
	switch t := concreteType.(type) {
	case *ADTType:
		concreteTypeName = t.Name
	case *PrimitiveType:
		// Primitive types don't have methods
		return false
	case *RecordType:
		// Record types don't have methods (yet)
		return false
	default:
		// Unknown type - can't implement interface
		return false
	}

	// Check that the concrete type has all methods required by the interface
	for methodName, requiredMethodType := range iface.Methods {
		// Look up method on concrete type: TypeName::methodName
		methodKey := fmt.Sprintf("%s::%s", concreteTypeName, methodName)
		methodScheme, ok := tc.env.Get(methodKey)
		if !ok {
			// Method not found - type doesn't implement interface
			return false
		}

		// Instantiate the method scheme to get the actual method type
		unifier := NewUnifier()
		methodType := Instantiate(methodScheme, unifier)
		concreteMethodType, ok := methodType.(*FunctionType)
		if !ok {
			// Method is not a function type - invalid
			return false
		}
		// A fixed slice parameter and a variadic tail have different call
		// contracts even when their parameter representations are identical.
		if concreteMethodType.Variadic != requiredMethodType.Variadic {
			return false
		}

		// Check that return types match
		if !latticeAtomIdentical(concreteMethodType.ReturnType, requiredMethodType.ReturnType) {
			// Return type mismatch
			return false
		}

		// Check parameter types match
		if len(concreteMethodType.Parameters) != len(requiredMethodType.Parameters) {
			// Parameter count mismatch
			return false
		}
		for i, requiredParam := range requiredMethodType.Parameters {
			concreteParam := concreteMethodType.Parameters[i]
			// Parameters must match exactly (no subtyping for parameters)
			if !latticeAtomIdentical(concreteParam, requiredParam) {
				return false
			}
		}
	}

	// All required methods are present with matching signatures
	return true
}

// checkFunctionConstraints checks that inferred type arguments satisfy function constraints
// This is called after type checking a function call to ensure constraints are satisfied
//
// Note: Full constraint checking in HM-style inference requires:
// 1. Unifying parameter types with argument types to get type variable bindings
// 2. Tracking which fresh type vars map to which original type var names
// 3. Checking that bound type variables satisfy their constraints
//
// For now, we do a simplified check: if we can directly match parameter types (that are type vars)
// with argument types, we check constraints. This works for simple cases but may miss
// constraints on type vars that appear only in return types or are inferred indirectly.
func (tc *TypeChecker) checkFunctionConstraints(scheme *TypeScheme, fnType *FunctionType, argTypes []Type, expr ast.Node) {
	if len(scheme.Constraints) == 0 {
		return // No constraints to check
	}

	// Try to infer type variable bindings from parameter-argument pairs
	// This is a simplified approach - full HM inference would use unification
	typeVarBindings := make(map[string]Type)
	unifier := NewUnifier()

	for i, paramType := range fnType.Parameters {
		if i >= len(argTypes) {
			continue
		}
		argType := argTypes[i]
		if argType == nil {
			continue
		}

		// Try to unify parameter type with argument type
		// This will give us bindings for type variables
		sub := unifier.Unify(paramType, argType)
		if sub != nil {
			// Apply substitution to see what type variables got bound
			// For now, we'll check if paramType is directly a TypeVar
			if typeVar, ok := paramType.(*TypeVar); ok {
				// Check if this type variable name has constraints
				for _, constraint := range scheme.Constraints {
					if constraint.Var == typeVar.Name {
						// Check that the argument type satisfies the constraint
						if !tc.SatisfiesConstraint(argType, constraint) {
							tc.addError(expr, "function call: type argument %s (inferred as %s) does not satisfy constraint: %s",
								typeVar.Name, argType, constraint)
						}
					}
				}
				typeVarBindings[typeVar.Name] = argType
			}
		}
	}

	// Check all constraints that we can verify with direct bindings
	for _, constraint := range scheme.Constraints {
		if concreteType, ok := typeVarBindings[constraint.Var]; ok {
			if !tc.SatisfiesConstraint(concreteType, constraint) {
				tc.addError(expr, "function call: type argument %s (inferred as %s) does not satisfy constraint: %s",
					constraint.Var, concreteType, constraint)
			}
		}
		// Note: Constraints on type variables that appear only in return types or are inferred
		// indirectly through unification are not checked here. Full constraint checking would
		// require tracking the full substitution mapping from instantiation through unification.
	}
}

// SatisfiesConstraint checks if a concrete type satisfies an interface constraint
// This is used when instantiating a polymorphic function with interface constraints
func (tc *TypeChecker) SatisfiesConstraint(concreteType Type, constraint Constraint) bool {
	// For each required interface, check if the concrete type implements it
	for _, ifaceName := range constraint.Interfaces {
		// Look up the interface type
		ifaceType, ok := tc.env.GetType(ifaceName)
		if !ok {
			// Interface not found - this is a type error
			tc.addError(nil, "constraint requirement %s not found", ifaceName)
			return false
		}

		// Check if concreteType implements the interface
		if !tc.implementsInterface(concreteType, ifaceType) {
			return false
		}
	}

	return true
}

// extractInterfacesFromConstraint extracts interface names from a constraint expression
// Handles both single interfaces (Identifier) and intersections (InfixExpression with &)
// This flattens intersection constraints into a list of interface names for storage in Constraint
func (tc *TypeChecker) extractInterfacesFromConstraint(expr ast.Expression) []string {
	interfaces := []string{}

	// Handle single interface: Reader
	if ident, ok := expr.(*ast.Identifier); ok {
		interfaces = append(interfaces, ident.Value)
		return interfaces
	}

	// Handle intersection: Reader & Writer & Closer
	if infix, ok := expr.(*ast.InfixExpression); ok && infix.Operator == "&" {
		// Recursively extract from left and right
		leftInterfaces := tc.extractInterfacesFromConstraint(infix.Left)
		rightInterfaces := tc.extractInterfacesFromConstraint(infix.Right)
		interfaces = append(interfaces, leftInterfaces...)
		interfaces = append(interfaces, rightInterfaces...)
		return interfaces
	}

	// Unknown constraint expression
	if node, ok := expr.(ast.Node); ok {
		tc.addError(node, "invalid constraint expression: %s", expr.String())
	} else {
		tc.addError(nil, "invalid constraint expression: %s", expr.String())
	}
	return interfaces
}

// SatisfiesIntersectionConstraint checks if a concrete type satisfies an intersection constraint
// This is used when checking constraints like T: Reader & Writer & Closer
func (tc *TypeChecker) SatisfiesIntersectionConstraint(concreteType Type, interfaces []string) bool {
	// For each required interface, check if the concrete type implements it
	for _, ifaceName := range interfaces {
		// Look up the interface type
		ifaceType, ok := tc.env.GetType(ifaceName)
		if !ok {
			// Interface not found - this is a type error
			tc.addError(nil, "constraint requirement %s not found", ifaceName)
			return false
		}

		// Check if concreteType implements the interface
		if !tc.implementsInterface(concreteType, ifaceType) {
			return false
		}
	}

	return true
}

// getLiteralType extracts the type of a literal object
func (tc *TypeChecker) getLiteralType(literal object.Object) Type {
	switch lit := literal.(type) {
	case *object.Integer:
		// Infer integer type from value
		// For now, default to i32, but could be more sophisticated
		return &PrimitiveType{Name: "i32"}
	case *object.String:
		return &StringType{}
	case *object.Boolean:
		return &BoolType{}
	case *object.Record:
		// For record literals, construct a RecordType
		fields := make(map[string]Type)
		for name, fieldObj := range lit.Fields {
			fields[name] = tc.getLiteralType(fieldObj)
		}
		return &RecordType{Fields: fields}
	default:
		return nil
	}
}

// checkInterfaceType type checks an interface definition
func (tc *TypeChecker) checkInterfaceType(stmt *ast.InterfaceType) {
	// The parser preserves the wider interface syntax for tooling. Until
	// checking and calling implement these contracts, reject them before
	// registering a weaker interface (docs/spec/20-types.md section 8).
	if len(stmt.TypeParams) > 0 {
		tc.addError(stmt.Name, "generic interface contracts are not supported yet")
		return
	}
	for _, method := range stmt.Methods {
		if method.ReceiverType != nil {
			tc.addError(method.ReceiverType, "typed interface receivers are not supported yet")
			return
		}
		for _, param := range method.Parameters {
			if param.Variadic {
				tc.addError(param.Name, "variadic interface methods are not supported yet")
				return
			}
		}
	}

	// Parse method signatures into FunctionTypes
	methods := make(map[string]*FunctionType)
	for _, method := range stmt.Methods {
		// Parse return type
		returnType := tc.parseTypeExpression(method.ReturnType)
		if returnType == nil {
			returnType = &UnitType{}
		}

		// Parse parameters
		paramTypes := []Type{}
		for _, param := range method.Parameters {
			paramType := tc.parseTypeExpression(param.Type)
			if paramType == nil {
				paramType = &UnitType{}
			}
			paramTypes = append(paramTypes, paramType)
		}

		// Create function type with full signature
		methods[method.Name.Value] = &FunctionType{
			Parameters: paramTypes,
			ReturnType: returnType,
		}
	}

	// Create interface type
	interfaceType := &InterfaceType{
		Name:    stmt.Name.Value,
		Methods: methods,
	}

	// Store in environment
	tc.env.SetTypeName(stmt.Name.Value, interfaceType)
}

// parseRecordComposition parses record composition and flattens it into a single record type
// Example: point3: type = point2 & { z: u8 }
// Example: point3_node: type = point3 & intrusive_dlist_node[point3]
func (tc *TypeChecker) parseRecordComposition(typeName string, expr ast.Expression) *RecordType {
	// Collect all record types from the composition chain
	fields := make(map[string]Type)

	// Recursively flatten the composition
	tc.flattenRecordComposition(expr, &fields)

	return &RecordType{Fields: fields}
}

// flattenRecordComposition recursively flattens a record composition expression
// into a single set of fields, checking for duplicate field names
func (tc *TypeChecker) flattenRecordComposition(expr ast.Expression, fields *map[string]Type) {
	if infix, ok := expr.(*ast.InfixExpression); ok && infix.Operator == "&" {
		// Recursively flatten left and right
		tc.flattenRecordComposition(infix.Left, fields)
		tc.flattenRecordComposition(infix.Right, fields)
		return
	}

	// Base case: either a record literal or a type name
	if recordLit, ok := expr.(*ast.RecordLiteral); ok {
		// Parse record literal fields
		for _, fieldName := range recordLit.FieldNames() {
			fieldExpr := recordLit.Fields[fieldName]
			fieldType := tc.parseTypeExpression(fieldExpr)
			if fieldType == nil {
				if node, ok := fieldExpr.(ast.Node); ok {
					tc.addError(node, "invalid field type in record composition: %s", fieldName)
				} else {
					tc.addError(recordLit, "invalid field type in record composition: %s", fieldName)
				}
				continue
			}

			// Check for duplicate field names
			if existingType, exists := (*fields)[fieldName]; exists {
				if !latticeAtomIdentical(existingType, fieldType) {
					if node, ok := fieldExpr.(ast.Node); ok {
						tc.addError(node, "duplicate field %s in record composition with conflicting types: %s vs %s",
							fieldName, existingType, fieldType)
					} else {
						tc.addError(recordLit, "duplicate field %s in record composition with conflicting types: %s vs %s",
							fieldName, existingType, fieldType)
					}
				}
			} else {
				(*fields)[fieldName] = fieldType
			}
		}
	} else if ident, ok := expr.(*ast.Identifier); ok {
		// Look up the type name and flatten its fields
		// This should be a record type
		typeScheme, ok := tc.env.Get(ident.Value)
		if !ok {
			tc.addCodedError(ident, CodeUnknownType, "type %s not found in record composition", ident.Value)
			return
		}

		// Instantiate the type scheme
		unifier := NewUnifier()
		typ := Instantiate(typeScheme, unifier)

		// Check if it's a record type
		if recordType, ok := typ.(*RecordType); ok {
			// Merge fields from the record type
			for fieldName, fieldType := range recordType.Fields {
				// Check for duplicate field names
				if existingType, exists := (*fields)[fieldName]; exists {
					if !latticeAtomIdentical(existingType, fieldType) {
						tc.addError(ident, "duplicate field %s in record composition with conflicting types: %s vs %s",
							fieldName, existingType, fieldType)
					}
				} else {
					(*fields)[fieldName] = fieldType
				}
			}
		} else {
			tc.addError(ident, "type %s in record composition is not a record type, got %T", ident.Value, typ)
		}
	} else {
		if node, ok := expr.(ast.Node); ok {
			tc.addError(node, "invalid expression in record composition: %T", expr)
		} else {
			tc.addError(nil, "invalid expression in record composition: %T", expr)
		}
	}
}

// noteGuardWrap reports an unsigned `+` or `*` that is computed inside an
// ordering comparison. `off + len <= cap` is the shape of a bounds guard,
// and on fixed-width unsigned operands the sum wraps mod 2^N before the
// comparison sees it, so an attacker-sized `len` passes the guard
// (CWE-190). The operators' wrapping contract is frozen
// (docs/spec/20-types.md §11.1), so this is a report, not a rejection: the
// arithmetic family (`u32_checked_add`, `u32_saturating_add`) or a
// rearranged guard (`off <= cap - len` once `len <= cap` holds) spells the
// intent. Subtraction is deliberately not reported: `off <= cap - len` is
// the recommended shape, and its precondition (`len <= cap`) is a plain
// guard the reader can see. Both operands literal is arithmetic the checker
// already folds; signed operands are out of scope (their wrap is a
// different rule).
func (tc *TypeChecker) noteGuardWrap(cmp *ast.InfixExpression, leftType, rightType Type) {
	sides := [...]struct {
		expr ast.Expression
		typ  Type
	}{{cmp.Left, leftType}, {cmp.Right, rightType}}
	for _, side := range sides {
		inner, ok := side.expr.(*ast.InfixExpression)
		if !ok || (inner.Operator != "+" && inner.Operator != "*") {
			continue
		}
		if tc.literalOperand(inner.Left) && tc.literalOperand(inner.Right) {
			continue
		}
		prim, ok := side.typ.(*PrimitiveType)
		if !ok {
			continue
		}
		fixed := tc.FixedWidthName(prim.Name)
		if fixed == "" || fixed[0] != 'u' {
			continue
		}
		verb := map[string]string{"+": "add", "*": "mul"}[inner.Operator]
		d := tc.addTypeInformation(inner, CodeGuardWrap,
			fmt.Sprintf("unsigned `%s` on %s inside an ordering guard wraps before the comparison", inner.Operator, fixed))
		if fixed == "u128" {
			// The checked family stops at 64 bits (20-types.md §11.1a).
			d.Advice = append(d.Advice, diagnostic.Advice{Kind: diagnostic.AdviceNote,
				Message: "compare against the remaining room so the guard cannot wrap"})
			continue
		}
		d.Advice = append(d.Advice, diagnostic.Advice{Kind: diagnostic.AdviceNote,
			Message: fmt.Sprintf("spell the intent: `%s_checked_%s` or `%s_saturating_%s` (20-types.md §11.1a), or compare against the remaining room so the guard cannot wrap", fixed, verb, fixed, verb)})
	}
}

// constantShiftCount evaluates a shift count fixed in the source: an
// integer literal, arithmetic over literals, or a builtin fixed-width
// conversion of either (`u32(8)`, `u32(4 + 4)`). It reports false for a
// count that reads a name, which is checked where it traps at run time.
// The checker's recorded operand types give each operation its width
// (typechecker/discharge.go's folder), so a count is folded at the type
// the language gives it, not at C's int.
func (tc *TypeChecker) constantShiftCount(expr ast.Expression) (uint64, bool) {
	if !tc.literalOnly.Is(expr) {
		call, ok := expr.(*ast.InvocationExpression)
		if !ok || call.CheckedBinding != ast.CallIntrinsic || len(call.Arguments) != 1 {
			return 0, false
		}
		ident, ok := call.Function.(*ast.Identifier)
		if !ok || tc.FixedWidthName(ident.Value) == "" || !tc.literalOnly.Is(call.Arguments[0]) {
			return 0, false
		}
	}
	info := tc.env.borrowMetadata()
	if info == nil {
		return 0, false
	}
	f := folder{checker: tc, types: info.expressions}
	return f.integer(expr)
}

// literalOperand reports an operand whose value is fixed in the source: a
// literal, or a fixed-width conversion of one (`u32(1)`), the spelling Oak
// programs use for typed constants.
func (tc *TypeChecker) literalOperand(expr ast.Expression) bool {
	if tc.literalOnly.Is(expr) {
		return true
	}
	call, ok := expr.(*ast.InvocationExpression)
	if !ok || len(call.Arguments) != 1 {
		return false
	}
	ident, ok := call.Function.(*ast.Identifier)
	if !ok || tc.FixedWidthName(ident.Value) == "" {
		return false
	}
	return tc.literalOnly.Is(call.Arguments[0])
}

// checkDispatchClauses validates every `dispatch { feature: function }`
// clause of the program (docs/spec/93-simd.md section 6): each slot names
// a feature of the closed catalog, at most once, and a top-level function
// of the identical signature — the same parameter types and return type,
// spelled the same — that is not the function itself and not dispatched
// in turn. The body stays the meaning; the clause is checked here so the
// backend and the interpreter can select without looking again.
func (tc *TypeChecker) checkDispatchClauses(program *ast.Program) {
	functions := map[string]*ast.FunctionStatement{}
	for _, stmt := range program.Statements {
		if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.Name != nil && fn.Receiver == nil {
			functions[fn.Name.Value] = fn
		}
	}
	signature := func(fn *ast.FunctionStatement) string {
		parts := make([]string, 0, len(fn.Parameters)+1)
		for _, param := range fn.Parameters {
			if param == nil || param.Type == nil {
				parts = append(parts, "?")
				continue
			}
			parts = append(parts, param.Type.String())
		}
		ret := "()"
		if fn.ReturnType != nil {
			ret = fn.ReturnType.String()
		}
		return "(" + strings.Join(parts, ", ") + ") -> " + ret
	}
	tc.dispatchRealizations = map[string]bool{}
	for _, fn := range functions {
		if len(fn.Dispatch) == 0 {
			continue
		}
		if len(fn.TypeParams) > 0 {
			// docs/spec/20-types.md section 11.2: no specialization selects a realization.
			tc.addCodedError(fn.Name, CodeMarkerOnGeneric, "dispatch: %s cannot be generic; target dispatch requires a concrete function", fn.Name.Value)
			continue
		}
		for _, slot := range fn.Dispatch {
			if slot.Realization != fn.Name.Value {
				tc.dispatchRealizations[slot.Realization] = true
			}
		}
		if fn.Body == nil {
			tc.addError(fn.Name, "dispatch: %s has no body; the body is the meaning the realizations are claimed equal to", fn.Name.Value)
			continue
		}
		seen := map[string]bool{}
		for _, slot := range fn.Dispatch {
			feature, known := semir.LookupCPUFeature(slot.Feature)
			if !known {
				tc.addError(fn.Name, "dispatch: unknown processor feature %q (the catalog: sve, sve2, rvv; docs/spec/93-simd.md section 6)", slot.Feature)
				continue
			}
			if seen[feature.Name] {
				tc.addError(fn.Name, "dispatch: feature %s appears twice", feature.Name)
				continue
			}
			seen[feature.Name] = true
			if slot.Realization == fn.Name.Value {
				tc.addError(fn.Name, "dispatch: %s cannot be its own realization", fn.Name.Value)
				continue
			}
			realization, isFn := functions[slot.Realization]
			if !isFn {
				tc.addError(fn.Name, "dispatch: %s is not a top-level function of this package", slot.Realization)
				continue
			}
			if len(realization.TypeParams) > 0 {
				tc.addCodedError(fn.Name, CodeMarkerOnGeneric, "dispatch: realization %s cannot be generic", slot.Realization)
				continue
			}
			if len(realization.Dispatch) != 0 {
				tc.addError(fn.Name, "dispatch: %s is itself dispatched; realizations are ordinary functions", slot.Realization)
				continue
			}
			// A definition-less realization is legal: its body is an
			// .oakasm unit's (docs/spec/93-simd.md section 6, asm units
			// as realizations); the asm gate requires the unit.
			if want, got := signature(fn), signature(realization); want != got {
				tc.addError(fn.Name, "dispatch: %s has signature %s, but %s is %s; a realization has the identical signature", slot.Realization, got, fn.Name.Value, want)
			}
		}
	}
}
