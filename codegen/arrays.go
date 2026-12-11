package codegen

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// Owned arrays as C values (docs/spec/90-backend.md section 10).
//
// An owned array [N]T is represented as a struct carrying the array,
// typedef struct oak_arr_T_N { T v[ N ]; } oak_arr_T_N;, so that C's own
// struct semantics give the value semantics the language specifies: a
// parameter is a copy, a return is a copy, whole-array assignment and
// record-field initialization from a binding are plain assignments. The
// wrapper has exactly the size and alignment of the raw array (no padding
// can follow an array whose size is a multiple of its alignment), so record
// layouts are unchanged; every element access spells .v before the index
// and keeps its bounds check.

// arrayWrapperName names the wrapper typedef of [length]element. The
// length follows the last underscore, so u8 x 16 and u8_16 x 1 stay apart.
func (cg *CodeGenerator) arrayWrapperName(element string, length int64) string {
	return fmt.Sprintf("oak_arr_%s_%d", cg.elementIdent(element), length)
}

// mangledElement makes an element's C spelling an identifier fragment:
// * becomes ptr and every other character outside the letters and digits
// an underscore, with runs collapsed and trimmed. Element spellings are not
// always fragments (_Atomic(u32), void *, const char *, a record of a
// package oak_sync__Once), and the result is what the typedefs and helpers
// of a container have always been named with: oak_span_void_ptr,
// oak_arr_Atomic_u32_4, oak_span_oak_sync_Once.
//
// The mangling is not injective. It reads oak_slab__SlabSlot, the record
// SlabSlot of package slab, and oak_slab_SlabSlot, a record slab_SlabSlot
// of the root package, as one fragment, and likewise oak_Cell_ and
// oak_Cell, _Bool and Bool. Only elementIdent may call it.
func mangledElement(element string) string {
	var mangled strings.Builder
	pendingUnderscore := false
	for _, r := range element {
		isIdent := r == '_' || (r >= '0' && r <= '9') || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z')
		switch {
		case r == '*':
			if mangled.Len() > 0 {
				mangled.WriteByte('_')
			}
			mangled.WriteString("ptr")
			pendingUnderscore = false
		case isIdent && r != '_':
			if pendingUnderscore && mangled.Len() > 0 {
				mangled.WriteByte('_')
			}
			mangled.WriteRune(r)
			pendingUnderscore = false
		default:
			pendingUnderscore = true
		}
	}
	return mangled.String()
}

// elementIdent names an element type inside the typedefs and helpers of
// its containers: oak_view_<e>, oak_span_<e>, oak_arr_<e>_<n>,
// oak_view_index_<e> and the rest (docs/spec/90-backend.md, "C identifier
// mangling"). Two element types of one unit never share a fragment, or a
// read through one container would use the other's layout.
//
// The fragment is the mangled spelling, which leaves every name as it was
// while no other element of the unit mangles to it. The unit records which
// spelling owns each fragment; an element whose mangled spelling another
// element owns takes it behind a 0, the digit oak_0_<name> uses: no
// spelling mangles to a fragment that starts with one, and the table is
// asked again in any case. An element that is not a fragment already never
// takes the name of a type the unit itself defines (_Bool beside Bool), so
// oak_view_u8 is the view of u8 wherever the emitter writes it out.
//
// The first container to need a fragment decides its owner. Types are
// emitted in dependency order and type positions are walked in program
// order, for the header as for the C file, so the result is a function of
// the program.
func (cg *CodeGenerator) elementIdent(element string) string {
	if fragment, named := cg.elementFragments[element]; named {
		return fragment
	}
	fragment := mangledElement(element)
	if fragment != element && unitNames[fragment] {
		fragment = "0" + fragment
	}
	for cg.fragmentOwners[fragment] {
		fragment = "0" + fragment
	}
	if cg.elementFragments == nil {
		cg.elementFragments = make(map[string]string)
		cg.fragmentOwners = make(map[string]bool)
	}
	cg.elementFragments[element] = fragment
	cg.fragmentOwners[fragment] = true
	return fragment
}

// arrayTypeName returns the wrapper typedef name for [length]element,
// emitting the typedef at the current output position the first time it is
// requested. Type positions are pre-walked (preEmitContainerTypes) and record
// and union emitters resolve their member types before opening the struct,
// so the first request always lands at file scope; a request that would
// land inside a function body fails closed with a marker instead of
// emitting a typedef where C forbids one.
func (cg *CodeGenerator) arrayTypeName(element string, length int64) string {
	name := cg.arrayWrapperName(element, length)
	if cg.types[name] {
		return name
	}
	if cg.emittingBodies {
		return fmt.Sprintf("OAK_UNSUPPORTED_ARRAY_TYPE_POSITION(%s)", name)
	}
	cg.types[name] = true
	defer cg.headerItem()()
	cg.write(fmt.Sprintf("typedef struct %s { %s v[ %d ]; } %s;\n\n", name, element, length, name))
	return name
}

// arrayEqualityName emits, once, the element-wise equality of an owned
// array of scalars the program compares, by itself or inside a sum type
// or record (typechecker/equality.go admits integer and Bool elements
// only, so `!=` is exact), and returns its name.
//
// The function is emitted at the current output position, after the
// wrapper typedef it takes, so every caller asks at file scope: the
// equality function of a sum type or record resolves its terms before it
// opens, and the arrays a body compares are emitted ahead of the bodies
// (emitArrayEqualities). A first request that would land inside a function
// body fails closed with a marker, as arrayTypeName does, instead of
// emitting a function where C forbids one (the review found
// `function definition is not allowed here`: adt-patterns-records F9).
func (cg *CodeGenerator) arrayEqualityName(element string, length int64) string {
	name := cg.arrayWrapperName(element, length)
	key := "eq:" + name
	if !cg.types[key] {
		if cg.emittingBodies {
			return fmt.Sprintf("OAK_UNSUPPORTED_ARRAY_EQUALITY_POSITION(%s)", name)
		}
		cg.types[key] = true
		cg.arrayTypeName(element, length)
		cg.write(fmt.Sprintf("static inline Bool oak_eq_%s( %s a, %s b ) { for ( size_t i = 0; i < %d; ++i ) { if ( a.v[ i ] != b.v[ i ] ) { return oak_Bool_False; } } return oak_Bool_True; }\n\n", name, name, name, length))
	}
	return "oak_eq_" + name
}

// walkTypePositions visits every type expression written in the program
// outside type declarations: parameter, receiver, and return types, local
// and global declaration types, and the type annotations of array literals
// wherever they appear in expressions. Type declarations (records, tagged
// unions) resolve their own member types when they are emitted, in
// dependency order (codegen/mono.go). visitResult is called as well for
// the result type of every function, declared at package level or inside
// a body, and of every typed function literal: the one position that
// writes its type as a word ahead of a name the type does not hold
// (codegen/function_types.go). The declaration of a template inside a body
// is no position: nothing of it is emitted (templateOfBody).
func walkTypePositions(program *ast.Program, visit func(ast.Expression), visitCall func(*ast.InvocationExpression), visitResult func(ast.Expression), visitBareLiteral func(*ast.ArrayLiteral)) {
	var walkStmt func(stmt ast.Statement)
	var walkExpr func(expr ast.Expression)
	walkBlock := func(block *ast.BlockStatement) {
		if block == nil {
			return
		}
		for _, inner := range block.Statements {
			walkStmt(inner)
		}
	}
	walkExpr = func(expr ast.Expression) {
		switch e := expr.(type) {
		case nil:
		case *ast.ArrayLiteral:
			if e.Type != nil {
				visit(e.Type)
			} else if visitBareLiteral != nil {
				// A literal the lowering did not annotate still has the
				// checker's type. A refinement predicate is such a place:
				// it is not lowered with the bodies.
				visitBareLiteral(e)
			}
			for _, element := range e.Elements {
				walkExpr(element)
			}
		case *ast.RecordLiteral:
			for _, field := range e.FieldOrder {
				walkExpr(field.Value)
			}
		case *ast.PrefixExpression:
			walkExpr(e.Right)
		case *ast.InfixExpression:
			walkExpr(e.Left)
			walkExpr(e.Right)
		case *ast.IndexExpression:
			walkExpr(e.Left)
			walkExpr(e.Index)
		case *ast.SliceExpression:
			walkExpr(e.Seq)
			walkExpr(e.Low)
			walkExpr(e.High)
		case *ast.InvocationExpression:
			visitCall(e)
			walkExpr(e.Function)
			for _, argument := range e.Arguments {
				walkExpr(argument)
			}
		case *ast.BlockExpression:
			walkBlock(e.Block)
		case *ast.FunctionLiteral:
			if e.ReturnType != nil {
				visit(e.ReturnType)
				visitResult(e.ReturnType)
			}
			walkBlock(e.Body)
		case *ast.MatchExpression:
			walkExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				walkExpr(arm.Body)
			}
		case *ast.VariantExpression:
			walkExpr(e.Payload)
		}
	}
	walkStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case nil:
		case *ast.ADTType:
			// A refinement's predicate is not lowered with the bodies,
			// but it is an expression the backend emits and may name
			// container types of its own.
			walkExpr(s.Refinement)
		case *ast.VariableDeclaration:
			if s.Type != nil {
				visit(s.Type)
			}
			walkExpr(s.Value)
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		case *ast.AssignmentStatement:
			walkExpr(s.Value)
		case *ast.IndexAssignmentStatement:
			walkExpr(s.Target)
			walkExpr(s.Value)
		case *ast.FunctionStatement:
			// The types a template declared in a body writes are over its
			// type parameters, and are no types of the program: each
			// instance writes its own (templateOfBody).
			if templateOfBody(s) {
				return
			}
			if s.Receiver != nil && s.Receiver.Type != nil {
				visit(s.Receiver.Type)
			}
			for _, param := range s.Parameters {
				if param.Type != nil && !param.Variadic {
					visit(param.Type)
				}
			}
			if s.ReturnType != nil {
				visit(s.ReturnType)
				visitResult(s.ReturnType)
			}
			walkExpr(s.Body)
		case *ast.WhileStatement:
			walkExpr(s.Condition)
			walkBlock(s.Body)
		case *ast.IfStatement:
			walkExpr(s.Condition)
			walkBlock(s.Consequence)
			walkStmt(s.Alternative)
		case *ast.BlockStatement:
			walkBlock(s)
		case *ast.UnsafeBlock:
			walkBlock(s.Body)
		}
	}
	for _, stmt := range program.Statements {
		walkStmt(stmt)
	}
}

// initializerElements is the number of elements at which a C compiler stops
// counting an initializer's: clang counts them in 32 bits, so an array of
// 2^32 elements is "an aggregate with no elements" to `{0}`, and one of
// 2^32 + 1 is an aggregate of one.
const initializerElements = 1 << 32

// arrayDimensions lists the lengths of an owned array type and of the owned
// arrays its elements are, outermost first: [2][4]u8 is 2, 4. They are the
// aggregates `{0}` reaches, since it names the first element of the first
// element.
func (cg *CodeGenerator) arrayDimensions(info localContainer) []int64 {
	var lengths []int64
	for info.kind == containerOwnedArray {
		lengths = append(lengths, info.length)
		if info.elementType == nil {
			break
		}
		info = cg.classifyContainer(info.elementType)
	}
	return lengths
}

// zeroArrayInitializer is the zero initializer of an owned-array wrapper,
// given the lengths of its dimensions (arrayDimensions): {0} zeroes the
// first element of the first element and, by C's rule, the rest. Two
// arrays have no such element for it to name, and their wrapper takes the
// empty braces, which zero every member: an array with a dimension of no
// elements, wherever the dimension stands, and an array with a dimension
// of 2^32 or more elements, whose count the C compiler does not hold
// (initializerElements). `big: [4294967296]u8` was clang's "initializer
// for aggregate with no elements requires explicit braces", and so was
// `rows: [2][0]u8` while the empty braces were written for a first
// dimension of zero alone (docs/spec/90-backend.md section 6d). Only
// zeroInitializer asks it.
func zeroArrayInitializer(lengths ...int64) string {
	for _, length := range lengths {
		if length == 0 || length >= initializerElements {
			return " = { { } }"
		}
	}
	return " = {0}"
}
