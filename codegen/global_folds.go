package codegen

// The value of a constant initializer (docs/spec/60-effects-allocation.md
// section 10a, docs/spec/90-backend.md sections 5b and 8a).
//
// A top-level binding is static storage, and what the generated C holds
// in it is the value the language gives the initializer. The language's
// arithmetic is not C's: an operator wraps in the width of its own
// operands (docs/spec/20-types.md section 11.1), where C first promotes a
// narrow operand to `int`, and a conversion, a shift and a division have
// the results the specification gives them and not the ones a C constant
// expression has. So no operation of an initializer is left for the C
// compiler to evaluate. A scalar that the program wrote as one literal, or
// as a constructor of a fixed-width integer type over one, is written as
// the program wrote it (literalForm). Every other scalar, an operator, a
// constructor of anything else, a conversion, a read of an earlier
// constant, is evaluated here by the interpreter, the first witness of the
// language's arithmetic, at the types the checker recorded, and written as
// the literal of its value.
//
// Before this the fold was a list of cases: an initializer was evaluated
// when it held a conversion or a read of a constant, or an operator whose
// type was one of eight integer types or Bool. An operator of a `u128`
// binding, a comparison at `u128` and a float operation went out as C
// expressions, with the operands of a narrower operation inside them
// promoted: `x: u128 = u128(u8(200) + u8(100))` was 300 in every built
// program, 44 for the initializers after it (which read the interpreter's
// value) and 44 for `oak prove`.
//
// The same evaluation says which bindings have no value: an operation
// that traps (a division by a constant zero, a shift by a constant count
// of the width, a float outside the range of the integer it is truncated
// to), a value static storage does not hold, and a value of a type whose
// width the C backend has no name for. The code generator refused those
// when it came to the declaration, after `oak vet` had accepted the
// program. FoldGlobals is the one judgment: the compilation asks it at
// its last gate, for `oak vet` as for a build
// (compiler/static_initializers.go), and the emitter reads the values it
// recorded (emitGlobal).

import (
	"fmt"
	"math"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// notFoldedMarker stands for an initializer the generator has no value
// for, in C that is never handed to a C compiler: the refusal ends the
// emission (FailClosedPrefixes).
const notFoldedMarker = "OAK_GLOBAL_INITIALIZER_NOT_FOLDED"

// GlobalFolds is the evaluation of the constant initializers of a
// program's top-level bindings, in the order of the file.
type GlobalFolds struct {
	checker *typechecker.TypeChecker
	// env binds each constant binding evaluated so far to its value, for
	// the initializers after it.
	env *object.Environment
	// constants names those bindings: the set the judgment of a constant
	// initializer is made against (typechecker.IsConstantInitializerIn).
	constants map[string]bool
	// targets names the target constants, whose value only the C compiler
	// knows (docs/spec/92-ffi.md section 2.11).
	targets map[string]bool
	// bindings is the outcome for each binding that has an initializer to
	// judge, and scalars the C spelling of each scalar that was evaluated.
	bindings map[*ast.VariableDeclaration]*globalFold
	scalars  map[ast.Expression]string
	refusals []GlobalRefusal
	// reads names what the initializers of the program read; nil when one
	// of them holds a form the walk does not know, and every binding is
	// then taken to be read (initializerReads).
	reads map[string]bool
}

// globalFold is the outcome for one binding.
type globalFold struct {
	// constant: the initializer is one of the constant forms, read against
	// the constants declared before it.
	constant bool
	// refusal is the reason the initializer has no value, or "".
	refusal string
	// bound: the binding is a constant the initializers after it may read.
	bound bool
}

// GlobalRefusal is one top-level binding whose constant initializer the
// code generator has no value for, with the reason, as the generator words
// it and with every name spelled as the program wrote it.
type GlobalRefusal struct {
	Declaration *ast.VariableDeclaration
	Message     string
	// Kind says which of the reasons it is, for the advice a diagnostic
	// gives: FoldTraps, FoldNotStorable or FoldNoWidth.
	Kind FoldRefusalKind
	// Type is the type the C backend has no width for (FoldNoWidth).
	Type string
}

// FoldRefusalKind is the kind of reason an initializer has no value.
type FoldRefusalKind int

const (
	// FoldTraps: an operation of the initializer has no result, and traps
	// where a program evaluates it.
	FoldTraps FoldRefusalKind = iota
	// FoldNotStorable: the value is one static storage is not written
	// from: a string, a record, an array or a function read from an
	// earlier binding.
	FoldNotStorable
	// FoldNoWidth: the value has a type whose width is the target's, read
	// from an earlier binding, and the C backend has no name to write a
	// constant of that type with.
	FoldNoWidth
)

// FoldGlobals evaluates the constant initializers of the program's
// top-level bindings as the emitter is handed them, lowered, in the order
// of the file. It reads the declarations the emitter reads and skips the
// ones the emitter does not evaluate: a binding without storage or
// without a type, an atomic cell, a target constant, a binding with no
// initializer, and one whose initializer is no constant, each of which
// another check refuses or needs no value.
func FoldGlobals(program *ast.Program, tc *typechecker.TypeChecker) *GlobalFolds {
	folds := &GlobalFolds{
		checker:   tc,
		env:       evaluator.NewConstantEnvironment(program, tc),
		constants: map[string]bool{},
		targets:   map[string]bool{},
		bindings:  map[*ast.VariableDeclaration]*globalFold{},
		scalars:   map[ast.Expression]string{},
	}
	if program == nil {
		return folds
	}
	if tc != nil {
		for _, constant := range tc.TargetConstants() {
			folds.targets[constant.Name] = true
		}
	}
	folds.reads = initializerReads(program)
	for _, stmt := range program.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil || decl.Type == nil || decl.Value == nil {
			continue
		}
		if _, atomic := atomicTypeC(decl.Type); atomic {
			continue
		}
		if bindingWithoutStorage(decl) != "" || folds.targets[decl.Name.Value] {
			continue
		}
		folds.bindings[decl] = folds.judge(decl)
	}
	return folds
}

// judge evaluates one binding's initializer.
func (f *GlobalFolds) judge(decl *ast.VariableDeclaration) *globalFold {
	fold := &globalFold{constant: typechecker.IsConstantInitializerIn(decl.Value, f.constants)}
	if !fold.constant {
		return fold
	}
	refuse := func(kind FoldRefusalKind, typeName, format string, args ...any) *globalFold {
		fold.refusal = modules.DemangleText(ast.SourceSpelling(fmt.Sprintf(format, args...)))
		f.refusals = append(f.refusals, GlobalRefusal{Declaration: decl, Message: fold.refusal, Kind: kind, Type: typeName})
		return fold
	}
	// The annotation types a scalar that is the whole initializer and
	// that nothing else types.
	hint := ""
	if typeName, isIdent := decl.Type.(*ast.Identifier); isIdent {
		hint = typeName.Value
	}
	var failed *scalarRefusal
	evaluated := 0
	f.eachScalar(decl.Value, func(scalar ast.Expression) {
		if failed != nil || literalForm(scalar) {
			return
		}
		evaluated++
		own := ""
		if scalar == decl.Value {
			own = hint
		}
		spelling, refusal := f.scalar(scalar, own)
		if refusal != nil {
			failed = refusal
			return
		}
		f.scalars[scalar] = spelling
	})
	if failed != nil {
		return refuse(failed.kind, failed.typeName, "%s", failed.message)
	}
	// A measured constant is no constant for the initializers after it:
	// its value is the load's.
	if decl.Measured != nil {
		return fold
	}
	// A binding whose every scalar is written as the program wrote it, and
	// that no initializer reads, has nothing to evaluate: the tables of a
	// program are such, and are not built here to be read by no one.
	if evaluated == 0 && f.reads != nil && !f.reads[decl.Name.Value] {
		f.constants[decl.Name.Value] = true
		fold.bound = true
		return fold
	}
	// The binding takes its value as a session and `oak prove` give it
	// one: what the initializers after it read.
	if result := evaluator.Eval(decl, f.env); result != nil {
		if e, isErr := result.(*object.Error); isErr {
			return refuse(FoldTraps, "", "global %s does not fold for later initializers: %s", decl.Name.Value, e.Message)
		}
	}
	f.constants[decl.Name.Value] = true
	fold.bound = true
	return fold
}

// initializerReads names what the initializers of the program's top-level
// bindings read: every identifier that stands in one. It is nil where an
// initializer holds a form this walk does not know, so that nothing is
// taken to be unread on its word.
func initializerReads(program *ast.Program) map[string]bool {
	names := map[string]bool{}
	for _, stmt := range program.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Value == nil {
			continue
		}
		if !collectReads(decl.Value, names) {
			return nil
		}
	}
	return names
}

// collectReads adds the identifiers of expr to names, and reports false
// for a form it does not know.
func collectReads(expr ast.Expression, names map[string]bool) bool {
	switch e := expr.(type) {
	case nil, *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean, *ast.StringLiteral, *ast.FieldAccessorExpression:
		return true
	case *ast.Identifier:
		names[e.Value] = true
		return true
	case *ast.PrefixExpression:
		return collectReads(e.Right, names)
	case *ast.InfixExpression:
		return collectReads(e.Left, names) && collectReads(e.Right, names)
	case *ast.InvocationExpression:
		if !collectReads(e.Function, names) {
			return false
		}
		for _, argument := range e.Arguments {
			if !collectReads(argument, names) {
				return false
			}
		}
		return true
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			if !collectReads(field.Value, names) {
				return false
			}
		}
		return true
	case *ast.ArrayLiteral:
		for _, element := range e.Elements {
			if !collectReads(element, names) {
				return false
			}
		}
		return true
	case *ast.IndexExpression:
		return collectReads(e.Left, names) && collectReads(e.Index, names)
	}
	return false
}

// eachScalar visits the scalars of an initializer: the fields of a record
// literal and the elements of an array literal, to any depth, and anything
// else as it stands. A string literal is no scalar: it is written as the
// address and the length of its bytes (emitFileScopeInitializer).
func (f *GlobalFolds) eachScalar(expr ast.Expression, visit func(ast.Expression)) {
	switch e := expr.(type) {
	case *ast.StringLiteral:
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			f.eachScalar(field.Value, visit)
		}
	case *ast.ArrayLiteral:
		for _, element := range e.Elements {
			f.eachScalar(element, visit)
		}
	default:
		visit(expr)
	}
}

// literalForm reports a scalar the program wrote as one literal, which is
// written as the program wrote it: an integer, a float or a Bool literal,
// either number under one minus sign (a literal has no sign of its own,
// and the checker types the negated literal as one,
// docs/spec/20-types.md section 11.3.2), and a field accessor, which is
// the name of a function.
//
// A constructor of a fixed-width integer type over one integer literal is
// such a scalar too, `u8(200)` and `i64(-5)`: the checker holds the
// literal to the range of the type, so C's conversion of it is exact, and
// the tables of a program are written in this form, one constructor for
// each element. The constructors of the other names are evaluated: C has
// no type of their name.
//
// The constructor is the builtin conversion only where the checker says
// so (ast.CallIntrinsic, read where every callee is, builtinCallee in
// callee.go), and never by its spelling: a program may name a
// refinement like a builtin type, `u8: type = u16 where value < 300`, and
// `u8(300)` is then the checked constructor of that refinement
// (ast.CallRefinement, docs/spec/20-types.md section 12). It is evaluated
// like every other scalar, so that the predicate is asked of the argument
// and a binding outside it is refused. Read by its name, it was written
// as it stood: the binding was accepted without the predicate being
// asked, and one outside it went to the C compiler as a call in a static
// initializer, which the C compiler refused.
func literalForm(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean, *ast.StringLiteral, *ast.FieldAccessorExpression:
		return true
	case *ast.PrefixExpression:
		return signedLiteral(e, true)
	case *ast.InvocationExpression:
		constructed, builtin := builtinCallee(e)
		if !builtin || len(e.Arguments) != 1 {
			return false
		}
		switch constructed.Value {
		case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64":
		default:
			return false
		}
		switch argument := e.Arguments[0].(type) {
		case *ast.IntegerLiteral:
			return true
		case *ast.PrefixExpression:
			return signedLiteral(argument, false)
		}
	}
	return false
}

// signedLiteral reports one literal under one minus sign: an integer
// literal, or a float literal where floats says so.
func signedLiteral(e *ast.PrefixExpression, floats bool) bool {
	if e.Operator != "-" {
		return false
	}
	switch e.Right.(type) {
	case *ast.IntegerLiteral:
		return true
	case *ast.FloatLiteral:
		return floats
	}
	return false
}

// scalarRefusal is why one scalar has no value.
type scalarRefusal struct {
	kind     FoldRefusalKind
	typeName string
	message  string
}

// scalar evaluates one scalar of an initializer with the interpreter and
// gives the C literal of its value, or the reason it has none. hint is the
// binding's own annotation where the scalar is the whole initializer.
//
// The interpreter is the first witness of every operator's and every
// conversion's bit-exact semantics (docs/spec/20-types.md sections 11.1
// and 11.3.4), and the differential tests hold it to the C helpers, so
// the literal is the value the same expression has in a function.
func (f *GlobalFolds) scalar(expr ast.Expression, hint string) (string, *scalarRefusal) {
	typeName, typed := "", false
	if f.checker != nil {
		typeName, typed = f.checker.FoldedConstantType(expr)
	}
	switch v := evaluator.Eval(expr, f.env).(type) {
	case *object.Integer:
		// The value is written as a constant of the type the checker gives
		// the scalar, which the C compiler then converts to the binding's
		// as the language does (an unsigned value widens with zeros).
		if cType, named := foldedIntegerType(typeName); typed && named {
			return integerConstant(cType, v.Value), nil
		}
		if typed && targetWidthName(typeName) {
			return "", &scalarRefusal{kind: FoldNoWidth, typeName: typeName, message: fmt.Sprintf(
				"global initializer %s folds to a value of type %s, which the C backend has no constant for", expr.String(), typeName)}
		}
		if cType, named := foldedIntegerType(hint); !typed && named {
			return integerConstant(cType, v.Value), nil
		}
		// Nothing names the type: a `&`, `|` or `^` of literals, for which
		// the checker records none. The operands are literals of the
		// position's unsigned type, so the value is one too, and it is
		// written as the literal the program could have written.
		if v.Value < 0 {
			return fmt.Sprintf("%dULL", uint64(v.Value)), nil
		}
		return fmt.Sprintf("%d", v.Value), nil
	case *object.U128:
		// Both words are integer constants at file scope.
		return fmt.Sprintf("((((u128)%dULL) << 64) | %dULL)", v.Hi, v.Lo), nil
	case *object.Float:
		if !typed && hint != "" {
			typeName, typed = hint, true
		}
		switch {
		case v.Bits == 8 || v.Bits == 16:
			return fmt.Sprintf("((%s)0x%Xu)", v.Format, evaluator.StorageBits(v)), nil
		case typeName == "f32" || (v.Bits == 32 && !typed):
			return cFloatConstant("f32", v.Value), nil
		}
		return cFloatConstant("f64", v.Value), nil
	case *object.Boolean:
		if v.Value {
			return "oak_Bool_True", nil
		}
		return "oak_Bool_False", nil
	case *object.Error:
		return "", &scalarRefusal{kind: FoldTraps, message: fmt.Sprintf("global initializer %s does not fold: %s", expr.String(), v.Message)}
	case nil:
		return "", &scalarRefusal{kind: FoldNotStorable, message: fmt.Sprintf("global initializer %s folds to no value, which static storage cannot hold", expr.String())}
	default:
		return "", &scalarRefusal{kind: FoldNotStorable, message: fmt.Sprintf("global initializer %s folds to %s, which static storage cannot hold", expr.String(), v.Type())}
	}
}

// foldedIntegerType is the C type a folded integer of the checker's type
// is written with: the fixed-width types as they are, the two aliases as
// the types they are, and `int` as C's own, which has its width on every
// target (docs/spec/90-backend.md section 2a).
func foldedIntegerType(name string) (string, bool) {
	switch name {
	case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "int":
		return name, true
	case "byte":
		return "u8", true
	case "rune":
		return "u32", true
	}
	return "", false
}

// targetWidthName reports a type whose width is the target's and that the
// fold has no C name for. The declarator of a binding of such a type is
// written with the target's width, and an operator over it is recorded at
// that width, so those build; a value read from an earlier binding of the
// type keeps the type's own name, which the generated C does not declare.
// What the three names lower to is not settled (docs/spec/90-backend.md
// section 5b), so the binding is refused and not given a width here.
func targetWidthName(name string) bool {
	return name == "uint" || name == "uptr" || name == "ptr"
}

// integerConstant spells a folded integer as a C constant of the type. A
// u64 of 2^63 or more is held by the interpreter as its 64 bits, and is
// written with its own digits; a u128 that the interpreter holds as an
// integer is one that fits 64 bits, and is written the same way.
func integerConstant(cType string, value int64) string {
	if value < 0 && (cType == "u64" || cType == "u128") {
		return fmt.Sprintf("((%s)(%dULL))", cType, uint64(value))
	}
	if value == math.MinInt64 {
		return fmt.Sprintf("((%s)(-9223372036854775807LL - 1))", cType)
	}
	return fmt.Sprintf("((%s)(%d))", cType, value)
}

// Refusals returns the bindings the evaluation has no value for, in the
// order of the file: at most one reason for each binding, the first the
// evaluation met.
func (f *GlobalFolds) Refusals() []GlobalRefusal {
	if f == nil {
		return nil
	}
	return f.refusals
}

// of returns the outcome for a binding, or nil for one that was not
// judged.
func (f *GlobalFolds) of(decl *ast.VariableDeclaration) *globalFold {
	if f == nil {
		return nil
	}
	return f.bindings[decl]
}

// folded returns the C literal of a scalar the evaluation folded.
func (f *GlobalFolds) folded(expr ast.Expression) (string, bool) {
	if f == nil {
		return "", false
	}
	spelling, ok := f.scalars[expr]
	return spelling, ok
}
