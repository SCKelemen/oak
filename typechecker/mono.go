package typechecker

// Monomorphization support (docs/spec/20-types.md, docs/spec/30-adts): the
// type checker is the single authority for which concrete instantiations of
// each generic ADT a program uses and which instantiation every variant
// expression and match was checked against. The backend consumes these
// records instead of guessing by variant name — resolution is decided where
// typing happens. Maintained alongside Oak.Monomorphization (Lean), which
// proves payload substitution preserves the variant structure.

import (
	"fmt"
	"maps"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/token"
)

// Instantiation identifies one concrete generic-ADT instantiation: the
// declared name plus its argument atoms in order.
type Instantiation struct {
	ADT  string
	Args []string
	// symbol is filled for an instantiation registered for emission.
	symbol string
}

// MangledName is the instantiation's flat Oak-level name (the backend adds
// its usual oak_ prefix). Built only from parser-validated identifiers and
// the primitive table. An argument that has no name, an array or a view or
// a function type, stands in it as an identifier fragment
// (structural_atoms.go): Opt[[4]u8] is Opt_arr_u8_4.
//
// The name is made from the names the program gave the declaration and
// the arguments (WrittenTypeName). A type the root declares under a name
// the language means stands in the tree under an internal spelling
// (ast.GivenUpName), and an instance spelled from it, `Pair_0own_len` for
// `Pair[len]`, had that spelling in the emitted C and in the header, where
// the same program had `oak_Pair_len` before the root gave the name up;
// and nothing asked whether `Pair_len` was free. The tuple keeps the
// internal spellings: they are what tells the root's type from another.
//
// One tuple has no customary spelling: an argument that is a type the
// root declares under a builtin type's name. `Pair[u8]` is `Pair_u8`, and
// that name is the builtin's instance in every text that writes the
// application, whichever of the two the checker meets first. The root's
// instance takes the generated spelling (modules.Specialization), with the
// argument written as no program can write a type (rootsOwn).
func (inst Instantiation) MangledName() string {
	if inst.symbol != "" {
		return inst.symbol
	}
	if len(inst.Args) == 0 {
		return inst.ADT
	}
	declaration, arguments, customary := inst.spelledParts()
	if !customary {
		return modules.Specialization(declaration, arguments)
	}
	name := WrittenTypeName(inst.ADT)
	for i, arg := range inst.Args {
		if fragment, structural := structuralAtomFragment(arg); structural {
			name += "_" + fragment
			continue
		}
		name += "_" + arguments[i]
	}
	return name
}

// WrittenTypeName is the name the program gave a type: of a type the root
// declares under a name the language means, which the compiler holds
// under an internal spelling (ast.GivenUpName), the name without it, and
// of any other type its name. A name the compiler makes from a type's
// name, an instance's or a generated function's, is made from this one.
func WrittenTypeName(name string) string {
	if written, givenUp := ast.GivenUp(name); givenUp {
		return written
	}
	return name
}

// rootsOwn begins, in the generated spelling of an instance, an argument
// that is a type the root declares under a builtin type's name: the
// instance of `Pair` at the root's `u8` is `__oak_spec__Pair__root_du8__`,
// which a message spells `Pair[root.u8]` (modules.DemangleText). No atom
// holds a dot, so no other tuple has the spelling.
const rootsOwn = "root."

// spelledParts are the declaration and the arguments of the tuple as a
// name is made of them, each under the name the program gave it, and
// whether the tuple has a customary spelling (MangledName).
func (inst Instantiation) spelledParts() (declaration string, arguments []string, customary bool) {
	declaration = inst.ADT
	if user, shadowed := ast.BuiltinShadowed(declaration); shadowed {
		declaration = user
	}
	declaration = WrittenTypeName(declaration)
	arguments = make([]string, len(inst.Args))
	customary = true
	for i, arg := range inst.Args {
		spelled, plain := spelledAtom(arg)
		arguments[i] = spelled
		customary = customary && plain
	}
	return declaration, arguments, customary
}

// spelledAtom is an argument atom with every name in it as the program
// gave it, and whether it holds no type the root declares under a builtin
// type's name. The atom of a named type is its name, and the atom of an
// array, a view, a span or a function type holds the names of its
// components between the marks of structural_atoms.go.
func spelledAtom(atom string) (spelled string, plain bool) {
	var out strings.Builder
	plain = true
	name := func(text string) {
		written, givenUp := ast.GivenUp(text)
		switch {
		case !givenUp:
			out.WriteString(text)
		case BuiltinType(written):
			out.WriteString(rootsOwn + written)
			plain = false
		default:
			out.WriteString(written)
		}
	}
	start := 0
	for at := 0; at < len(atom); at++ {
		switch atom[at] {
		case '[', ']', '(', ')', ',', '>':
			name(atom[start:at])
			out.WriteByte(atom[at])
			start = at + 1
		}
	}
	name(atom[start:])
	return out.String(), plain
}

// ChooseName keeps the customary spelling whenever it identifies this tuple.
// If another tuple already owns it, separators between escaped components
// preserve every boundary, including underscores inside declaration names.
// See Oak.Monomorphization.encodeArgs_injective.
func (inst Instantiation) ChooseName(known map[string]Instantiation, reserved bool) (name string, cached bool) {
	return inst.chooseName(inst.MangledName(), known, reserved)
}

func (inst Instantiation) chooseName(short string, known map[string]Instantiation, reserved bool) (name string, cached bool) {
	name = short
	previous, found := known[name]
	if (!found && !reserved) || (found && previous.ADT == inst.ADT && slices.Equal(previous.Args, inst.Args)) {
		return name, found
	}

	// The generated spelling is made from the name the program gave the
	// declaration, as the short one is (instantiateFunctionTemplate): of a
	// function declared under a builtin's name it holds `len`, not the
	// internal `0fn_len`, which a message would print as it stands. So of
	// a generic type the root declares under a name the language means
	// (ast.GivenUpName), and of an argument that is such a type
	// (spelledParts).
	declaration, arguments, _ := inst.spelledParts()
	name = modules.Specialization(declaration, arguments)
	previous, found = known[name]
	if found && (previous.ADT != inst.ADT || !slices.Equal(previous.Args, inst.Args)) {
		return "", false
	}
	return name, found
}

// specializationName resolves one tuple across the shared namespace of
// emitted types and functions. A source declaration may also own its short
// spelling. Validation checkers adopt the same allocation choices.
func (tc *TypeChecker) specializationName(inst Instantiation) (string, bool) {
	short := inst.MangledName()
	return inst.chooseName(short, tc.specializationNames, tc.spellingReserved(short))
}

// spellingReserved reports whether a declaration of the package owns the
// customary spelling of an instance: one declared under that name, or one
// the root declared under it and the compiler holds under an internal
// spelling (ast.GivenUpName), whose symbol in C is the one the name gives.
func (tc *TypeChecker) spellingReserved(short string) bool {
	if _, reserved := tc.specializationReserved[short]; reserved {
		return true
	}
	_, reserved := tc.specializationReserved[ast.GivenUpName(short)]
	return reserved
}

func (tc *TypeChecker) registerSpecialization(name string, inst Instantiation) {
	if tc.specializationNames == nil {
		tc.specializationNames = make(map[string]Instantiation)
	}
	if strings.HasPrefix(name, modules.SpecializationPrefix) {
		inst.symbol = name
	}
	tc.specializationNames[name] = inst
}

// AdoptSpecializationNames copies only the assignment of symbols to
// tuples. The optimizer's validator independently checks their declarations
// and bodies, even when rewritten syntax visits applications in a new order.
func (tc *TypeChecker) AdoptSpecializationNames(from *TypeChecker) {
	tc.specializationNames = maps.Clone(from.specializationNames)
}

// ConstIntType is a compile-time integer used as a type argument — a const
// parameter (Ring[u8, 16] — docs/spec/20-types.md). It is not a value type:
// it exists only inside generic applications.
//
// It is the number the program wrote. A literal of 2^63 and above has no
// signed 64-bit value, and ast.IntegerLiteral says so (Wide: Value holds
// the unsigned magnitude's bit pattern). The constant keeps that mark.
// Without it 18446744073709551615 was -1 from here on: a signed kind took
// it, `u64` refused it in words about -1, and the instance was named with
// a minus sign, which stopped the C compiler (value_arguments.go).
type ConstIntType struct {
	Value int64
	// Wide marks a constant above the signed 64-bit range (2^63 ..
	// 2^64-1): Value then holds the unsigned magnitude's bit pattern, as
	// in ast.IntegerLiteral.
	Wide bool
}

// String spells the constant as the number it is, in decimal: the atom of
// an instance's name and the number a diagnostic names.
func (t *ConstIntType) String() string {
	if t.Wide {
		return strconv.FormatUint(uint64(t.Value), 10)
	}
	return strconv.FormatInt(t.Value, 10)
}

func (t *ConstIntType) Equals(other Type) bool {
	if otherConst, ok := other.(*ConstIntType); ok {
		return t.Value == otherConst.Value && t.Wide == otherConst.Wide
	}
	return false
}

// Literal is the constant as the literal a program writes for it: what an
// instance holds where its declaration names the parameter.
func (t *ConstIntType) Literal() *ast.IntegerLiteral {
	return &ast.IntegerLiteral{Token: token.Token{TokenKind: token.INT, Literal: t.String()}, Value: t.Value, Wide: t.Wide}
}

// SubstituteTypeAST rewrites type-parameter identifiers inside a type
// expression with the argument spellings — the one substitution both the
// checker's record instantiation and the backend's monomorphization use.
// Unsupported shapes report false (fail closed).
func SubstituteTypeAST(expr ast.Expression, bindings map[string]ast.Expression) (ast.Expression, bool) {
	switch t := expr.(type) {
	case nil:
		return nil, true
	case *ast.Identifier:
		if replacement, isParam := bindings[t.Value]; isParam {
			return replacement, true
		}
		return t, true
	case *ast.IndexExpression:
		left, okLeft := SubstituteTypeAST(t.Left, bindings)
		index, okIndex := SubstituteTypeAST(t.Index, bindings)
		if !okLeft || !okIndex {
			return nil, false
		}
		return &ast.IndexExpression{Token: t.Token, Left: left, Index: index, Dot: t.Dot, Align: t.Align, TypeForm: t.TypeForm, Read: t.Read}, true
	case *ast.FunctionTypeExpression:
		out := &ast.FunctionTypeExpression{Token: t.Token, Effects: t.Effects, EffectsDeclared: t.EffectsDeclared}
		for _, parameter := range t.Parameters {
			substituted, ok := SubstituteTypeAST(parameter, bindings)
			if !ok {
				return nil, false
			}
			out.Parameters = append(out.Parameters, substituted)
		}
		result, ok := SubstituteTypeAST(t.Return, bindings)
		if !ok {
			return nil, false
		}
		out.Return = result
		return out, true
	case *ast.IntegerLiteral:
		return t, true
	case *ast.InfixExpression:
		// Const arithmetic in a length position ([M*K]T, [N+1]T): once both
		// operands are literals the length folds to one, so an instantiation
		// never carries a symbolic extent (docs/spec/20-types.md section
		// 11.0). A fold that is not a valid length fails closed.
		left, okLeft := SubstituteTypeAST(t.Left, bindings)
		right, okRight := SubstituteTypeAST(t.Right, bindings)
		if !okLeft || !okRight {
			return nil, false
		}
		leftLit, leftIsLit := left.(*ast.IntegerLiteral)
		rightLit, rightIsLit := right.(*ast.IntegerLiteral)
		if leftIsLit && rightIsLit {
			value, ok := foldConstLength(t.Operator, leftLit.Value, rightLit.Value)
			if !ok {
				return nil, false
			}
			return &ast.IntegerLiteral{Token: token.Token{TokenKind: token.INT, Literal: strconv.FormatInt(value, 10), Line: t.Token.Line, Column: t.Token.Column}, Value: value}, true
		}
		return &ast.InfixExpression{Token: t.Token, Left: left, Operator: t.Operator, Right: right}, true
	}
	return nil, false
}

// foldConstLength evaluates one arithmetic step of a const length. The
// result must be a representable non-negative length: division by zero,
// a negative result, and overflow past the u32 range all fail.
func foldConstLength(operator string, left, right int64) (int64, bool) {
	const maxLength = int64(^uint32(0))
	var value int64
	switch operator {
	case "+":
		value = left + right
	case "-":
		value = left - right
	case "*":
		if left != 0 && right != 0 && (left > maxLength/right || right > maxLength/left) {
			return 0, false
		}
		value = left * right
	case "/":
		if right == 0 {
			return 0, false
		}
		value = left / right
	case "%":
		if right == 0 {
			return 0, false
		}
		value = left % right
	default:
		return 0, false
	}
	if value < 0 || value > maxLength {
		return 0, false
	}
	return value, true
}

// ArgumentSpelling renders a concrete type argument back to type-expression
// syntax, for substitution into templates.
func ArgumentSpelling(arg Type) (ast.Expression, bool) {
	return spellArgument(arg, nil)
}

// argumentSpelling is ArgumentSpelling for a substitution this checker
// resolves again (parseTypeExpression on the specialized declaration): an
// instance of a record template is spelled as its application, Box[u8], not
// as its symbol. The template and its ordered arguments identify an
// instance, and a nested type argument retains its full type application
// through substitution (docs/spec/20-types.md §11.2). The symbol is a
// linker name, not a source name: an identifier spelled Box_u8 resolves
// through the ordinary name lookup to a different type that prints alike.
func (tc *TypeChecker) argumentSpelling(arg Type) (ast.Expression, bool) {
	return spellArgument(arg, tc.recordInstantiationArgs)
}

// spellArgument renders arg as type syntax. instances maps the symbol of
// each record instance to its template and arguments; without it a record
// instance is spelled by its symbol, which is what a backend reads.
func spellArgument(arg Type, instances map[string]RecordInstantiation) (ast.Expression, bool) {
	// Specialization still needs the type's structure. Flattening a nested
	// application to its linker name loses its arguments on the next check.
	application := func(name string, args []Type) (ast.Expression, bool) {
		var expr ast.Expression = &ast.Identifier{Value: name}
		for _, inner := range args {
			spelling, ok := spellArgument(inner, instances)
			if !ok {
				return nil, false
			}
			expr = &ast.IndexExpression{TypeForm: ast.IndexGenericType, Left: expr, Index: spelling}
		}
		return expr, true
	}
	if generic, ok := arg.(*GenericType); ok {
		return application(generic.Name, generic.TypeArgs)
	}
	if record, ok := arg.(*RecordType); ok && record.Name != "" {
		if instance, isInstance := instances[record.Name]; isInstance {
			return application(instance.Template, instance.Args)
		}
	}
	if constInt, isConst := arg.(*ConstIntType); isConst {
		return constInt.Literal(), true
	}
	// An array, a view, a span and a function type are spelled as the
	// parser writes them, over the spellings of their components
	// (structural_atoms.go).
	component := func(inner Type) (ast.Expression, bool) { return spellArgument(inner, instances) }
	if spelled, structural, ok := spellStructuralArgument(arg, component); structural {
		return spelled, ok
	}
	atom, ok := typeAtom(arg)
	if !ok {
		return nil, false
	}
	return &ast.Identifier{Value: atom}, true
}

// typeAtom flattens a concrete type argument into a name atom. A type that
// has no name reports false: an array, a view, a span and a function type,
// which the argument of a generic type spells instead (typeArgumentAtom,
// structural_atoms.go), and an anonymous shape and an unresolved variable,
// which nothing names. An instantiation with such an argument is not
// recorded, and the backend then fails closed rather than guessing.
func typeAtom(argType Type) (string, bool) {
	switch t := argType.(type) {
	case *PrimitiveType:
		if t.Refinement != "" {
			return t.Refinement, true
		}
		return normalizePrimitiveName(t.Name), true
	case *BoolType:
		return "Bool", true
	case *StringType:
		return "string", true
	case *ADTType:
		return t.Name, true
	case *RecordType:
		if t.Name != "" {
			return t.Name, true
		}
	case *ConstIntType:
		return t.String(), true
	case *GenericType:
		inner := make([]string, 0, len(t.TypeArgs))
		for _, arg := range t.TypeArgs {
			atom, ok := typeAtom(arg)
			if !ok {
				return "", false
			}
			inner = append(inner, atom)
		}
		return Instantiation{ADT: t.Name, Args: inner}.MangledName(), true
	}
	return "", false
}

// recordADTInstantiation notes a concrete instantiation and returns its
// mangled name. Unknown ADTs, empty argument lists, and unmangleable
// arguments record nothing.
func (tc *TypeChecker) recordADTInstantiation(name string, args []Type) (string, bool) {
	return tc.adtInstantiationName(name, args, true)
}

// ADTInstantiationName resolves a checked generic type without registering
// new instances. Backends consume the same symbol chosen during checking.
func (tc *TypeChecker) ADTInstantiationName(name string, args []Type) (string, bool) {
	return tc.adtInstantiationName(name, args, false)
}

func (tc *TypeChecker) argumentAtom(arg Type, register bool) (string, bool) {
	if generic, ok := arg.(*GenericType); ok && len(generic.TypeArgs) != 0 {
		return tc.adtInstantiationName(generic.Name, generic.TypeArgs, register)
	}
	return typeAtom(arg)
}

func (tc *TypeChecker) adtInstantiationName(name string, args []Type, register bool) (string, bool) {
	if len(args) == 0 {
		return "", false
	}
	atoms := make([]string, 0, len(args))
	for _, arg := range args {
		atom, ok := tc.typeArgumentAtom(arg, register)
		if !ok {
			return "", false
		}
		atoms = append(atoms, atom)
	}
	inst := Instantiation{ADT: name, Args: atoms}
	symbol, cached := tc.specializationName(inst)
	if symbol == "" {
		return "", false
	}
	if tc.adtInstantiations[symbol] {
		if register {
			tc.noteIndexedInstance(name, symbol, args)
		}
		return symbol, true
	}
	if !register {
		return "", false
	}
	if !cached {
		tc.registerSpecialization(symbol, inst)
	}
	// An application that mentions a parameter of the declaration being
	// resolved (Box[T] in Wrap: Box[T]) has a name and is no instance:
	// nothing is emitted for it (typechecker/sum_instances.go).
	if tc.mentionsTemplateParameter(args...) {
		return symbol, true
	}
	if tc.adtInstantiations == nil {
		tc.adtInstantiations = make(map[string]bool)
	}
	tc.adtInstantiations[symbol] = true
	tc.noteIndexedInstance(name, symbol, args)
	tc.instantiateSumPayloads(inst, symbol, args)
	return symbol, true
}

// ADTApplicationName resolves parsed annotation syntax to the checked
// specialization, recursively retaining nested applications and aliases.
func (tc *TypeChecker) ADTApplicationName(expr ast.Expression) (string, bool) {
	name, args, ok := lenientFlattenApplication(expr)
	if !ok || len(args) == 0 {
		return "", false
	}
	atoms := make([]string, 0, len(args))
	for _, arg := range args {
		var atom string
		if literal, isConst := arg.(*ast.IntegerLiteral); isConst {
			atom = ValueArgumentAtom(literal)
		} else if atom, ok = tc.applicationArgumentAtom(arg); !ok {
			return "", false
		}
		atoms = append(atoms, atom)
	}
	symbol, cached := tc.specializationName(Instantiation{ADT: name, Args: atoms})
	return symbol, cached && tc.adtInstantiations[symbol]
}

// recordVariantResolution notes which instantiation a variant expression
// was checked against (called from checkVariantExpression with the
// expected-type context).
func (tc *TypeChecker) recordVariantResolution(expr *ast.VariantExpression, name string, args []Type) {
	if expr == nil {
		return
	}
	mangled, ok := tc.resolutionName(name, args)
	if !ok {
		return
	}
	if tc.variantResolutions == nil {
		tc.variantResolutions = make(map[tokenKey]string)
	}
	tc.variantResolutions[positionKey(expr.Token)] = mangled
}

// recordVariantDeclaration notes the sum type declaration a constructor was
// resolved to, whichever rule fixed it: the qualifier, the expected type, or
// the one sum type that has a variant of that name
// (docs/spec/30-adts-patterns.md section 2). recordVariantResolution names
// what a backend emits and so records nothing for an instantiation whose
// argument has no name (`Opt[[2]u8]`; typeAtom), nor for a shorthand
// resolved without an expected type. This record has the declaration of
// every constructor the checker accepted, for a realization that holds
// declarations and no instantiations (VariantNames).
func (tc *TypeChecker) recordVariantDeclaration(expr *ast.VariantExpression, declaration string) {
	if tc.variantDeclarations == nil {
		tc.variantDeclarations = make(map[tokenKey]string)
	}
	tc.variantDeclarations[positionKey(expr.Token)] = declaration
}

// positionKey identifies a node by source position, so resolutions survive
// the lowering pass's node reconstruction.
// tokenKey identifies a token by its position and spelling. It is a struct,
// not a formatted string: the checker records and the interpreter and
// backend look up a fact per expression token, and a string key would be
// one allocation per lookup.
type tokenKey struct {
	context string
	line    int
	column  int
	literal string
}

func positionKey(tok token.Token) tokenKey {
	return tokenKey{context: tok.SemanticContext, line: tok.Line, column: tok.Column, literal: tok.Literal}
}

// ExpressionTypeAt returns the type the checker recorded for the expression
// positioned at tok (ast.ExpressionToken), whatever node now carries that
// position.
func (tc *TypeChecker) ExpressionTypeAt(tok token.Token) (Type, bool) {
	typ, ok := tc.expressionTypes[positionKey(tok)]
	return typ, ok
}

// recordShiftWidth notes the operand width of one shift expression, so the
// backend emits the right checked helper without re-deriving types.
func (tc *TypeChecker) recordShiftWidth(expr *ast.InfixExpression, width int) {
	if tc.shiftWidths == nil {
		tc.shiftWidths = make(map[tokenKey]int)
	}
	tc.shiftWidths[positionKey(expr.Token)] = width
}

// ShiftWidth reports the recorded operand width of a shift expression.
func (tc *TypeChecker) ShiftWidth(tok token.Token) (int, bool) {
	width, ok := tc.shiftWidths[positionKey(tok)]
	return width, ok
}

// FixedWidthName resolves an integer type name to its fixed-width spelling:
// aliases and the platform-sized int/uint/ptr/uptr map onto u8..i64, and any
// other name yields "" (not a machine integer the backend can wrap).
func (tc *TypeChecker) FixedWidthName(name string) string {
	switch name {
	case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64":
		return name
	case "byte":
		return "u8"
	case "rune":
		return "u32"
	case "int":
		return fmt.Sprintf("i%d", tc.intSize)
	case "uint":
		return fmt.Sprintf("u%d", tc.intSize)
	case "ptr":
		return fmt.Sprintf("i%d", tc.ptrSize)
	case "uptr":
		return fmt.Sprintf("u%d", tc.ptrSize)
	}
	return ""
}

// recordArithmetic notes the fixed-width result type of one arithmetic
// expression, so the backend emits the total (two's-complement, never-UB)
// helper for that width instead of C's promoted operator. It returns the
// result type unchanged for the caller.
func (tc *TypeChecker) recordArithmetic(expr *ast.InfixExpression, result Type) Type {
	prim, ok := result.(*PrimitiveType)
	if !ok {
		return result
	}
	name := tc.FixedWidthName(prim.Name)
	if name == "" && IsFloatName(prim.Name) {
		// Floats are recorded too — not for a wrapping helper (the backend
		// keeps the plain C operator, docs/spec/20-types.md section 11.3.8)
		// but so untyped locals and the interpreter know the width.
		name = prim.Name
	}
	if name == "" {
		return result
	}
	if tc.arithmeticTypes == nil {
		tc.arithmeticTypes = make(map[tokenKey]string)
	}
	tc.arithmeticTypes[positionKey(expr.Token)] = name
	return result
}

// recordNegation notes the fixed-width type of one unary minus, so the
// backend emits the total negation helper for that width.
// recordNegation records the fixed-width type a prefix `-` or `^` wraps
// in: the operand's own (docs/spec/20-types.md section 11.1).
func (tc *TypeChecker) recordNegation(expr *ast.PrefixExpression, prim *PrimitiveType) Type {
	if name := tc.FixedWidthName(prim.Name); name != "" {
		if tc.arithmeticTypes == nil {
			tc.arithmeticTypes = make(map[tokenKey]string)
		}
		tc.arithmeticTypes[positionKey(expr.Token)] = name
	}
	return prim
}

// ArithmeticType reports the recorded fixed-width result type of an
// arithmetic expression.
func (tc *TypeChecker) ArithmeticType(tok token.Token) (string, bool) {
	name, ok := tc.arithmeticTypes[positionKey(tok)]
	return name, ok
}

// recordMatchResolution notes which instantiation a match scrutinee has.
func (tc *TypeChecker) recordMatchResolution(match *ast.MatchExpression, name string, args []Type) {
	if match == nil {
		return
	}
	mangled, ok := tc.resolutionName(name, args)
	if !ok {
		return
	}
	if tc.matchResolutions == nil {
		tc.matchResolutions = make(map[tokenKey]string)
	}
	tc.matchResolutions[positionKey(match.Token)] = mangled
}

// resolutionName names the concrete type a construct was checked against:
// the declared name for a plain ADT, the mangled instantiation (recorded
// for emission) for a generic application.
func (tc *TypeChecker) resolutionName(name string, args []Type) (string, bool) {
	if len(args) == 0 {
		return name, true
	}
	return tc.recordADTInstantiation(name, args)
}

// lenientFlattenApplication decodes F[A][B]... allowing integer-literal
// arguments (const parameters). The caller disambiguates against array
// syntax by consulting the template registry.
func lenientFlattenApplication(expr ast.Expression) (string, []ast.Expression, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value, nil, e.Value != ""
	case *ast.IndexExpression:
		name, args, ok := lenientFlattenApplication(e.Left)
		if !ok || e.Index == nil {
			return "", nil, false
		}
		if marker, isIdent := e.Index.(*ast.Identifier); isIdent && (marker.Value == "" || marker.Value == "*") {
			return "", nil, false
		}
		return name, append(args, e.Index), true
	default:
		return "", nil, false
	}
}

// resolveRecordTemplateApplication instantiates Ring[u8, 16]-style
// applications of declared record templates. Template knowledge is the
// disambiguator against array syntax ([16]u8 stays an array; a template
// name applied to its declared parameter count is an application).
func (tc *TypeChecker) resolveRecordTemplateApplication(expr ast.Expression) (Type, bool) {
	name, argExprs, ok := lenientFlattenApplication(expr)
	if !ok || len(argExprs) == 0 {
		return nil, false
	}
	template, isTemplate := tc.recordTemplates[name]
	if !isTemplate || len(template.TypeParams) != len(argExprs) {
		return nil, false
	}
	args := make([]Type, 0, len(argExprs))
	open := false
	for _, argExpr := range argExprs {
		arg := tc.parseTypeExpression(argExpr)
		if arg == nil {
			return nil, true
		}
		if _, isVar := arg.(*TypeVar); isVar {
			open = true
		}
		args = append(args, arg)
	}
	// In a payload of a sum type, an argument that is a parameter of the
	// sum spelled like a type in scope has no instance of its own here:
	// the declaration is refused, and resolved as it was
	// (sum_instances.go).
	tc.refuseRecordOfAmbiguousParameter(expr, name, args)
	// An argument the template stores in a field is the type of a value
	// (docs/spec/20-types.md section 3.2).
	admitted, restricted := tc.requireValueTypeArguments(expr, name, args)
	if !admitted {
		return nil, true
	}
	// The application may stand in a field of the instance it names.
	if reference := tc.recordInstanceReference(template, args); reference != nil {
		return reference, true
	}
	if instantiated := tc.instantiateApplication(template, args, restricted); instantiated != nil {
		return instantiated, true
	}
	if open {
		// An application over a generic function's own parameters
		// (Ring[T, N] in a template signature) instantiates per call, once
		// the arguments are known; nothing to report here.
		return nil, true
	}
	tc.addError(expr, "cannot instantiate %s with these arguments", name)
	return nil, true
}

// recordInstanceReference is what a record template applied to args means
// inside the instance it names: a field of that instance applies the
// template again, as in Node[T]: type = struct { next: Idx[Node[T]], val: T
// } or in kids: []Tree[T]. The field holds a reference to the instance by
// name, which is what a plain record's reference to itself is (Node: type =
// struct { kids: []Node }), and the instantiation ends there instead of
// starting again. A template whose fields name a larger instance of it
// each time has no instance to end at; it is reported, and the reference
// ends that as well (docs/spec/20-types.md section 11.2). A record that
// stores the reference by value has infinite size, which is reported for
// its declaration (checkRecursiveValueTypes). Any other application is
// nil here: it is the instance.
func (tc *TypeChecker) recordInstanceReference(template *ast.ADTType, args []Type) Type {
	if len(tc.recordsInstantiating) == 0 || template == nil || len(template.TypeParams) != len(args) {
		return nil
	}
	symbol, ok := tc.recordADTInstantiation(template.Name.Value, args)
	if !ok {
		return nil
	}
	if _, built := tc.recordInstantiationCache[symbol]; built {
		return nil
	}
	if tc.recordsInstantiating[symbol] || tc.hasNoLastInstance(template, "fields") {
		// The instance takes the name's place where the field is read
		// (forward_records.go).
		reference := &ADTType{Name: symbol}
		tc.noteInstanceReference(reference)
		return reference
	}
	return nil
}

// instantiateRecordTemplate builds the nominal record type for one
// template instantiation: field types with parameters substituted, the
// mangled name as identity, cached per instantiation. The backend emits
// the matching struct from the same substitution (codegen/mono.go over
// SubstituteTypeAST — one substitution authority).
func (tc *TypeChecker) instantiateRecordTemplate(template *ast.ADTType, args []Type) *RecordType {
	if template == nil || len(template.TypeParams) != len(args) {
		return nil
	}
	recordLit, isRecord := recordTemplateLiteral(template)
	if !isRecord {
		return nil
	}
	mangled, ok := tc.recordADTInstantiation(template.Name.Value, args)
	if !ok {
		return nil
	}
	if cached, hit := tc.recordInstantiationCache[mangled]; hit {
		return cached
	}
	// A field of this instance names it and it is not built yet: type
	// syntax holds a reference by name instead (recordInstanceReference).
	if tc.recordsInstantiating[mangled] {
		return nil
	}

	bindings := make(map[string]ast.Expression, len(args))
	for i, param := range template.TypeParams {
		if param == nil || param.Name == nil {
			return nil
		}
		spelling, okArg := tc.argumentSpelling(args[i])
		if !okArg {
			return nil
		}
		bindings[param.Name.Value] = spelling
	}

	// The fields are resolved with the instance marked as being built, so
	// a field that names it ends there (recordInstanceReference). The
	// arguments are known from here on: a reference by name mentions what
	// they mention.
	if !tc.enterInstance(template, "fields") {
		return nil
	}
	defer tc.leaveInstance(template)
	if tc.recordsInstantiating == nil {
		tc.recordsInstantiating = make(map[string]bool)
	}
	if tc.recordInstantiationArgs == nil {
		tc.recordInstantiationArgs = make(map[string]RecordInstantiation)
	}
	tc.recordsInstantiating[mangled] = true
	tc.recordInstantiationArgs[mangled] = RecordInstantiation{Template: template.Name.Value, Args: append([]Type(nil), args...)}
	built := false
	defer func() {
		delete(tc.recordsInstantiating, mangled)
		if !built {
			delete(tc.recordInstantiationArgs, mangled)
		}
	}()

	fields := make(map[string]Type, len(recordLit.FieldOrder))
	order := make([]string, 0, len(recordLit.FieldOrder))
	for _, field := range recordLit.FieldOrder {
		substituted, okSubst := SubstituteTypeAST(field.Value, bindings)
		if !okSubst {
			return nil
		}
		fieldType := tc.parseTypeExpression(substituted)
		if fieldType == nil {
			return nil
		}
		// A template's fields are checked with each instantiation, so
		// this is where a field type the template itself writes is seen
		// (docs/spec/20-types.md section 3.2).
		tc.requireFieldType(field.Value, fmt.Sprintf("record type %s field %s", template.Name.Value, field.Name), fieldType)
		fields[field.Name] = fieldType
		order = append(order, field.Name)
	}
	// Template instantiations inherit the template's representation
	// commitment: struct templates yield nominal structs (Idx[Thread]).
	instantiated := &RecordType{Name: mangled, Order: order, Fields: fields, Struct: recordLit.Token.TokenKind == token.STRUCT}
	if tc.recordInstantiationCache == nil {
		tc.recordInstantiationCache = make(map[string]*RecordType)
	}
	tc.recordInstantiationCache[mangled] = instantiated
	built = true
	// The instantiation's layout facts are the template's: the declared
	// struct(align: N) and per-field align carry to every instantiation
	// (docs/spec/40-records.md section 6a), which borrowAlignment reads.
	if tc.recordDecls == nil {
		tc.recordDecls = map[string]*ast.RecordLiteral{}
	}
	tc.recordDecls[mangled] = recordLit
	// An instantiation of a region record carries the template's regions:
	// its region parameters were erased before the state (or any other)
	// argument was applied, so Node_Realized borrows exactly as Node[R, S]
	// declares (docs/spec/112-protocols.md section 5a with 50-borrowing.md
	// section 8c; ml F7).
	if info := tc.regions(); info != nil {
		if rec, isRegionRecord := info.records[template.Name.Value]; isRegionRecord {
			info.records[mangled] = rec
		}
	}
	return instantiated
}

// recordTemplateLiteral extracts the record literal of a template decl.
func recordTemplateLiteral(template *ast.ADTType) (*ast.RecordLiteral, bool) {
	if len(template.Variants) != 1 || template.Variants[0].Literal == nil {
		return nil, false
	}
	recordLit, ok := template.Variants[0].Literal.(*ast.RecordLiteral)
	return recordLit, ok
}

// RecordTemplateInstantiations exposes which recorded instantiations are
// record templates (the backend routes them to struct emission).
func (tc *TypeChecker) RecordTemplate(name string) (*ast.ADTType, bool) {
	template, ok := tc.recordTemplates[name]
	return template, ok
}

// ADTInstantiations returns every recorded concrete instantiation, sorted
// by mangled name for deterministic emission.
func (tc *TypeChecker) ADTInstantiations() []Instantiation {
	names := make([]string, 0, len(tc.adtInstantiations))
	for name := range tc.adtInstantiations {
		names = append(names, name)
	}
	sort.Strings(names)
	instantiations := make([]Instantiation, 0, len(names))
	for _, name := range names {
		instantiations = append(instantiations, tc.specializationNames[name])
	}
	return instantiations
}

// VariantResolution reports the mangled instantiation a variant expression
// was checked against, when one was recorded.
func (tc *TypeChecker) VariantResolution(expr *ast.VariantExpression) (string, bool) {
	mangled, ok := tc.variantResolutions[positionKey(expr.Token)]
	return mangled, ok
}

// VariantNames returns the checked symbol and, for a generic instantiation,
// the declaration that an interpreter of the original syntax registers.
//
// A constructor the checker resolved without recording a symbol reports the
// declaration alone, with an empty symbol: the checker fixed its sum type
// all the same (recordVariantDeclaration), and the interpreter must not
// look the variant's name up among the sum types instead, where a second
// type with a variant of that name leaves it without an answer
// (docs/spec/30-adts-patterns.md sections 1a and 2).
func (tc *TypeChecker) VariantNames(expr *ast.VariantExpression) (symbol, declaration string, ok bool) {
	symbol, ok = tc.VariantResolution(expr)
	if _, generic := tc.adtInstantiations[symbol]; ok && generic {
		declaration = tc.specializationNames[symbol].ADT
	}
	if !ok {
		declaration, ok = tc.variantDeclarations[positionKey(expr.Token)]
	}
	return symbol, declaration, ok
}

// MatchResolution reports the mangled instantiation of a match scrutinee,
// when one was recorded.
func (tc *TypeChecker) MatchResolution(match *ast.MatchExpression) (string, bool) {
	mangled, ok := tc.matchResolutions[positionKey(match.Token)]
	return mangled, ok
}
