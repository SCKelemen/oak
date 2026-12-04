package codegen

// Static globals (docs/spec/60-effects-allocation.md): top-level bindings
// lower to C file-scope statics with constant initializers — the same
// judgment the type checker enforces (typechecker/globals.go,
// OAK-T0501). Anything non-constant fails closed here; runtime
// initialization belongs at the top of main. Names follow the local
// convention (unmangled), which Oak's no-shadowing rule keeps unambiguous.

import (
	"fmt"
	"github.com/SCKelemen/oak/token"
	"math"
	"reflect"
	"strconv"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// emitGlobals emits every top-level declaration as a file-scope static.
// Atomic cells are emitted by emitAtomicGlobals and skipped here.
func (cg *CodeGenerator) emitGlobals(program *ast.Program, tc *typechecker.TypeChecker) {
	cg.globalTypes = make(map[string]localContainer)
	cg.mutatedGlobals = mutatedGlobals(program)
	cg.foldEnv = evaluator.NewConstantEnvironment(program, tc)
	cg.constantGlobals = make(map[string]bool)
	if cg.nativeGlobals == nil {
		cg.nativeGlobals = make(map[string]bool)
	}
	// Top-level inline assembly is opaque to the C optimizer. Retain each
	// table it actually reads, including tables with no remaining C uses.
	var inlineTables map[string]bool
	if !cg.nativeAsm && len(cg.asmFunctions) > 0 {
		inlineTables = asm.AddressedTables(cg.asmFunctions)
	}
	emitted := false
	labelMacro := false
	for _, stmt := range program.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil {
			continue
		}
		if decl.NativeAddressed {
			cg.nativeGlobals[decl.Name.Value] = true
		}
		inlineTable := inlineTables[decl.Name.Value]
		if !labelMacro && (decl.NativeAddressed || inlineTable) {
			// The assembler-label macro of an addressed global: the
			// target's user-label prefix (stringified after expansion)
			// before the quoted name. Its own name, beside the asm units'
			// OAK_ASM_SYMBOL (which stringifies a bare token) and the FFI
			// prelude's macros.
			cg.write("#define OAK_GLOBAL_LABEL__(x) #x\n#define OAK_GLOBAL_LABEL_(x) OAK_GLOBAL_LABEL__(x)\n#define OAK_GLOBAL_LABEL(name) OAK_GLOBAL_LABEL_(__USER_LABEL_PREFIX__) name\n")
			labelMacro = true
		}
		if decl.Type != nil {
			cg.globalTypes[decl.Name.Value] = cg.classifyContainer(decl.Type)
		}
		if decl.Type != nil {
			if _, atomic := atomicTypeC(decl.Type); atomic {
				continue
			}
		}
		if !emitted {
			cg.write("/* static globals: constant-initialized, zero otherwise */\n")
			emitted = true
		}
		cg.emitGlobal(decl, tc, inlineTable)
	}
	if emitted {
		cg.write("\n")
	}
	cg.emitMeasuredInit(tc)
}

// emitMeasuredInit emits the load-time initialization of the measured
// constants (docs/spec/60-effects-allocation.md section 10b): one weak
// hook, oak_measured_value(name, pinned), that the host may define —
// hosted builds define it over the environment (OAK_MEASURED_<NAME>, a
// decimal integer, absent meaning pinned) — and an initializer that asks
// it for each constant, checks the answer against the declared range, and
// stops the program with the constant's name otherwise: a knob outside its
// range never reaches the code proved for the range. Hosted builds run it
// as a constructor, so an executable sees the values before main and a
// dynamically loaded library at load; freestanding code calls
// oak_measured_init from its own startup.
func (cg *CodeGenerator) emitMeasuredInit(tc *typechecker.TypeChecker) {
	measured := tc.MeasuredConstants()
	if len(measured) == 0 {
		return
	}
	cg.write("/* measured constants (docs/spec/60-effects-allocation.md section 10b): the load-time hook and the range check */\n")
	cg.write("extern int64_t oak_measured_value(const char *name, int64_t pinned) __attribute__((weak));\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	cg.write("#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include <errno.h>\n")
	cg.write("int64_t oak_measured_value(const char *name, int64_t pinned) {\n")
	cg.write("  char key[128] = \"OAK_MEASURED_\";\n")
	cg.write("  if (strlen(name) + 13 >= sizeof key) { return pinned; }\n")
	cg.write("  strcat(key, name);\n")
	cg.write("  const char *text = getenv(key);\n")
	cg.write("  if (text == NULL || *text == 0) { return pinned; }\n")
	cg.write("  errno = 0;\n")
	cg.write("  char *end = NULL;\n")
	cg.write("  long long value = strtoll(text, &end, 10);\n")
	cg.write("  if (errno != 0 || end == text || *end != 0) { fprintf(stderr, \"oak: measured constant %s: %s is not an integer\\n\", name, text); abort(); }\n")
	cg.write("  return (int64_t)value;\n")
	cg.write("}\n")
	cg.write("static void oak_measured_out_of_range(const char *name, int64_t value, int64_t lo, int64_t hi) {\n")
	cg.write("  fprintf(stderr, \"oak: measured constant %s: %lld is outside %lld..%lld\\n\", name, (long long)value, (long long)lo, (long long)hi);\n")
	cg.write("  abort();\n")
	cg.write("}\n")
	cg.write("__attribute__((constructor)) static void oak_measured_init(void)\n")
	cg.write("#else\n")
	cg.write("static void oak_measured_out_of_range(const char *name, int64_t value, int64_t lo, int64_t hi) { (void)name; (void)value; (void)lo; (void)hi; __builtin_trap(); }\n")
	cg.write("void oak_measured_init(void)\n")
	cg.write("#endif\n")
	cg.write("{\n")
	cg.write("  if (&oak_measured_value == 0) { return; }\n")
	for _, m := range measured {
		name := cg.cVariable(m.Name)
		cg.write(fmt.Sprintf("  { int64_t v = oak_measured_value(%q, %dll); if (v < %dll || v > %dll) { oak_measured_out_of_range(%q, v, %dll, %dll); } %s = (%s)v; }\n",
			measuredHookName(m.Name), m.Pinned, m.Lo, m.Hi, measuredHookName(m.Name), m.Lo, m.Hi, name, cg.parseTypeExpression(&ast.Identifier{Value: m.Type})))
	}
	cg.write("}\n\n")
}

// measuredHookName is the name a measured constant is asked for by: its
// decoded Oak declaration name, so the environment variable is
// OAK_MEASURED_TILE_GROUPS even for an imported constant. Root names are
// already source spellings and must not be unescaped.
func measuredHookName(name string) string {
	if _, declared, ok := modules.Demangle(name); ok {
		return declared
	}
	return name
}

func (cg *CodeGenerator) emitGlobal(decl *ast.VariableDeclaration, tc *typechecker.TypeChecker, inlineTable bool) {
	name := cg.cVariable(decl.Name.Value)

	// A global of type `()` or of an anonymous record shape has no storage
	// to place, as a local of either has none (refuseBindingWithoutStorage).
	if cg.refuseBindingWithoutStorage(decl) {
		return
	}

	// Declarator. Owned arrays are wrapper-struct values (codegen/arrays.go),
	// so they take the ordinary type-then-name form.
	if decl.Type == nil {
		cg.write(fmt.Sprintf("OAK_GLOBAL_NEEDS_TYPE_ANNOTATION(%s);\n", name))
		cg.globalError(decl, "global %s needs a type annotation for static storage", decl.Name.Value)
		return
	}
	var declarator string
	switch typ := decl.Type.(type) {
	case *ast.FunctionTypeExpression:
		declarator = cg.cFunctionPointer(typ, name)
	case *ast.IndexExpression:
		// Generic instantiations (Ring[u8, 8]) use their concrete struct type.
		if mangled, ok := cg.genericAnnotationName(typ); ok {
			declarator = fmt.Sprintf("%s %s", cg.cTypeName(mangled), name)
		}
	}
	storage := "static "
	if declarator == "" {
		declarator = fmt.Sprintf("%s %s", cg.parseTypeExpression(decl.Type), name)
		if !decl.NativeAddressed && cg.isConstantGlobal(decl) {
			storage = "static const "
		}
	}
	if !decl.NativeAddressed {
		declarator = storage + declarator
	}
	if decl.NativeAddressed || inlineTable {
		declarator += fmt.Sprintf(" __asm__(OAK_GLOBAL_LABEL(\"%s\"))", cg.globalSymbol(decl.Name.Value))
	}
	if inlineTable {
		declarator += " __attribute__((used))"
	}

	// Declared placement (docs/spec/65-machine-memory.md): the linker
	// section; the parser admitted only a plain section spelling.
	if decl.Section != "" {
		declarator = fmt.Sprintf("__attribute__((section(\"%s\"))) __attribute__((used)) %s", decl.Section, declarator)
	}

	if constant, isTargetConstant := cg.targetConstants[decl.Name.Value]; isTargetConstant {
		// A target constant (docs/spec/92-ffi.md section 2.11): the C
		// identifier the header defines, resolved by the C compiler per
		// target; a constant expression there, never folded here. The
		// identifier passed ValidCSymbol at check time and is re-validated
		// before it reaches the generated source.
		if !typechecker.ValidCSymbol(constant.Identifier) {
			cg.write(fmt.Sprintf("OAK_INVALID_TARGET_CONSTANT(%s);\n", name))
			cg.globalError(decl, "target constant %s names an invalid C identifier", decl.Name.Value)
			return
		}
		// The binding's C name carries a prefix: the Oak name is usually
		// the C identifier itself (CLOCK_MONOTONIC), and on Darwin that is
		// a macro over an enumerator, so the bare name as a declarator
		// would be rewritten by the preprocessor. Reads use the same
		// prefixed name (targetConstantCName).
		cg.write(fmt.Sprintf("static const %s %s = %s;\n", cg.parseTypeExpression(decl.Type), targetConstantCName(decl.Name.Value), constant.Identifier))
		return
	}

	if decl.Value == nil {
		// Zero initialization: explicit for aggregates, zero for scalars.
		if info := cg.classifyContainer(decl.Type); info.kind == containerOwnedArray {
			cg.write(declarator + zeroArrayInitializer(cg.arrayDimensions(info)...) + ";\n")
		} else if _, isIndex := decl.Type.(*ast.IndexExpression); isIndex {
			cg.write(declarator + " = {0};\n")
		} else if cg.isAggregateType(decl.Type) {
			cg.write(declarator + " = {0};\n")
		} else {
			cg.write(declarator + " = 0;\n")
		}
		return
	}

	if !typechecker.IsConstantInitializerIn(decl.Value, cg.constantGlobals) {
		// Fail closed, as an Oak error rather than a C one (ml finding F19):
		// never a hidden global constructor. A compilation held to the
		// code generator refuses the binding before the emitter runs, for
		// `oak vet` as for a build (OAK-T0501,
		// compiler/static_initializers.go); this is the backstop, for a
		// tree that was checked without that.
		cg.write(fmt.Sprintf("OAK_GLOBAL_INITIALIZER_NOT_CONSTANT(%s);\n", name))
		cg.globalError(decl, "global %s has an initializer that is not a compile-time constant; static storage is initialized before any code runs (literals, arithmetic over literals, conversions of constants, record/array literals of constants); initialize runtime values at the top of main", decl.Name.Value)
		return
	}

	cg.write(declarator + " = ")
	if typeName, isIdent := decl.Type.(*ast.Identifier); isIdent {
		cg.foldTypeHint = typeName.Value
	}
	failures := len(cg.globalErrors)
	cg.foldGlobal = decl
	cg.emitFileScopeInitializer(cg.borrowedLiteralDeclaration(decl).Value, tc)
	cg.foldGlobal = nil
	cg.foldTypeHint = ""
	cg.output.WriteString(";\n")
	if len(cg.globalErrors) != failures {
		return
	}
	// A constant global is readable by the constant initializers after it:
	// bind its value in the fold environment. A measured constant is not
	// one: its value is the load's.
	if decl.Measured != nil {
		return
	}
	cg.constantGlobals[decl.Name.Value] = true
	if result := evaluator.Eval(decl, cg.foldEnv); result != nil {
		if e, isErr := result.(*object.Error); isErr {
			cg.globalError(decl, "global %s does not fold for later initializers: %s", decl.Name.Value, e.Message)
		}
	}
}

// globalSymbol is the assembler label of a natively addressed global: the
// function prefix, then a digit no Oak identifier can begin with, so it
// collides with no function's or method's mangled name.
func (cg *CodeGenerator) globalSymbol(name string) string {
	if cg.packageName != "" && cg.packageName != "main" {
		return fmt.Sprintf("oak_%s_0g_%s", cg.packageName, cIdent(name))
	}
	return "oak_0g_" + cIdent(name)
}

// SetNativeGlobals names the globals the native bodies address
// (asm.AddressedGlobals), for AsmSymbol before or without Generate — the
// companion object is encoded by a generator of its own.
func (cg *CodeGenerator) SetNativeGlobals(names map[string]bool) {
	if cg.nativeGlobals == nil {
		cg.nativeGlobals = make(map[string]bool)
	}
	for name := range names {
		cg.nativeGlobals[name] = true
	}
}

// AsmSymbol maps the name an asm unit or native body references — a
// function it calls, or a global it addresses — to the symbol the C side
// defines (docs/spec/94-assembler.md §9): the globals come from
// SetNativeGlobals or from Generate's pass over the declarations.
func (cg *CodeGenerator) AsmSymbol(name string) string {
	if cg.nativeGlobals[name] {
		return cg.globalSymbol(name)
	}
	return cg.cFunctionName(name)
}

// targetConstantCName is the C identifier of a target constant's static:
// prefixed, because the Oak name is typically the C macro's own name.
func targetConstantCName(name string) string {
	return "oak_const_" + cIdent(name)
}

// isAggregateType reports whether the annotation names a struct-like type
// (records, ADTs, strings) that zero-initializes with {0}.
func (cg *CodeGenerator) isAggregateType(typeExpr ast.Expression) bool {
	ident, isIdent := typeExpr.(*ast.Identifier)
	if !isIdent {
		return false
	}
	if ident.Value == "string" {
		return true
	}
	_, isADT := cg.adtTypes[ident.Value]
	return isADT
}

// emitFileScopeInitializer emits a constant initializer valid in static
// storage: designated initializers without compound-literal casts (strict
// C99 constness), string literals as address-constant field initializers.
func (cg *CodeGenerator) emitFileScopeInitializer(expr ast.Expression, tc *typechecker.TypeChecker) {
	switch e := expr.(type) {
	case *ast.StringLiteral:
		idx, exists := cg.stringLiteralMap[e.Value]
		if !exists {
			idx = len(cg.stringLiterals)
			cg.stringLiterals = append(cg.stringLiterals, e.Value)
			cg.stringLiteralMap[e.Value] = idx
		}
		cg.output.WriteString(fmt.Sprintf("{ .data = (u8*)str_lit_%d, .len = %d }", idx, len(e.Value)))
	case *ast.RecordLiteral:
		cg.output.WriteString("{ ")
		for i, field := range e.FieldOrder {
			if i > 0 {
				cg.output.WriteString(", ")
			}
			cg.output.WriteString(fmt.Sprintf(".%s = ", cIdent(field.Name)))
			cg.emitFileScopeInitializer(field.Value, tc)
		}
		cg.output.WriteString(" }")
	case *ast.ArrayLiteral:
		// A view or a span of a list literal: `TABLE: []u8 = [1, 2, 3]`,
		// and `TABLE := [1, 2, 3]`, whose literal the lowering types as the
		// view the checker made of it (docs/spec/90-backend.md section 6a).
		// The unnamed array is a compound literal, which has static storage
		// duration at file scope (C99 6.5.2.5), and the global holds its
		// address and its length. The brace form below is the wrapper struct
		// of an owned array: for a view it initialized the base pointer with
		// the first element, which the C compiler refuses. A literal without
		// elements keeps that form, whose empty braces zero the pointer.
		if e.Type != nil && len(e.Elements) > 0 {
			if info := cg.classifyContainer(e.Type); info.kind == containerView || info.kind == containerSpan {
				cg.output.WriteString(fmt.Sprintf("{ (%s[]){ ", info.element))
				for i, element := range e.Elements {
					if i > 0 {
						cg.output.WriteString(", ")
					}
					cg.emitFileScopeInitializer(element, tc)
				}
				cg.output.WriteString(fmt.Sprintf(" }, %d }", len(e.Elements)))
				return
			}
		}
		// The wrapper struct, then its array member (codegen/arrays.go).
		cg.output.WriteString("{ { ")
		for i, element := range e.Elements {
			if i > 0 {
				cg.output.WriteString(", ")
			}
			cg.emitFileScopeInitializer(element, tc)
		}
		cg.output.WriteString(" } }")
	default:
		if typechecker.ContainsFoldedConversion(expr) || cg.foldsIntegerArithmetic(expr, tc) {
			// A conversion of constants has no C constant-expression form;
			// fold it (docs/spec/60-effects-allocation.md section 10a).
			cg.emitFoldedConstant(expr, tc)
			return
		}
		// Scalar constant expressions share the ordinary fragment emitter,
		// in constant context so arithmetic stays a C constant expression.
		cg.emitConstantExpression(expr, tc)
	}
}

// foldsIntegerArithmetic reports a scalar initializer with an operator
// that C would evaluate in its own promoted int. Oak wraps each operator in
// its own width (docs/spec/20-types.md section 11.1), so
// `u64(u8(255) + u8(1))` is 0, while C's constant expression is 256, and
// `u16(65535) * u16(65535)` overflows a signed C constant. The interpreter's
// fold (emitFoldedConstant) evaluates the operators as Oak does, which is
// already how the native and wasm lanes read every constant global, so the
// lanes agree. It applies when the folded value's integer or Bool type is
// known: the checker's, or the declaration's own scalar annotation.
func (cg *CodeGenerator) foldsIntegerArithmetic(expr ast.Expression, tc *typechecker.TypeChecker) bool {
	if tc == nil || !containsFoldableOperator(expr) {
		return false
	}
	name, typed := tc.FoldedConstantType(expr)
	if !typed {
		name = cg.foldTypeHint
	}
	switch name {
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "byte", "rune", "Bool":
		return true
	}
	return false
}

// containsFoldableOperator reports an infix operator, or a prefix `-` or
// `^` over anything but a bare literal (a negative literal is already the
// constant it spells), anywhere in a scalar expression.
func containsFoldableOperator(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.InfixExpression:
		return true
	case *ast.PrefixExpression:
		if _, bare := e.Right.(*ast.IntegerLiteral); bare && e.Operator == "-" {
			return false
		}
		return e.Operator == "-" || e.Operator == "^" || containsFoldableOperator(e.Right)
	case *ast.InvocationExpression:
		for _, arg := range e.Arguments {
			if containsFoldableOperator(arg) {
				return true
			}
		}
	}
	return false
}

// globalError records a top-level initializer the backend cannot place in
// static storage, at the declaration: in its file, where the declaration's
// token names one, and with every name spelled as the program wrote it. A
// member of a package is declared here under its internal name, and the
// refusal said `global main_sgeo__next`, at a line of no file
// (docs/spec/15-diagnostics.md sections 4 and 10). The text is the
// generator's own, so the names in it are the compiler's to decode.
func (cg *CodeGenerator) globalError(decl *ast.VariableDeclaration, format string, args ...any) {
	position := ""
	if decl != nil && decl.Name != nil {
		position = fmt.Sprintf("%d:%d: ", decl.Name.Token.Line, decl.Name.Token.Column)
		if _, file := decl.Name.Token.Origin(); file != "" {
			position = file + ":" + position
		}
	}
	said := modules.DemangleText(ast.SourceSpelling(fmt.Sprintf(format, args...)))
	cg.globalErrors = append(cg.globalErrors,
		fmt.Errorf("error[%s]: %s%s", typechecker.CodeGlobalInitializerNotConstant, position, said))
}

// emitFoldedConstant evaluates a constant initializer that contains a named
// conversion or float constructor and emits the resulting scalar as a C
// literal of the initializer's type. The interpreter is the first witness of
// every conversion's bit-exact semantics (docs/spec/20-types.md section
// 11.3.4), and the differential tests hold it to the C helpers, so the
// folded constant is the value the program would compute at run time.
func (cg *CodeGenerator) emitFoldedConstant(expr ast.Expression, tc *typechecker.TypeChecker) {
	typeName, typed := tc.FoldedConstantType(expr)
	if !typed && cg.foldTypeHint != "" {
		// The declaration's own annotation, when the whole initializer is
		// the folded expression.
		typeName, typed = cg.foldTypeHint, true
	}
	env := cg.foldEnv
	if env == nil {
		env = object.NewEnvironment()
		env.SetCheckedTypes(tc)
	}
	value := evaluator.Eval(expr, env)
	fail := func(format string, args ...any) {
		cg.output.WriteString("OAK_GLOBAL_INITIALIZER_NOT_FOLDED")
		// At the global whose initializer is being emitted (emitGlobal).
		cg.globalError(cg.foldGlobal, format, args...)
	}
	switch v := value.(type) {
	case *object.Integer:
		if !typed {
			fail("global initializer %s: cannot name the folded constant's type", expr.String())
			return
		}
		if v.Value == math.MinInt64 {
			cg.output.WriteString(fmt.Sprintf("((%s)(-9223372036854775807LL - 1))", typeName))
			return
		}
		cg.output.WriteString(fmt.Sprintf("((%s)(%d))", typeName, v.Value))
	case *object.U128:
		// Both words are integer constant expressions at file scope.
		cg.output.WriteString(fmt.Sprintf("((((u128)%dULL) << 64) | %dULL)", v.Hi, v.Lo))
	case *object.Float:
		switch {
		case v.Bits == 8 || v.Bits == 16:
			cg.output.WriteString(fmt.Sprintf("((%s)0x%Xu)", v.Format, evaluator.StorageBits(v)))
		case typeName == "f32" || (v.Bits == 32 && !typed):
			cg.output.WriteString(cFloatConstant("f32", v.Value))
		default:
			cg.output.WriteString(cFloatConstant("f64", v.Value))
		}
	case *object.Boolean:
		if v.Value {
			cg.output.WriteString("oak_Bool_True")
		} else {
			cg.output.WriteString("oak_Bool_False")
		}
	case *object.Error:
		fail("global initializer %s does not fold: %s", expr.String(), v.Message)
	default:
		fail("global initializer %s folds to %s, which static storage cannot hold", expr.String(), value.Type())
	}
}

// foldLiteralOnly folds an operator over literal-only operands whose
// fixed-width integer type the checker recorded: the interpreter wraps it
// at that width, and the constant is spelled as a value of the type. It
// reports false, leaving the plain operator, for anything else, or when the
// fold traps (the checker rejects a literal division by zero first).
func (cg *CodeGenerator) foldLiteralOnly(expr *ast.InfixExpression, tc *typechecker.TypeChecker) (string, bool) {
	if tc == nil || !cg.literalOnly.Is(expr) {
		return "", false
	}
	width, known := tc.ArithmeticType(expr.Token)
	if !known {
		return "", false
	}
	switch width {
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64":
	default:
		return "", false
	}
	env := cg.foldEnv
	if env == nil {
		env = object.NewEnvironment()
		env.SetCheckedTypes(tc)
	}
	v, isInt := evaluator.Eval(expr, env).(*object.Integer)
	if !isInt {
		return "", false
	}
	if v.Value == math.MinInt64 {
		return fmt.Sprintf("((%s)(-9223372036854775807LL - 1))", width), true
	}
	if width == "u64" && v.Value < 0 {
		return fmt.Sprintf("((%s)(%dULL))", width, uint64(v.Value)), true
	}
	return fmt.Sprintf("((%s)(%d))", width, v.Value), true
}

// cFloatConstant spells a float as an exact C constant expression: a
// hexadecimal literal, or the builtin infinity and NaN, which clang and gcc
// accept in static initializers. An f32 arrives as the interpreter holds it
// (object.Float32FromBits). A NaN keeps its whole pattern: the builtin that
// matches its quiet bit, its payload as the builtin's argument, and its
// sign by negation, so a folded f32_bits_u32 of a signaling NaN is the
// constant the program would compute (docs/spec/20-types.md section 11.3.3).
func cFloatConstant(name string, value float64) string {
	suffix := ""
	bits := 64
	if name == "f32" {
		suffix = "f"
		bits = 32
	}
	switch {
	case math.IsNaN(value):
		pattern, fraction := math.Float64bits(value), uint(52)
		if bits == 32 {
			pattern, fraction = uint64(object.Float32Bits(value)), 23
		}
		builtin, quiet := "__builtin_nans", uint64(1)<<(fraction-1)
		if pattern&quiet != 0 {
			builtin = "__builtin_nan"
		}
		sign := ""
		if pattern>>(uint(bits)-1) != 0 {
			sign = "-"
		}
		return fmt.Sprintf("((%s)%s%s%s(\"0x%x\"))", name, sign, builtin, suffix, pattern&(quiet-1))
	case math.IsInf(value, 1):
		return fmt.Sprintf("((%s)__builtin_inf%s())", name, suffix)
	case math.IsInf(value, -1):
		return fmt.Sprintf("((%s)-__builtin_inf%s())", name, suffix)
	}
	if bits == 32 {
		value = float64(float32(value))
	}
	return fmt.Sprintf("((%s)%s%s)", name, strconv.FormatFloat(value, 'x', -1, bits), suffix)
}

// isConstantGlobal reports whether a typed scalar global with a constant
// initializer is never written, borrowed, or addressed anywhere in the
// program, so it may be emitted as a C constant.
func (cg *CodeGenerator) isConstantGlobal(decl *ast.VariableDeclaration) bool {
	if decl == nil || decl.Name == nil || decl.Value == nil || decl.Type == nil || cg.mutatedGlobals[decl.Name.Value] {
		return false
	}
	// A placed global (docs/spec/65-machine-memory.md) is storage the
	// machine sees in its section: it keeps its declared mutability, since
	// a constant in a writable section conflicts with the section's type.
	if decl.Section != "" {
		return false
	}
	typeName, isIdent := decl.Type.(*ast.Identifier)
	if !isIdent || !scalarGlobalTypes[typeName.Value] {
		return false
	}
	if _, isTargetConstant := cg.targetConstants[decl.Name.Value]; isTargetConstant {
		return false
	}
	if decl.Measured != nil {
		// A measured constant is written once, at load, by
		// oak_measured_init: a mutable static, never folded.
		return false
	}
	return typechecker.IsConstantInitializerIn(decl.Value, cg.constantGlobals)
}

// scalarGlobalTypes are the global types emitted as C constants when never
// written: the fixed-width integers, floats, and Bool.
var scalarGlobalTypes = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true, "i8": true, "i16": true, "i32": true, "i64": true,
	"f32": true, "f64": true, "Bool": true, "byte": true,
}

// MutatedGlobals is the set the constant-global rule excludes
// (docs/spec/90-backend.md §8a), for the native backend's own folding.
func MutatedGlobals(program *ast.Program) map[string]bool {
	return mutatedGlobals(program)
}

// mutatedGlobals names every top-level binding some statement assigns,
// index-assigns, or takes the address of (`&g`, the operand of span, view,
// and address_of): the globals that must stay mutable statics.
func mutatedGlobals(program *ast.Program) map[string]bool {
	return assignedOrAddressed(program, true)
}

// VariableGlobalValues identifies assignments and escaping addresses for the
// proof interpreter. A view borrows storage read-only and does not by itself
// make an otherwise immutable array's elements vary between invocations.
func VariableGlobalValues(program *ast.Program) map[string]bool {
	return assignedOrAddressed(program, false)
}

// A store or a borrow in a template declared inside a body is one of its
// instances, each a function of its own, and none of the program where
// nothing instantiates the template (templateOfBody): a binding that only
// such a declaration assigned was emitted as a variable, not folded by the
// native backend, and left a theorem that reads it open.
func assignedOrAddressed(program *ast.Program, includeReadOnlyViews bool) map[string]bool {
	mutated := map[string]bool{}
	if program == nil {
		return mutated
	}
	// The functions of the program are read whatever they declare: a tree
	// no checker has specialized still holds its templates there.
	ofProgram := make(map[*ast.FunctionStatement]bool, len(program.Statements))
	for _, statement := range program.Statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction {
			ofProgram[fn] = true
		}
	}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			switch node := v.Interface().(type) {
			case *ast.FunctionStatement:
				if !ofProgram[node] && templateOfBody(node) {
					return
				}
			case *ast.InvocationExpression:
				fn, direct := node.Function.(*ast.Identifier)
				if !includeReadOnlyViews && direct && fn.Value == "view" && len(node.Arguments) == 1 {
					if addr, ok := node.Arguments[0].(*ast.PrefixExpression); ok && addr.Operator == "&" {
						walk(reflect.ValueOf(addr.Right))
						return
					}
				}
			case *ast.AssignmentStatement:
				if node.Name != nil {
					mutated[node.Name.Value] = true
				}
			case *ast.IndexAssignmentStatement:
				if root, ok := pathRootIdentifier(node.Target); ok {
					mutated[root] = true
				}
			case *ast.PrefixExpression:
				if node.Operator == "&" {
					if root, ok := pathRootIdentifier(node.Right); ok {
						mutated[root] = true
					}
				}
			}
			walk(v.Elem())
		case reflect.Struct:
			if v.Type() == reflect.TypeOf(token.Token{}) {
				return
			}
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			for _, key := range v.MapKeys() {
				walk(v.MapIndex(key))
			}
		}
	}
	walk(reflect.ValueOf(program))
	return mutated
}

// pathRootIdentifier names the binding a field or element path starts at.
func pathRootIdentifier(expr ast.Expression) (string, bool) {
	for {
		switch e := expr.(type) {
		case *ast.Identifier:
			return e.Value, true
		case *ast.IndexExpression:
			expr = e.Left
		default:
			return "", false
		}
	}
}

// ConstantScalarGlobals names the program's top-level scalar bindings that
// are constants — never assigned, index-assigned, or addressed; not placed
// in a section; a fixed-width integer, float, or Bool; with a constant
// initializer (typechecker.IsConstantInitializerIn) — the bindings the C
// backend emits as `static const` (docs/spec/90-backend.md section 8a) and
// the native backend folds into immediates (docs/spec/94-assembler.md
// section 9, the OS pilot's N1).
func ConstantScalarGlobals(program *ast.Program) map[string]*ast.VariableDeclaration {
	mutated := mutatedGlobals(program)
	candidates := map[string]*ast.VariableDeclaration{}
	for _, stmt := range program.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil || decl.Value == nil || decl.Type == nil || decl.Section != "" || decl.Measured != nil || mutated[decl.Name.Value] {
			continue
		}
		if typeName, isIdent := decl.Type.(*ast.Identifier); !isIdent || !scalarGlobalTypes[typeName.Value] {
			continue
		}
		candidates[decl.Name.Value] = decl
	}
	// An initializer may name other constants; settle the set to a fixpoint.
	for {
		names := map[string]bool{}
		for name := range candidates {
			names[name] = true
		}
		dropped := false
		for name, decl := range candidates {
			if !typechecker.IsConstantInitializerIn(decl.Value, names) {
				delete(candidates, name)
				dropped = true
			}
		}
		if !dropped {
			return candidates
		}
	}
}
