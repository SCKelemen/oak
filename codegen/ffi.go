package codegen

// C backend lowering for the foreign-interface libraries
// (docs/spec/92-ffi.md): extern binding prototypes and calls, c type
// spellings and conversions, and the arm64 instruction-function helpers.

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// cQualifiedTypeSpelling resolves a dotted c-library type name ("c.Int32")
// to its C spelling. Unknown members fail closed with a compile-breaking
// marker rather than guessing a spelling.
func cQualifiedTypeSpelling(name string) (string, bool) {
	if !strings.HasPrefix(name, "c.") {
		return "", false
	}
	spelling, known := typechecker.CTypeSpelling(strings.TrimPrefix(name, "c."))
	if !known {
		return "OAK_UNSUPPORTED_C_TYPE", true
	}
	return spelling, true
}

// libraryCallTarget destructures `library.member` invocation callees for
// the compiler-known libraries.
//
// Whether the name before the dot is a library's is not read off its
// spelling: a library's name steps aside for a binding of the program
// (docs/spec/92-ffi.md section 2), so `arm64.rev32(x)` may be a method of a
// local `arm64`, and the emitter has no scope to tell. The type checker
// had one, and marked the call it typed as the library's
// (ast.CallLibrary). A call without the mark is none, and is emitted as
// the method call or the call through a value that it is.
func libraryCallTarget(call *ast.InvocationExpression) (library, member string, ok bool) {
	if call.CheckedBinding != ast.CallLibrary {
		return "", "", false
	}
	access, isAccess := call.Function.(*ast.IndexExpression)
	if !isAccess {
		return "", "", false
	}
	base, isIdent := access.Left.(*ast.Identifier)
	if !isIdent || !typechecker.CompilerKnownLibrary(base.Value) {
		return "", "", false
	}
	memberIdent, isIdent := access.Index.(*ast.Identifier)
	if !isIdent {
		return "", "", false
	}
	return base.Value, memberIdent.Value, true
}

// libraryFormCall recognizes a call whose callee is a member of a
// compiler-known library with a bracketed argument: `c.own[T]`,
// `c.borrow[T]`, `c.borrow_mut[T]` (docs/spec/92-ffi.md sections 2.7 and
// 2.8) and `c.msg_send[(params) -> ret]` (section 2.12). The bracket holds
// a type, never a value, and the whole callee is the name of a form the
// emitter lowers at the call: it is recognized by its shape, not by a list
// of members, so a member that gains a bracket is one too. The shape is
// that of an element of a field as well, `c.own[i](x)` under a local `c`,
// so the call is one the type checker marked as the library's
// (ast.CallLibrary), like a call without a bracket (libraryCallTarget).
func libraryFormCall(call *ast.InvocationExpression) bool {
	if call.CheckedBinding != ast.CallLibrary {
		return false
	}
	index, isIndex := call.Function.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return false
	}
	access, isAccess := index.Left.(*ast.IndexExpression)
	if !isAccess {
		return false
	}
	base, isIdent := access.Left.(*ast.Identifier)
	if !isIdent || !typechecker.CompilerKnownLibrary(base.Value) {
		return false
	}
	_, isMember := access.Index.(*ast.Identifier)
	return isMember
}

// cConversionCall recognizes a conversion `c.T(x)` (docs/spec/92-ffi.md
// section 2.2): a cast to the C spelling of T, with nothing of its own to
// run. `c.String("literal")` is not one: it names an interned literal.
func cConversionCall(call *ast.InvocationExpression) bool {
	library, member, isLibrary := libraryCallTarget(call)
	if !isLibrary || library != "c" || member == "String" || len(call.Arguments) != 1 {
		return false
	}
	_, known := typechecker.CTypeSpelling(member)
	return known
}

// libraryValueCall recognizes a call of a library member that the emitter
// lowers where it stands and whose arguments are ordinary expressions: an
// instruction function of `arm64` or `simd`, `c.disown(b)`. The argument
// forms of an extern call take names and literals only and are not among
// them, and a conversion is held like a cast (cConversionCall).
func libraryValueCall(call *ast.InvocationExpression) bool {
	if _, _, isLibrary := libraryCallTarget(call); !isLibrary || cConversionCall(call) {
		return false
	}
	if _, ok := boundarySpanArgument(call); ok {
		return false
	}
	if _, ok := cStringArgument(call); ok {
		return false
	}
	if _, _, ok := argvArgument(call); ok {
		return false
	}
	if _, ok := outArgument(call); ok {
		return false
	}
	return true
}

// boundarySpanArgument recognizes `c.span_of(v)` / `c.span_mut_of(s)` in the
// argument list of an extern call (docs/spec/92-ffi.md section 2.5) and
// returns the view or span operand. The typechecker has already confirmed the
// callee is an extern binding and the operand a named view or span; a local
// `c` would have made this an ordinary call that never typechecks as a
// library access.
func boundarySpanArgument(arg ast.Expression) (operand ast.Expression, ok bool) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return nil, false
	}
	library, member, isLibrary := libraryCallTarget(call)
	if !isLibrary || library != "c" || (member != "span_of" && member != "span_mut_of") {
		return nil, false
	}
	return call.Arguments[0], true
}

// cStringArgument recognizes `c.cstr(v)` in the argument list of an extern
// call (docs/spec/92-ffi.md section 2.5.3) and returns the operand: a named
// []u8 view or a string literal, as the typechecker confirmed.
func cStringArgument(arg ast.Expression) (operand ast.Expression, ok bool) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return nil, false
	}
	library, member, isLibrary := libraryCallTarget(call)
	if !isLibrary || library != "c" || member != "cstr" {
		return nil, false
	}
	return call.Arguments[0], true
}

// argvArgument recognizes `c.argv_of(bytes, slots)` in the argument list of
// an extern call (docs/spec/92-ffi.md section 2.5.6) and returns both
// operands, as the typechecker confirmed them: a named []u8 view and a
// named [*]c.Ptr span.
func argvArgument(arg ast.Expression) (bytes, slots ast.Expression, ok bool) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 2 {
		return nil, nil, false
	}
	library, member, isLibrary := libraryCallTarget(call)
	if !isLibrary || library != "c" || member != "argv_of" {
		return nil, nil, false
	}
	return call.Arguments[0], call.Arguments[1], true
}

// outArgument recognizes `c.out(x)` in the argument list of an extern call
// (docs/spec/92-ffi.md section 2.5.7) and returns the local binding.
func outArgument(arg ast.Expression) (operand ast.Expression, ok bool) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return nil, false
	}
	library, member, isLibrary := libraryCallTarget(call)
	if !isLibrary || library != "c" || member != "out" {
		return nil, false
	}
	return call.Arguments[0], true
}

// emitArgvArgument lowers `c.argv_of(bytes, slots)` at its extern call site
// (docs/spec/92-ffi.md section 2.5.6): oak_argv_u8 walks the view, records
// each string's start in the slots, appends the trailing NULL, and returns
// the slots' base; it traps naming the source position when the view is not
// NUL-terminated or the slots are too few. No copy of the strings.
func (cg *CodeGenerator) emitArgvArgument(bytes, slots ast.Expression, arg ast.Expression, tc *typechecker.TypeChecker) {
	cg.emitViewType("u8")
	line := 0
	file := cg.sourceFile
	if call, isCall := arg.(*ast.InvocationExpression); isCall {
		file = cg.tokenSourceFile(call.Token)
		line = call.Token.Line
	}
	cg.output.WriteString("oak_argv_u8( ")
	cg.emitExpressionFragment(bytes, tc)
	cg.output.WriteString(", (void **)( ")
	cg.emitExpressionFragment(slots, tc)
	cg.output.WriteString(" ).base, (u64)( ")
	cg.emitExpressionFragment(slots, tc)
	cg.output.WriteString(fmt.Sprintf(" ).len, %s, %d )", sourceNameLiteral(file), line))
}

// emitOutArgument lowers `c.out(x)` at its extern call site (docs/spec/
// 92-ffi.md section 2.5.7): the address of the local, valid for the call.
func (cg *CodeGenerator) emitOutArgument(operand ast.Expression, tc *typechecker.TypeChecker) {
	cg.output.WriteString("(void *)&( ")
	cg.emitExpressionFragment(operand, tc)
	cg.output.WriteString(" )")
}

// emitForeignFunctionAt lowers `c.fn_at(p)` (docs/spec/92-ffi.md section
// 2.10): the pointer itself, after oak_fn_at has trapped on NULL naming the
// Oak source position. The binding it initializes is an opaque `void *`;
// the signature lives in the annotation and is applied at each call.
func (cg *CodeGenerator) emitForeignFunctionAt(call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	file := cg.tokenSourceFile(call.Token)
	cg.output.WriteString("oak_fn_at( (void *)( ")
	cg.emitExpressionFragment(call.Arguments[0], tc)
	cg.output.WriteString(fmt.Sprintf(" ), %s, %d )", sourceNameLiteral(file), call.Token.Line))
}

// emitForeignFunctionCallee lowers the callee of a call through a `c.Fn`
// binding (docs/spec/92-ffi.md section 2.10): the opaque pointer cast to
// the annotated signature, `((ret (*)(params))f)`, with every C spelling
// taken from the same table extern prototypes use, so the cast is exactly
// the prototype an extern binding of that signature would have declared.
func (cg *CodeGenerator) emitForeignFunctionCallee(signature *ast.FunctionTypeExpression, callee ast.Expression, tc *typechecker.TypeChecker) {
	returnType := "void"
	if signature.Return != nil {
		if ident, isIdent := signature.Return.(*ast.Identifier); !isIdent || ident.Value != "()" {
			returnType = cg.parseTypeExpression(signature.Return)
		}
	}
	params := make([]string, 0, len(signature.Parameters))
	for _, param := range signature.Parameters {
		params = append(params, cg.parseTypeExpression(param))
	}
	paramList := "void"
	if len(params) > 0 {
		paramList = strings.Join(params, ", ")
	}
	cg.output.WriteString(fmt.Sprintf("(( %s (*)( %s ) )( ", returnType, paramList))
	cg.emitExpressionFragment(callee, tc)
	cg.output.WriteString(" ))")
}

// emitMessageSendCallee lowers the callee of `c.msg_send[(params) -> ret]`
// (docs/spec/92-ffi.md section 2.12): objc_msgSend cast to the prototype
// `ret (*)(void *, void *, params)` — the receiver (`id`) and the selector
// (`SEL`) are opaque pointers, and the declared parameters are spelled from
// the same table extern prototypes use. On arm64 every message goes through
// this one entry point (no `_stret`/`_fpret` variants), which is why the
// form is arm64-only in this increment; the emitted `#error` guard says so.
func (cg *CodeGenerator) emitMessageSendCallee(signature *ast.FunctionTypeExpression) {
	returnType := "void"
	if signature.Return != nil {
		if ident, isIdent := signature.Return.(*ast.Identifier); !isIdent || ident.Value != "()" {
			returnType = cg.parseTypeExpression(signature.Return)
		}
	}
	params := []string{"void *", "void *"}
	for _, param := range signature.Parameters {
		params = append(params, cg.parseTypeExpression(param))
	}
	cg.output.WriteString(fmt.Sprintf("(( %s (*)( %s ) )( objc_msgSend ))", returnType, strings.Join(params, ", ")))
}

// emitCStringArgument lowers `c.cstr(v)` at its extern call site (docs/spec/
// 92-ffi.md section 2.5.3): a literal operand is the interned literal (the
// typechecker required its trailing NUL); a named view goes through
// oak_cstr_u8, which checks the trailing NUL at the call and traps naming
// the source position otherwise. No copy.
func (cg *CodeGenerator) emitCStringArgument(operand ast.Expression, arg ast.Expression, tc *typechecker.TypeChecker) {
	if literal, isLiteral := operand.(*ast.StringLiteral); isLiteral {
		idx, exists := cg.stringLiteralMap[literal.Value]
		if !exists {
			idx = len(cg.stringLiterals)
			cg.stringLiterals = append(cg.stringLiterals, literal.Value)
			cg.stringLiteralMap[literal.Value] = idx
		}
		cg.output.WriteString(fmt.Sprintf("((const char *)str_lit_%d)", idx))
		return
	}
	cg.emitViewType("u8")
	line := 0
	file := cg.sourceFile
	if call, isCall := arg.(*ast.InvocationExpression); isCall {
		file = cg.tokenSourceFile(call.Token)
		line = call.Token.Line
	}
	cg.output.WriteString("oak_cstr_u8( ")
	cg.emitExpressionFragment(operand, tc)
	cg.output.WriteString(fmt.Sprintf(", %s, %d )", sourceNameLiteral(file), line))
}

// emitLibraryCall lowers a compiler-known library call. The typechecker owns
// the arm64 signature catalog, so codegen queries arity rather than maintaining
// a second table. This supports both ordinary one-operand intrinsics and
// nullary architectural barriers without runtime dispatch.
func (cg *CodeGenerator) emitLibraryCall(call *ast.InvocationExpression, tc *typechecker.TypeChecker) bool {
	library, member, ok := libraryCallTarget(call)
	if !ok {
		return false
	}
	switch library {
	case "c":
		if member == "null" && len(call.Arguments) == 0 {
			// c.null(): the null pointer (docs/spec/92-ffi.md section 2.1).
			cg.output.WriteString("((void *)0)")
			return true
		}
		if member == "disown" && len(call.Arguments) == 1 {
			// c.disown(b): the buffer's pointer, for the runtime to free
			// (docs/spec/92-ffi.md section 2.8).
			cg.output.WriteString("((void *)( ")
			cg.emitExpressionFragment(call.Arguments[0], tc)
			cg.output.WriteString(" ).base)")
			return true
		}
		if member == "extern" || member == "span_of" || member == "span_mut_of" || member == "cstr" || member == "argv_of" || member == "out" || len(call.Arguments) != 1 {
			// Boundary spans are expanded at their extern call site
			// (emitExpressionFragment); anywhere else they are not
			// expressions and the typechecker has already rejected them.
			cg.output.WriteString("OAK_UNSUPPORTED_C_CALL")
			return true
		}
		if member == "String" {
			// c.String("literal"): the interned literal array ends in the
			// NUL emitStringLiterals writes after the literal's bytes
			// (docs/spec/92-ffi.md section 2.5.3).
			literal, isLiteral := call.Arguments[0].(*ast.StringLiteral)
			if !isLiteral {
				cg.output.WriteString("OAK_UNSUPPORTED_C_CALL")
				return true
			}
			idx, exists := cg.stringLiteralMap[literal.Value]
			if !exists {
				idx = len(cg.stringLiterals)
				cg.stringLiterals = append(cg.stringLiterals, literal.Value)
				cg.stringLiteralMap[literal.Value] = idx
			}
			cg.output.WriteString(fmt.Sprintf("((const char *)str_lit_%d)", idx))
			return true
		}
		spelling, known := typechecker.CTypeSpelling(member)
		if !known {
			cg.output.WriteString("OAK_UNSUPPORTED_C_TYPE")
			return true
		}
		cg.output.WriteString(fmt.Sprintf("((%s)( ", spelling))
		cg.emitExpressionFragment(call.Arguments[0], tc)
		cg.output.WriteString(" ))")
		return true
	case "arm64":
		_, validVector := arm64VectorIntrinsicSources[member]
		_, validScalarOrBarrier := arm64HelperSources[member]
		arity, knownSignature := typechecker.Arm64IntrinsicArity(member)
		if (!validScalarOrBarrier && !validVector) || !knownSignature || len(call.Arguments) != arity {
			cg.output.WriteString("OAK_UNSUPPORTED_ARM64_INTRINSIC")
			return true
		}
		cg.output.WriteString(fmt.Sprintf("oak_arm64_%s( ", member))
		for i, arg := range call.Arguments {
			cg.emitExpressionFragment(arg, tc)
			if i < len(call.Arguments)-1 {
				cg.output.WriteString(", ")
			}
		}
		cg.output.WriteString(" )")
		return true
	case "simd":
		if !simdKnownMember(member) {
			cg.output.WriteString("OAK_UNSUPPORTED_SIMD_OP")
			return true
		}
		helper := "oak_simd_" + member
		if cg.featureMode != "" && scalableMember(member) {
			// A realization's scalable helpers are the mode's copies
			// (docs/spec/93-simd.md section 6).
			helper += modeSuffix(cg.featureMode)
		}
		// A load or store the checker proved in range (typechecker/extents.go,
		// recordVectorAccessProof) takes the helper without the trap check.
		if op, _, _ := simdOpSplit(member); (op == "load" || op == "store") && tc != nil && tc.IndexProven(call.Token) {
			helper += "_proven"
		}
		cg.output.WriteString(helper + "( ")
		for i, arg := range call.Arguments {
			cg.emitExpressionFragment(arg, tc)
			if i < len(call.Arguments)-1 {
				cg.output.WriteString(", ")
			}
		}
		cg.output.WriteString(" )")
		return true
	}
	return false
}

// arm64IntrinsicWidths retains the original scalar-integer catalog for tests
// and documentation. Barrier membership is instead owned by the SemIR-backed
// typechecker catalog and arm64HelperSources below.
var arm64IntrinsicWidths = map[string]bool{
	"rev32": true, "rev64": true,
	"rbit32": true, "rbit64": true,
	"clz32": true, "clz64": true,
	"cnt32": true, "cnt64": true,
	"rorv32": true, "rorv64": true, "umulh": true,
}

// collectUsedIntrinsics scans the program for scalar arm64 instruction
// functions and closed machine operations. Presence in arm64HelperSources is
// the backend capability witness; the typechecker independently rejects
// unknown members.
func collectUsedIntrinsics(program *ast.Program) []string {
	used := map[string]bool{}
	scanCalls(program, func(library, member string) {
		if library == "arm64" && arm64HelperSources[member] != "" {
			used[member] = true
		}
	})
	names := make([]string, 0, len(used))
	for name := range used {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// scanCalls walks the program and reports every compiler-known library
// call target (library, member). The walk covers the same node kinds the
// emitter handles.
func scanCalls(program *ast.Program, visit func(library, member string)) {
	var scanExpr func(expr ast.Expression)
	var scanStmt func(stmt ast.Statement)

	scanExpr = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.InvocationExpression:
			if library, member, ok := libraryCallTarget(e); ok {
				visit(library, member)
			} else if _, isSend := typechecker.MessageSendCallee(e.Function); isSend {
				// c.msg_send[sig](...) (docs/spec/92-ffi.md section 2.12):
				// the callee carries a type in its bracket, so it is not a
				// plain library access; visited under its member name.
				visit("c", "msg_send")
			} else if ident, isBuiltin := builtinCallee(e); isBuiltin {
				// A builtin's call is visited with an empty library, so
				// helper collectors (conversions) can see it. A call of a
				// declaration of the program asks for no helper, whatever
				// it is spelled like.
				visit("", ident.Value)
			} else if !namedCallee(e) {
				scanExpr(e.Function)
			}
			for _, arg := range e.Arguments {
				scanExpr(arg)
			}
		case *ast.InfixExpression:
			scanExpr(e.Left)
			scanExpr(e.Right)
		case *ast.PrefixExpression:
			scanExpr(e.Right)
		case *ast.IndexExpression:
			scanExpr(e.Left)
			scanExpr(e.Index)
		case *ast.SliceExpression:
			scanExpr(e.Seq)
			scanExpr(e.Low)
			scanExpr(e.High)
		case *ast.MatchExpression:
			scanExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				scanExpr(arm.Body)
			}
		case *ast.BlockExpression:
			if e.Block != nil {
				for _, stmt := range e.Block.Statements {
					scanStmt(stmt)
				}
			}
		case *ast.VariantExpression:
			scanExpr(e.Payload)
		case *ast.ArrayLiteral:
			for _, element := range e.Elements {
				scanExpr(element)
			}
		case *ast.RecordLiteral:
			for _, field := range e.Fields {
				scanExpr(field)
			}
		case *ast.FunctionLiteral:
			if e.Body != nil {
				for _, stmt := range e.Body.Statements {
					scanStmt(stmt)
				}
			}
		}
	}

	scanStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			scanExpr(s.Expression)
		case *ast.VariableDeclaration:
			scanExpr(s.Value)
		case *ast.AssignmentStatement:
			scanExpr(s.Value)
		case *ast.IndexAssignmentStatement:
			scanExpr(s.Target)
			scanExpr(s.Value)
		case *ast.WhileStatement:
			scanExpr(s.Condition)
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					scanStmt(inner)
				}
			}
		case *ast.IfStatement:
			scanExpr(s.Condition)
			if s.Consequence != nil {
				scanStmt(s.Consequence)
			}
			if s.Alternative != nil {
				scanStmt(s.Alternative)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					scanStmt(inner)
				}
			}
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				scanStmt(inner)
			}
		case *ast.FunctionStatement:
			if s.ExternSymbol == "" && !templateOfBody(s) {
				scanExpr(s.Body)
			}
		}
	}

	for _, stmt := range program.Statements {
		scanStmt(stmt)
	}
}

// emitArgvHelper emits oak_argv_u8 when the program uses c.argv_of
// (docs/spec/92-ffi.md section 2.5.6), so programs without an argument
// vector keep their C output unchanged. The view holds the strings back to
// back, each NUL-terminated; every string's start goes into a slot and a
// NULL closes the vector. The view must end in NUL and the slots must
// number at least strings + 1; both are checked at the foreign call, naming
// the Oak source position before trapping, as an assertion does.
func (cg *CodeGenerator) emitArgvHelper(program *ast.Program) {
	used := false
	scanCalls(program, func(library, member string) {
		if library == "c" && member == "argv_of" {
			used = true
		}
	})
	if !used {
		return
	}
	viewTypeName := cg.emitViewType("u8")
	cg.write("/* c.argv_of: a NUL-terminated pointer vector over Oak strings, for one call */\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n#include <stdio.h>\n")
	cg.write("#define OAK_ARGV_FAIL(msg) do { fprintf(stderr, \"oak: c.argv_of %s at %s:%u\\n\", msg, file, (unsigned)line); __builtin_trap(); } while (0)\n")
	cg.write("#else\n#define OAK_ARGV_FAIL(msg) do { oak_report(\"c.argv_of \" msg, file, line); __builtin_trap(); } while (0)\n#endif\n")
	cg.write(fmt.Sprintf("static inline void *oak_argv_u8(%s v, void **slots, u64 nslots, const char *file, u32 line) {\n", viewTypeName))
	cg.write("  u64 count = 0;\n  u64 i;\n")
	cg.write("  if (v.len != 0u && v.base[v.len - 1u] != 0u) { OAK_ARGV_FAIL(\"strings are not NUL-terminated\"); }\n")
	cg.write("  for (i = 0; i < (u64)v.len; i++) { if (v.base[i] == 0u) { count++; } }\n")
	cg.write("  if (nslots < count + 1u) { OAK_ARGV_FAIL(\"has too few pointer slots\"); }\n")
	cg.write("  count = 0;\n  for (i = 0; i < (u64)v.len; i++) {\n")
	cg.write("    if (i == 0u || v.base[i - 1u] == 0u) { slots[count++] = (void *)(v.base + i); }\n  }\n")
	cg.write("  slots[count] = 0;\n  return (void *)slots;\n}\n#undef OAK_ARGV_FAIL\n\n")
}

// emitIntrinsicHelpers emits only helpers referenced by the program. Scalar
// instruction functions keep their portable semantics. Architectural barriers
// and translation maintenance deliberately have no portable branch: compiling
// either for a non-AArch64 target is a hard error rather than a semantic lie.
func (cg *CodeGenerator) emitIntrinsicHelpers(program *ast.Program) {
	used := collectUsedIntrinsics(program)
	if len(used) == 0 {
		return
	}
	header := "/* arm64 instruction functions */\n"
	for _, name := range used {
		_, barrier := semir.LookupArm64Barrier(name)
		_, tlbi := semir.LookupArm64TLBI(name)
		if barrier || tlbi {
			header = "/* arm64 instruction functions and machine operations */\n"
			break
		}
	}
	cg.write(header)
	for _, name := range used {
		cg.writeRaw(arm64HelperSources[name])
		cg.write("\n")
	}
}

// arm64HelperSources holds one helper per scalar instruction function or closed
// machine operation. Portable scalar branches supply total semantics where
// possible; barriers and translation maintenance fail closed off AArch64
// because the host evaluator/C backend cannot faithfully emulate them.
var arm64HelperSources = map[string]string{
	"rev32": `static inline u32 oak_arm64_rev32( u32 x ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__("rev %w0, %w1" : "=r"(x) : "r"(x));
  return x;
#else
  return __builtin_bswap32(x);
#endif
}
`,
	"rev64": `static inline u64 oak_arm64_rev64( u64 x ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__("rev %0, %1" : "=r"(x) : "r"(x));
  return x;
#else
  return __builtin_bswap64(x);
#endif
}
`,
	"rbit32": `static inline u32 oak_arm64_rbit32( u32 x ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__("rbit %w0, %w1" : "=r"(x) : "r"(x));
  return x;
#else
  x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u);
  x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u);
  x = ((x & 0x0F0F0F0Fu) << 4) | ((x >> 4) & 0x0F0F0F0Fu);
  return __builtin_bswap32(x);
#endif
}
`,
	"rbit64": `static inline u64 oak_arm64_rbit64( u64 x ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__("rbit %0, %1" : "=r"(x) : "r"(x));
  return x;
#else
  x = ((x & 0x5555555555555555u) << 1) | ((x >> 1) & 0x5555555555555555u);
  x = ((x & 0x3333333333333333u) << 2) | ((x >> 2) & 0x3333333333333333u);
  x = ((x & 0x0F0F0F0F0F0F0F0Fu) << 4) | ((x >> 4) & 0x0F0F0F0F0F0F0F0Fu);
  return __builtin_bswap64(x);
#endif
}
`,
	"clz32": `static inline u32 oak_arm64_clz32( u32 x ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  u32 r;
  __asm__("clz %w0, %w1" : "=r"(r) : "r"(x));
  return r;
#else
  return x == 0u ? 32u : (u32)__builtin_clz(x);
#endif
}
`,
	"clz64": `static inline u64 oak_arm64_clz64( u64 x ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  u64 r;
  __asm__("clz %0, %1" : "=r"(r) : "r"(x));
  return r;
#else
  return x == 0u ? 64u : (u64)__builtin_clzll(x);
#endif
}
`,
	// Population count: AArch64 has no scalar popcount; CNT counts per byte
	// lane of a vector register and ADDV sums the lanes. The instruction
	// form goes through the compiler's ctpop (which lowers to exactly
	// fmov, cnt, addv, fmov) rather than inline assembly, because a pinned
	// vector register would stop the loop vectorizer from widening the
	// count across lanes — the whole point of the instruction for a bitmap
	// scan. The portable form is the SWAR sequence, a genuinely different
	// witness. Total: the zero word counts 0.
	"cnt32": `static inline u32 oak_arm64_cnt32( u32 x ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  return (u32)__builtin_popcount(x);
#else
  x = x - ((x >> 1) & 0x55555555u);
  x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
  x = (x + (x >> 4)) & 0x0F0F0F0Fu;
  return (x * 0x01010101u) >> 24;
#endif
}
`,
	"cnt64": `static inline u64 oak_arm64_cnt64( u64 x ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  return (u64)__builtin_popcountll(x);
#else
  x = x - ((x >> 1) & 0x5555555555555555u);
  x = (x & 0x3333333333333333u) + ((x >> 2) & 0x3333333333333333u);
  x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0Fu;
  return (x * 0x0101010101010101u) >> 56;
#endif
}
`,
	// RORV takes its count modulo the width; the portable form masks both
	// shift counts so neither reaches the width.
	"rorv32": `static inline u32 oak_arm64_rorv32( u32 x, u32 n ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  u32 r;
  __asm__("ror %w0, %w1, %w2" : "=r"(r) : "r"(x), "r"(n));
  return r;
#else
  return (x >> (n & 31u)) | (x << ((32u - (n & 31u)) & 31u));
#endif
}
`,
	"rorv64": `static inline u64 oak_arm64_rorv64( u64 x, u64 n ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  u64 r;
  __asm__("ror %0, %1, %2" : "=r"(r) : "r"(x), "r"(n));
  return r;
#else
  return (x >> (n & 63u)) | (x << ((64u - (n & 63u)) & 63u));
#endif
}
`,
	// UMULH: the high word of the 128-bit unsigned product. The portable
	// form is the product by 32-bit halves, which needs no integer wider
	// than the operands.
	"umulh": `static inline u64 oak_arm64_umulh( u64 a, u64 b ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  u64 r;
  __asm__("umulh %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
#else
  u64 a_low = a & 0xFFFFFFFFu, a_high = a >> 32;
  u64 b_low = b & 0xFFFFFFFFu, b_high = b >> 32;
  u64 middle = a_high * b_low + ((a_low * b_low) >> 32);
  u64 cross = (middle & 0xFFFFFFFFu) + a_low * b_high;
  return a_high * b_high + (middle >> 32) + (cross >> 32);
#endif
}
`,
	"dmb_ishld": `static inline void oak_arm64_dmb_ishld( void ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__ volatile("dmb ishld" ::: "memory");
#else
#error "arm64.dmb_ishld requires an AArch64 target"
#endif
}
`,
	"dmb_ish": `static inline void oak_arm64_dmb_ish( void ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__ volatile("dmb ish" ::: "memory");
#else
#error "arm64.dmb_ish requires an AArch64 target"
#endif
}
`,
	"dmb_sy": `static inline void oak_arm64_dmb_sy( void ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__ volatile("dmb sy" ::: "memory");
#else
#error "arm64.dmb_sy requires an AArch64 target"
#endif
}
`,
	"dsb_ish": `static inline void oak_arm64_dsb_ish( void ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__ volatile("dsb ish" ::: "memory");
#else
#error "arm64.dsb_ish requires an AArch64 target"
#endif
}
`,
	"dsb_sy": `static inline void oak_arm64_dsb_sy( void ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__ volatile("dsb sy" ::: "memory");
#else
#error "arm64.dsb_sy requires an AArch64 target"
#endif
}
`,
	"isb": `static inline void oak_arm64_isb( void ) {
#if defined(__aarch64__) && !defined(OAK_PORTABLE_INTRINSICS)
  __asm__ volatile("isb" ::: "memory");
#else
#error "arm64.isb requires an AArch64 target"
#endif
}
`,
}

// These functions are defined in the generated translation unit. Call their
// C definitions directly, including when the program imports foreign headers.
var hostBoundaryShims = map[string]bool{
	"oak_host_write_call":             true,
	"oak_host_read_call":              true,
	"oak_host_arg_count":              true,
	"oak_host_arg_copy":               true,
	"oak_host_env_copy":               true,
	"oak_host_entropy_call":           true,
	"oak_host_pages_map_call":         true,
	"oak_host_pages_unmap_call":       true,
	"oak_host_pages_ok":               true,
	"oak_time_native_realtime_nanos":  true,
	"oak_time_native_monotonic_nanos": true,
}

// externLabelPrelude precedes the first extern declaration of a unit. The
// macro spells a foreign symbol as the assembler knows it: the target's
// user-label prefix ("_" on Mach-O, nothing on ELF and Wasm), then the
// name. The symbol is written as a token and stringified after macro
// replacement, so an object-like macro of its name applies to it as it did
// when the binding was declared under the symbol: a C host that compiles
// the unit with -Dread=oak_solver_read gives every binding of `read` its
// own function (tools/solver-wasi/build.sh). A function-like macro of the
// name, a header's `putchar(c)`, does not apply: the token is not followed
// by a parenthesis. The macro has its own name, beside the asm units'
// OAK_ASM_SYMBOL (which stringifies its token as written) and the labels
// of addressed globals and of the host boundary. A C compiler without
// assembler labels has no way to keep the two declarations apart and stops
// here.
const externLabelPrelude = `/* extern bindings (docs/spec/92-ffi.md section 2.3): each is declared under
   Oak's own identifier and bound to its foreign symbol by an assembler
   label, so what a header declares under the symbol's name stands beside it */
#ifndef __USER_LABEL_PREFIX__
#error "extern bindings (c.extern) need assembler labels: build the emitted C with GCC or Clang"
#endif
#define OAK_EXTERN_LABEL__(x) #x
#define OAK_EXTERN_LABEL_(x) OAK_EXTERN_LABEL__(x)
#define OAK_EXTERN_LABEL(symbol) OAK_EXTERN_LABEL_(__USER_LABEL_PREFIX__) OAK_EXTERN_LABEL_(symbol)
`

// emitExternPrototype emits the foreign declaration an extern binding
// asserts (docs/spec/92-ffi.md section 2.3): the binding's own signature
// under an identifier of Oak's (externCallee), bound to the symbol by an
// assembler label. The C library's headers are in scope in a hosted unit
// (<stdio.h> always; <stdlib.h>, <string.h>, <unistd.h> and <math.h> where
// the program reaches the host boundary or uses floats; a target
// constant's header), and the C compiler knows the standard library's
// functions by name. A second declaration of `printf`, `puts` or `strlen`
// under its own name is checked against all of that: a conflict where the
// two spell a type differently, a macro expansion where a header defines
// the name as a function-like macro. Under Oak's identifier the
// declaration meets none of it, and the label still binds the call to the
// one symbol.
// The identifier is the binding's, not the symbol's, so two bindings of one
// symbol are two declarations that never meet each other either.
//
// A variadic C function bound by its fixed parameters
// (typechecker.ExternDeclaredVariadic) is declared with `...` under a
// second identifier (externVariadicDeclaration), and the binding's own
// identifier is a wrapper of the binding's type that makes the variadic
// call with no variable argument: the binding keeps one C type wherever it
// is named, as a callee or as a function value.
//
// The symbol is re-validated against the C identifier grammar before
// emission (defense in depth behind OAK-F0102): an invalid symbol fails
// closed as a compile-breaking marker, never as interpolated C. So does a
// binding of a variadic function the checker should have refused
// (OAK-F0117).
func (cg *CodeGenerator) emitExternPrototype(fn *ast.FunctionStatement) {
	symbol := fn.ExternSymbol
	if !typechecker.ValidCSymbol(symbol) {
		cg.write("OAK_INVALID_EXTERN_SYMBOL;\n")
		return
	}
	if hostBoundaryShims[symbol] {
		return
	}
	variadic := typechecker.ExternDeclaredVariadic(fn)
	if _, _, isVariadic := typechecker.VariadicCFunction(symbol); isVariadic && !variadic {
		cg.write("OAK_UNCALLABLE_VARIADIC_EXTERN;\n")
		return
	}
	if !cg.externLabelEmitted {
		cg.write(externLabelPrelude)
		cg.externLabelEmitted = true
	}
	returnType := "void"
	if fn.ReturnType != nil {
		if _, returnsBuffer := bufferElementSyntax(fn.ReturnType); !returnsBuffer {
			returnType = cg.parseTypeExpression(fn.ReturnType)
		}
		// A custody transition returns its buffer argument re-typed; the
		// foreign function itself returns nothing (section 2.8.5).
	}
	var parameters, arguments []string
	for _, param := range fn.Parameters {
		name := cg.cVariable(param.Name.Value)
		if element, isBuffer := bufferElementSyntax(param.Type); isBuffer {
			// The buffer crosses as pointer and element count.
			parameters = append(parameters, fmt.Sprintf("%s *%s", cg.parseTypeExpression(element), name), fmt.Sprintf("size_t %s_len", name))
			arguments = append(arguments, name, name+"_len")
			continue
		}
		parameters = append(parameters, fmt.Sprintf("%s %s", cg.parseTypeExpression(param.Type), name))
		arguments = append(arguments, name)
	}
	list := "void"
	if len(parameters) != 0 {
		list = strings.Join(parameters, ", ")
	}
	// A binding of a symbol the program itself exports names that export:
	// it takes the export's label, which holds the symbol as a string, so
	// the two meet under the symbol the program wrote. Any other binding
	// names a foreign symbol, after macro replacement (externLabelPrelude).
	label := fmt.Sprintf("OAK_EXTERN_LABEL(%s)", symbol)
	if cg.exportedSymbols[symbol] {
		cg.emitExportLabel()
		label = fmt.Sprintf("OAK_EXPORT_LABEL(%q)", symbol)
	}
	callee := cg.externCallee(fn)
	if !variadic {
		cg.write(fmt.Sprintf("extern %s %s( %s ) __asm__(%s);\n", returnType, callee, list, label))
		return
	}
	declared := cg.externVariadicDeclaration(fn)
	cg.write(fmt.Sprintf("extern %s %s( %s, ... ) __asm__(%s);\n", returnType, declared, list, label))
	result := "return "
	if returnType == "void" {
		result = ""
	}
	cg.write(fmt.Sprintf("static inline %s %s( %s ) { %s%s( %s ); }\n", returnType, callee, list, result, declared, strings.Join(arguments, ", ")))
}

// externCallee is the C identifier a call to an extern binding names, and a
// use of the binding as a function value: Oak's declaration of the foreign
// symbol (emitExternPrototype), or the symbol itself for a shim the unit
// defines. The identifier is the binding's own C name moved into the
// emitter's extern family (oak_extern_putchar for a binding `putchar`,
// oak_extern_c_open for `c_open`, oak_extern_net__port in a library
// package): one for each binding, since the C names of functions are
// distinct, and none a program, an export or another declaration can spell
// (emitterFamilies). The binding has passed ValidCSymbol at the sites that
// use this.
func (cg *CodeGenerator) externCallee(fn *ast.FunctionStatement) string {
	if hostBoundaryShims[fn.ExternSymbol] {
		return fn.ExternSymbol
	}
	return "oak_extern_" + strings.TrimPrefix(cg.cFunctionName(fn.Name.Value), "oak_")
}

// externVariadicDeclaration is the identifier under which a variadic C
// function is declared with its `...` for a binding of its fixed
// parameters. The second underscore keeps it apart from every binding's
// own identifier: no C name of a function begins with one after `oak_`
// (cSymbolAt escapes such a name).
func (cg *CodeGenerator) externVariadicDeclaration(fn *ast.FunctionStatement) string {
	return "oak_extern__" + strings.TrimPrefix(cg.cFunctionName(fn.Name.Value), "oak_")
}

// emitForeignHeaders emits the includes the program's target constants
// need (docs/spec/92-ffi.md section 2.11), before any other header so a
// feature-test macro can precede them: POSIX.1-2008 visibility, which
// strict -std=c99 builds on glibc would otherwise withhold from <time.h>
// and friends. Every header spelling passed ValidCHeader at check time and
// is re-validated here; an invalid one fails the C build closed instead of
// being emitted.
func (cg *CodeGenerator) emitForeignHeaders() {
	if len(cg.foreignHeaders) == 0 {
		return
	}
	cg.write("/* target constants (docs/spec/92-ffi.md section 2.11): the headers that\n   define them; Oak's extern declarations carry assembler labels, so these\n   headers' prototypes never conflict with them */\n")
	cg.write("#if !__STDC_HOSTED__ || defined(OAK_FREESTANDING)\n#error \"target constants (c.const) need the hosted C library headers\"\n#endif\n")
	cg.write("#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE) && !defined(_XOPEN_SOURCE) && !defined(_DEFAULT_SOURCE)\n#define _POSIX_C_SOURCE 200809L\n#endif\n")
	for _, header := range cg.foreignHeaders {
		if !typechecker.ValidCHeader(header) {
			cg.write("OAK_INVALID_TARGET_CONSTANT_HEADER;\n")
			continue
		}
		cg.write(fmt.Sprintf("#include %s\n", header))
	}
}

// bufferElementSyntax recognizes the type syntax Buffer[T] or Buffer[T, S]
// (docs/spec/92-ffi.md section 2.8) and returns the element type syntax.
func bufferElementSyntax(typ ast.Expression) (ast.Expression, bool) {
	index, ok := typ.(*ast.IndexExpression)
	if !ok {
		return nil, false
	}
	if base, ok := index.Left.(*ast.Identifier); ok && base.Value == "Buffer" {
		return index.Index, true
	}
	if inner, ok := index.Left.(*ast.IndexExpression); ok {
		if base, ok := inner.Left.(*ast.Identifier); ok && base.Value == "Buffer" {
			return inner.Index, true
		}
	}
	return nil, false
}

// custodyTransitionOperand returns the Buffer argument of a call to a
// custody transition extern (docs/spec/92-ffi.md section 2.8.5), or nil.
func (cg *CodeGenerator) custodyTransitionOperand(call *ast.InvocationExpression) ast.Expression {
	ident, ok := declaredCallee(call)
	if !ok {
		return nil
	}
	target := cg.programFunctions[ident.Value]
	if target == nil || target.ExternSymbol == "" || target.ReturnType == nil {
		return nil
	}
	if _, returnsBuffer := bufferElementSyntax(target.ReturnType); !returnsBuffer {
		return nil
	}
	for i, arg := range call.Arguments {
		if i < len(target.Parameters) {
			if _, isBuffer := bufferElementSyntax(target.Parameters[i].Type); isBuffer {
				return arg
			}
		}
	}
	return nil
}

// isExternCallee reports whether a call target names an extern binding.
func (cg *CodeGenerator) isExternCallee(call *ast.InvocationExpression) bool {
	ident, ok := declaredCallee(call)
	if !ok {
		return false
	}
	target := cg.programFunctions[ident.Value]
	return target != nil && target.ExternSymbol != ""
}

// emitForeignBorrow lowers an inbound buffer borrow (docs/spec/92-ffi.md
// section 2.7): `c.borrow[T](ptr, count)` is the view struct over the
// pointer and count, `c.borrow_mut[T](ptr, count)` the span struct. No copy,
// no allocation; every element access through the result goes through the
// bounds-checked helpers against the count the program supplied.
func (cg *CodeGenerator) emitForeignBorrow(member string, element ast.Expression, call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	if member == "borrow_string" {
		// c.borrow_string(p) (section 2.7.1): the u8 view over the bytes
		// before the terminator, whose offset oak_cstr_len reads at
		// runtime (a NULL pointer is the empty view). The view names the
		// pointer twice, as its base and under the scan, so the pointer
		// is the helper's parameter and the operand is written once: an
		// operand that is a call runs once, and base and length are of
		// the one string it returned.
		structName := cg.emitViewType("u8")
		cg.sliceHelpers["oak_borrow_string"] = fmt.Sprintf(`static inline %[1]s oak_borrow_string(const void *p) {
  %[1]s result = { (const u8 *)p, oak_cstr_len( p ) };
  return result;
}

`, structName)
		cg.output.WriteString("oak_borrow_string( ")
		cg.emitExpressionFragment(call.Arguments[0], tc)
		cg.output.WriteString(" )")
		return
	}
	elementC := cg.parseTypeExpression(element)
	if member == "borrow" {
		structName := cg.emitViewType(elementC)
		cg.output.WriteString(fmt.Sprintf("(%s){ (%s *)( ", structName, readOnlyElementType(elementC)))
	} else {
		// borrow_mut, and own: an owned buffer is the span struct too
		// (section 2.8), so its views and spans are one copy away.
		structName := cg.emitSpanType(elementC)
		cg.output.WriteString(fmt.Sprintf("(%s){ (%s *)( ", structName, elementC))
	}
	cg.emitExpressionFragment(call.Arguments[0], tc)
	cg.output.WriteString(" ), (u32)( ")
	cg.emitExpressionFragment(call.Arguments[1], tc)
	cg.output.WriteString(" ) }")
}
