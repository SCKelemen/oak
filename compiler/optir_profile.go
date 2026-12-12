package compiler

import (
	"reflect"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/token"
)

// optIRProfile selects source forms beyond the established OptIR subset. The
// zero value is that subset: the native candidate search and the public OptIR
// inspection API keep using it unchanged, so their candidates and reports do
// not move. Only a consumer whose backend reviewed and execution-tests every
// extended form requests one; today that is the direct core/wasm32 emitter
// (docs/spec/91-wasm.md section 2). Every extended form lowers to the closed
// OptIR vocabulary plus OpAssert, and anything else still refuses.
type optIRProfile struct {
	linearStorage bool
	utf8Validator string // resolved standard library function for the checked is_valid_utf8 builtin
	// constants are the folded values of top-level scalar bindings that no
	// statement writes and whose initializer is a compile-time constant
	// (docs/spec/90-backend.md section 8a). A read lowers to the constant.
	constants map[string]optIRConstant
	// tables contains immutable one-dimensional arrays of profile scalars.
	tables map[string][]optIRConstant
	// globals explains why an admitted top-level binding has no readable
	// value in this profile; a read refuses with that reason.
	globals map[string]string
	// statements admits bare, order and unsafe blocks, zero-initialized
	// typed locals, break inside a loop's statement contexts (lowered
	// through a carried flag), and the assert builtin.
	statements bool
	// integers admits prefix complement on unsigned integers and the
	// trunc/saturating/bits named conversions (docs/spec/20-types.md
	// section 11.1) as closed OptIR operations.
	integers bool
	// aggregates admits records and non-recursive sums of profile scalars,
	// flattened to scalar leaves (optir_aggregate.go), and matches over
	// sums and integers.
	aggregates bool
	// declared names every top-level function, so a builtin spelling such as
	// assert is never confused with a program function of that name.
	declared map[string]bool
}

// optIRConstant is one folded global: its canonical OptIR type and the
// canonical decimal spelling OpConstInt/OpConstBool carry.
type optIRConstant struct {
	typ      optir.Type
	spelling string
}

// emitPlain emits a synthetic operation with no checked type fact. Values the
// lowering introduces itself (zero initializers, break flags, guard tests)
// have no source expression whose checked proof could describe them.
func (lowerer *optIRLowerer) emitPlain(region *optir.Region, code string, typ optir.Type, name string, tok token.Token, operands []optir.ValueID, effects []optir.Effect, attributes []optir.Attribute) optir.Value {
	result := lowerer.ids.value(typ, name, optIRSource(tok))
	operation := &optir.Operation{
		Code:       code,
		Results:    []optir.Value{result},
		Operands:   append([]optir.ValueID(nil), operands...),
		Effects:    append([]optir.Effect(nil), effects...),
		Attributes: append([]optir.Attribute(nil), attributes...),
		Source:     optIRSource(tok),
	}
	region.Nodes = append(region.Nodes, optir.Node{Operation: operation})
	return result
}

func (lowerer *optIRLowerer) emitPlainBool(region *optir.Region, value bool, tok token.Token) optir.Value {
	return lowerer.emitPlain(region, optir.OpConstBool, optir.TypeBool, "boolean", tok, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.FormatBool(value)}})
}

func (lowerer *optIRLowerer) emitPlainUnit(region *optir.Region, tok token.Token) optir.Value {
	return lowerer.emitPlain(region, optir.OpConstUnit, optir.Type("()"), "unit", tok, nil, nil, nil)
}

// emitConstantGlobal reads a folded constant global. The checked type of the
// read must be exactly the folded type; nothing is converted here.
func (lowerer *optIRLowerer) emitConstantGlobal(region *optir.Region, identifier *ast.Identifier, constant optIRConstant, resultType optir.Type) (optir.Value, error) {
	if constant.typ != resultType {
		return optir.Value{}, refuseOptIR(identifier.Token, "constant global %s has type %s, its checked read is %s", identifier.Value, constant.typ, resultType)
	}
	code := optir.OpConstInt
	if constant.typ == optir.TypeBool {
		code = optir.OpConstBool
	}
	return lowerer.emit(region, code, resultType, identifier.Value, identifier.Token, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: constant.spelling}}), nil
}

// lowerProfileStatement lowers the statement forms only the extended profile
// admits. handled=false hands the statement to the established lowering.
func (lowerer *optIRLowerer) lowerProfileStatement(statement ast.Statement, region *optir.Region) (optir.Value, bool, bool, error) {
	if lowerer.profile.aggregates {
		if handled, err := lowerer.lowerAggregateStatement(statement, region); handled {
			return optir.Value{}, false, true, err
		}
	}
	switch current := statement.(type) {
	case *ast.BlockStatement:
		// A bare block is a scope whose bindings end with it; assignments
		// reach the declaring scope (docs/spec/10-syntax.md section 4c). An
		// `order` block only selects the checker's reduction rewrite
		// (docs/spec/55-parallelism.md section 4), which already happened.
		// The parser already moved its deferred statements to the end, where
		// they run (section 4b); a statement-position block has no value, so
		// its statements are lowered in order whatever DeferredFrom says.
		_, err := lowerer.lowerBlock(current, region, false, true)
		return optir.Value{}, false, true, err
	case *ast.UnsafeBlock:
		// `unsafe` does not change typing or evaluation; it marks a scope
		// where additional assumptions are admitted (docs/spec/10-syntax.md
		// section 10). Its operations still pass the ordinary lowering.
		if current.Body == nil {
			return optir.Value{}, false, true, refuseOptIR(current.Token, "unsafe block without a resolved body is outside the OptIR profile")
		}
		_, err := lowerer.lowerBlock(current.Body, region, false, true)
		return optir.Value{}, false, true, err
	case *ast.VariableDeclaration:
		if current.Name == nil || current.Value != nil {
			return optir.Value{}, false, false, nil
		}
		value, err := lowerer.zeroLocal(current, region)
		if err != nil {
			return optir.Value{}, false, true, err
		}
		lowerer.env[current.Name.Value] = value
		return optir.Value{}, false, true, nil
	case *ast.BreakStatement:
		// lowerStatements consumes every break of a statement context that
		// holds its loop's flag; any other position is a value context.
		return optir.Value{}, false, true, refuseOptIR(current.Token, "break outside a statement context of its loop body is outside the OptIR profile")
	case *ast.ExpressionStatement:
		if lowerer.breakFlag == "" || current.Discard {
			return optir.Value{}, false, false, nil
		}
		match, isMatch := current.Expression.(*ast.MatchExpression)
		if !isMatch || !optIRContainsBreak(match) {
			return optir.Value{}, false, false, nil
		}
		value, err := lowerer.lowerStatementMatch(match, region)
		return value, true, true, err
	}
	return optir.Value{}, false, false, nil
}

// zeroLocal is the initialized zero of an explicitly typed declaration
// without an initializer: numeric scalars start at zero and Bool at false
// (docs/spec/10-syntax.md section 2, "An explicitly typed declaration may
// omit its initializer"). This is not definite-assignment analysis; Oak has
// none. Other types refuse here, before any later use could observe them.
func (lowerer *optIRLowerer) zeroLocal(declaration *ast.VariableDeclaration, region *optir.Region) (optir.Value, error) {
	typeName, named := declaration.Type.(*ast.Identifier)
	if !named {
		spelling := "<none>"
		if declaration.Type != nil {
			spelling = declaration.Type.String()
		}
		return optir.Value{}, refuseOptIR(declaration.Token, "zero-initialized local %s of type %s is outside the scalar and flattened-aggregate OptIR subset", declaration.Name.Value, spelling)
	}
	if typeName.Value == "Bool" {
		value := lowerer.emitPlainBool(region, false, declaration.Token)
		value.Name = declaration.Name.Value
		return value, nil
	}
	if canonical := lowerer.tc.FixedWidthName(typeName.Value); canonical != "" {
		return lowerer.emitPlain(region, optir.OpConstInt, optir.Type(canonical), declaration.Name.Value, declaration.Token, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: "0"}}), nil
	}
	return optir.Value{}, refuseOptIR(declaration.Token, "zero-initialized local %s of type %s is outside the scalar OptIR subset", declaration.Name.Value, typeName.Value)
}

// lowerStatements is lowerBlock's statement sequence under the extended
// profile. Without a pending break flag it emits exactly what the
// established loop emits, except that a trailing discard is Unit (the
// checker's rule: `_ = e` is a statement, never the block's value).
func (lowerer *optIRLowerer) lowerStatements(statements []ast.Statement, region *optir.Region, wantResult bool, tok token.Token) (optir.Value, error) {
	var last optir.Value
	for index, statement := range statements {
		if breakStatement, isBreak := statement.(*ast.BreakStatement); isBreak && lowerer.breakFlag != "" {
			// break leaves the innermost loop (docs/spec/10-syntax.md
			// section 4); the parser already placed the pending deferred
			// statements before it (section 4b). Setting the carried flag
			// makes the loop condition false, and every statement the break
			// skips is guarded by the flag (lowerGuardedRest). Statements
			// after the break in its own block never run.
			lowerer.env[lowerer.breakFlag] = lowerer.emitPlainBool(region, true, breakStatement.Token)
			if wantResult {
				return lowerer.emitPlainUnit(region, breakStatement.Token), nil
			}
			return optir.Value{}, nil
		}
		value, produced, err := lowerer.lowerStatement(statement, region)
		if err != nil {
			return optir.Value{}, err
		}
		if wantResult && index == len(statements)-1 {
			expression, isExpression := statement.(*ast.ExpressionStatement)
			switch {
			case isExpression && !expression.Discard && produced:
				last = value
			case isExpression:
				last = lowerer.emitPlainUnit(region, statementToken(statement))
			default:
				last = lowerer.emitUnit(region, statementToken(statement))
			}
		}
		if lowerer.breakFlag != "" && index+1 < len(statements) && optIRContainsBreak(statement) {
			return lowerer.lowerGuardedRest(statements[index+1:], region, wantResult, tok)
		}
	}
	if wantResult && last.ID == 0 {
		last = lowerer.emitUnit(region, tok)
	}
	return last, nil
}

// lowerGuardedRest runs the statements after one that may have broken only
// while the loop's flag is still false: `s; rest` becomes
// `s; !flag ? { rest } | {}`. A block value can only be Unit here, because a
// skipped value would otherwise be observable.
func (lowerer *optIRLowerer) lowerGuardedRest(rest []ast.Statement, region *optir.Region, wantResult bool, tok token.Token) (optir.Value, error) {
	flag := lowerer.env[lowerer.breakFlag]
	pending := lowerer.emitPlain(region, optir.OpBoolNot, optir.TypeBool, "break.pending", tok, []optir.ValueID{flag.ID}, nil, nil)
	restLowerer, skipLowerer := lowerer.clone(), lowerer.clone()
	restRegion, skipRegion := optir.Region{}, optir.Region{}
	restValue, err := restLowerer.lowerStatements(rest, &restRegion, wantResult, tok)
	if err != nil {
		return optir.Value{}, err
	}
	if !wantResult {
		thenYield, elseYield, results, err := lowerer.mergeEnvironments(restLowerer, skipLowerer, tok)
		if err != nil {
			return optir.Value{}, err
		}
		restRegion.Yield, skipRegion.Yield = thenYield, elseYield
		region.Nodes = append(region.Nodes, optir.Node{If: &optir.If{Condition: pending.ID, Results: results, Then: restRegion, Else: skipRegion}})
		return optir.Value{}, nil
	}
	if restValue.Type != optir.Type("()") {
		return optir.Value{}, refuseOptIR(tok, "a value after a possible break is outside the OptIR profile")
	}
	skipValue := skipLowerer.emitPlainUnit(&skipRegion, tok)
	return lowerer.finishConditional(pending, restValue, skipValue, restLowerer, skipLowerer, restRegion, skipRegion, tok, region)
}

// lowerStatementMatch lowers a statement-position Bool match whose arms may
// break. Its arms remain statement contexts of the loop body; the match must
// be Unit so that no arm value outlives a break.
func (lowerer *optIRLowerer) lowerStatementMatch(match *ast.MatchExpression, region *optir.Region) (optir.Value, error) {
	resultType, err := lowerer.expressionType(match)
	if err != nil {
		return optir.Value{}, err
	}
	if resultType != optir.Type("()") {
		return optir.Value{}, refuseOptIR(match.Token, "break inside a value-producing match is outside the OptIR profile")
	}
	condition, err := lowerer.lowerExpression(match.Scrutinee, region)
	if err != nil {
		return optir.Value{}, err
	}
	if condition.Type != optir.TypeBool {
		return optir.Value{}, refuseOptIR(match.Token, "break inside a non-Bool match is outside the OptIR profile")
	}
	trueBody, falseBody, err := booleanMatchBodies(match)
	if err != nil {
		return optir.Value{}, err
	}
	thenLowerer, elseLowerer := lowerer.clone(), lowerer.clone()
	thenRegion, elseRegion := optir.Region{}, optir.Region{}
	thenValue, err := thenLowerer.lowerStatementArm(trueBody, &thenRegion)
	if err != nil {
		return optir.Value{}, err
	}
	elseValue, err := elseLowerer.lowerStatementArm(falseBody, &elseRegion)
	if err != nil {
		return optir.Value{}, err
	}
	if thenValue.Type != resultType || elseValue.Type != resultType {
		return optir.Value{}, refuseOptIR(match.Token, "statement match arms are not Unit")
	}
	return lowerer.finishConditional(condition, thenValue, elseValue, thenLowerer, elseLowerer, thenRegion, elseRegion, match.Token, region)
}

func (lowerer *optIRLowerer) lowerStatementArm(body ast.Expression, region *optir.Region) (optir.Value, error) {
	if block, isBlock := body.(*ast.BlockExpression); isBlock && block.Block != nil {
		return lowerer.lowerBlock(block.Block, region, true, true)
	}
	return lowerer.lowerExpression(body, region)
}

// beginBreakFlag binds a fresh false flag before a loop whose body may break.
// Its environment name starts with a digit, which no Oak identifier can, so
// it never collides with a program binding.
func (lowerer *optIRLowerer) beginBreakFlag(region *optir.Region, loop *ast.WhileStatement) string {
	initial := lowerer.emitPlainBool(region, false, loop.Token)
	name := "0break." + strconv.FormatUint(uint64(initial.ID), 10)
	lowerer.env[name] = initial
	return name
}

// lowerBreakCondition evaluates `!flag && condition`: after a break the
// loop's own condition is not evaluated again, exactly as when control
// leaves the loop.
func (lowerer *optIRLowerer) lowerBreakCondition(loop *ast.WhileStatement, flagName string, region *optir.Region) (optir.Value, error) {
	flag := lowerer.env[flagName]
	pending := lowerer.emitPlain(region, optir.OpBoolNot, optir.TypeBool, "break.pending", loop.Token, []optir.ValueID{flag.ID}, nil, nil)
	thenLowerer, elseLowerer := lowerer.clone(), lowerer.clone()
	thenRegion, elseRegion := optir.Region{}, optir.Region{}
	thenValue, err := thenLowerer.lowerExpression(loop.Condition, &thenRegion)
	if err != nil {
		return optir.Value{}, err
	}
	if thenValue.Type != optir.TypeBool {
		return optir.Value{}, refuseOptIR(loop.Token, "while condition is not Bool")
	}
	elseValue := elseLowerer.emitPlainBool(&elseRegion, false, loop.Token)
	return lowerer.finishConditional(pending, thenValue, elseValue, thenLowerer, elseLowerer, thenRegion, elseRegion, loop.Token, region)
}

// lowerAssert lowers the always-on assert builtin (docs/spec/85-discipline.md
// section 5): one Bool, a Unit result, and a trap exactly when the operand is
// false. The import-free core profile has no host stderr, so the trap is the
// bare trap a freestanding build keeps.
func (lowerer *optIRLowerer) lowerAssert(call *ast.InvocationExpression, resultType optir.Type, region *optir.Region) (optir.Value, error) {
	if len(call.Arguments) != 1 || resultType != optir.Type("()") {
		return optir.Value{}, refuseOptIR(call.Token, "assert requires exactly one Bool operand and a Unit result")
	}
	condition, err := lowerer.lowerExpression(call.Arguments[0], region)
	if err != nil {
		return optir.Value{}, err
	}
	if condition.Type != optir.TypeBool {
		return optir.Value{}, refuseOptIR(call.Token, "assert operand has type %s, not Bool", condition.Type)
	}
	return lowerer.emit(region, optir.OpAssert, resultType, "assert", call.Token, []optir.ValueID{condition.ID}, []optir.Effect{optir.EffectTrap}, nil), nil
}

// optIRContainsBreak reports a break that would leave the loop enclosing
// node: nested loops own their breaks and function literals are other
// bodies, so neither is searched. The answer may include a break in a value
// context; lowering then refuses at that break.
func optIRContainsBreak(node any) bool {
	found := false
	optIRWalk(reflect.ValueOf(node), func(current any) bool {
		switch current.(type) {
		case *ast.WhileStatement, *ast.FunctionLiteral:
			return false
		case *ast.BreakStatement:
			found = true
		}
		return !found
	})
	return found
}

func optIRBlockMayBreak(block *ast.BlockStatement) bool {
	if block == nil {
		return false
	}
	for _, statement := range block.Statements {
		if optIRContainsBreak(statement) {
			return true
		}
	}
	return false
}

// assignedOuterNamesDeep is assignedOuterNames over every statement and
// expression of a loop body, including bare blocks and statement-position
// match arms. Carrying a binding the body never changes is an identity
// carried value, so this superset is always sound. The break flag, when
// present, is carried as well.
func assignedOuterNamesDeep(block *ast.BlockStatement, environment map[string]optir.Value, breakFlag string) []string {
	assigned := map[string]bool{}
	// A flattened aggregate binding is carried leaf by leaf.
	assignedPrefix := func(name string) {
		for candidate := range environment {
			if candidate == name || strings.HasPrefix(candidate, name+"#") {
				assigned[candidate] = true
			}
		}
	}
	optIRWalk(reflect.ValueOf(block), func(current any) bool {
		switch node := current.(type) {
		case *ast.FunctionLiteral:
			return false // another body; capturing literals are rejected (OAK-T0401)
		case *ast.AssignmentStatement:
			if node.Name != nil {
				assignedPrefix(node.Name.Value)
			}
		case *ast.IndexAssignmentStatement:
			if node.Target == nil {
				return true
			}
			if root, _ := optIRStorePath(node.Target); root != nil {
				assignedPrefix(root.Value)
			}
		}
		return true
	})
	if breakFlag != "" {
		assigned[breakFlag] = true
	}
	names := make([]string, 0, len(assigned))
	for name := range assigned {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// optIRWalk visits every AST node reachable from v in depth-first order.
// visit returns false to skip a node's children. Source tokens are leaves.
func optIRWalk(v reflect.Value, visit func(any) bool) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if v.IsNil() {
			return
		}
		if v.Kind() == reflect.Pointer && v.CanInterface() && !visit(v.Interface()) {
			return
		}
		optIRWalk(v.Elem(), visit)
	case reflect.Struct:
		if v.Type() == reflect.TypeOf(token.Token{}) {
			return
		}
		for i := 0; i < v.NumField(); i++ {
			if v.Type().Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
				optIRWalk(v.Field(i), visit)
			}
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			optIRWalk(v.Index(i), visit)
		}
	case reflect.Map:
		for _, key := range v.MapKeys() {
			optIRWalk(v.MapIndex(key), visit)
		}
	}
}

// lowerComplement is prefix `^` (docs/spec/10-syntax.md section 3b): bitwise
// complement of an unsigned fixed-width value, which is exactly exclusive-or
// with that width's all-ones value. Signed operands refuse; Oak has no signed
// bitwise operators.
func (lowerer *optIRLowerer) lowerComplement(prefix *ast.PrefixExpression, operand optir.Value, resultType optir.Type, region *optir.Region) (optir.Value, error) {
	width, isInteger := optIRIntegerType(operand.Type)
	if !isInteger || width > 64 || operand.Type[0] != 'u' || operand.Type != resultType {
		return optir.Value{}, refuseOptIR(prefix.Token, "complement of %s is outside the OptIR profile", operand.Type)
	}
	mask := ^uint64(0) >> (64 - width)
	allOnes := lowerer.emitPlain(region, optir.OpConstInt, operand.Type, "complement.mask", prefix.Token, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.FormatUint(mask, 10)}})
	return lowerer.emit(region, optir.OpIntXor, resultType, "complement", prefix.Token, []optir.ValueID{operand.ID, allOnes.ID}, nil, nil), nil
}

// lowerConversion lowers one explicit named conversion {target}_{op}_{source}
// (docs/spec/20-types.md section 11.1) after re-checking its pair rule:
// trunc and saturating need the same signedness and a strictly narrower
// target, bits needs one width and opposite signedness. The checked form
// returns Result[T, Overflow] and float rows need the float contract; both
// refuse here.
func (lowerer *optIRLowerer) lowerConversion(call *ast.InvocationExpression, target, operation, source string, resultType optir.Type, region *optir.Region) (optir.Value, error) {
	code := map[string]string{"trunc": optir.OpIntTrunc, "saturating": optir.OpIntSaturate, "bits": optir.OpIntBits}[operation]
	targetWidth, targetInteger := optIRIntegerType(optir.Type(target))
	sourceWidth, sourceInteger := optIRIntegerType(optir.Type(source))
	if code == "" || !targetInteger || !sourceInteger || targetWidth > 64 || sourceWidth > 64 || len(call.Arguments) != 1 {
		return optir.Value{}, refuseOptIR(call.Token, "conversion %s_%s_%s is outside the OptIR profile", target, operation, source)
	}
	sameSign := target[0] == source[0]
	if (operation == "bits" && (sameSign || targetWidth != sourceWidth)) || (operation != "bits" && (!sameSign || targetWidth >= sourceWidth)) {
		return optir.Value{}, refuseOptIR(call.Token, "conversion %s_%s_%s breaks its pair rule", target, operation, source)
	}
	if resultType != optir.Type(target) {
		return optir.Value{}, refuseOptIR(call.Token, "conversion %s_%s_%s has checked result %s", target, operation, source, resultType)
	}
	operand, err := lowerer.lowerExpression(call.Arguments[0], region)
	if err != nil {
		return optir.Value{}, err
	}
	if operand.Type != optir.Type(source) {
		return optir.Value{}, refuseOptIR(call.Token, "conversion %s_%s_%s has operand %s", target, operation, source, operand.Type)
	}
	return lowerer.emit(region, code, resultType, operation, call.Token, []optir.ValueID{operand.ID}, nil, nil), nil
}

// negatedLiteral lowers a minus applied directly to an integer literal as the
// signed constant it denotes in the checked type (`i8(-128)`, `x: i16 = -5`).
// The checker types such a literal by the negation's context and records no
// separate type for the unsigned magnitude, which may not fit the type on its
// own (128 for i8). A value outside the checked type's range does not fold;
// the ordinary negation lowering then decides.
func (lowerer *optIRLowerer) negatedLiteral(prefix *ast.PrefixExpression, literal *ast.IntegerLiteral, resultType optir.Type, region *optir.Region) (optir.Value, bool) {
	width, isInteger := optIRIntegerType(resultType)
	if !isInteger || width > 64 || resultType[0] != 'i' || literal.Wide || literal.Value < 0 {
		return optir.Value{}, false
	}
	value := -literal.Value
	if width < 64 && value < -(int64(1)<<(width-1)) {
		return optir.Value{}, false
	}
	return lowerer.emit(region, optir.OpConstInt, resultType, "integer", prefix.Token, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.FormatInt(value, 10)}}), true
}
