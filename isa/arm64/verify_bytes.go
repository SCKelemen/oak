package arm64

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// RegisterBinding maps one Oak function parameter name to its entry register.
type RegisterBinding struct {
	Param string
	Class asm.RegClass
	Num   int
}

type astBuilder struct {
	spec  *Spec
	stmts []ast.Statement
	seq   int
}

func (b *astBuilder) freshName(prefix string) string {
	b.seq++
	return fmt.Sprintf("__arm64_%s_%d", prefix, b.seq)
}

func oakIdent(name string) *ast.Identifier {
	return &ast.Identifier{Token: token.Token{Literal: name}, Value: name}
}

func oakInt(v uint64) *ast.IntegerLiteral {
	return &ast.IntegerLiteral{Token: token.Token{Literal: fmt.Sprintf("%d", v)}, Value: int64(v)}
}

func oakCast(typName string, arg ast.Expression) *ast.InvocationExpression {
	return &ast.InvocationExpression{
		Token:     token.Token{Literal: "("},
		Function:  oakIdent(typName),
		Arguments: []ast.Expression{arg},
	}
}

func oakUint(typName string, v uint64) ast.Expression {
	return oakCast(typName, oakInt(v))
}

func oakInfix(op string, l, r ast.Expression) *ast.InfixExpression {
	return &ast.InfixExpression{Token: token.Token{Literal: op}, Operator: op, Left: l, Right: r}
}

func oakPrefix(op string, r ast.Expression) *ast.PrefixExpression {
	return &ast.PrefixExpression{Token: token.Token{Literal: op}, Operator: op, Right: r}
}

func oakTernary(cond, whenTrue, whenFalse ast.Expression) *ast.MatchExpression {
	return &ast.MatchExpression{
		Token:     token.Token{Literal: "?"},
		Scrutinee: cond,
		Arms: []*ast.MatchArm{
			{
				Token: token.Token{Literal: "true"},
				Pattern: &ast.LiteralPattern{
					Token: token.Token{Literal: "true"},
					Value: &ast.Boolean{Token: token.Token{Literal: "true"}, Value: true},
				},
				Body: whenTrue,
			},
			{
				Token: token.Token{Literal: "false"},
				Pattern: &ast.LiteralPattern{
					Token: token.Token{Literal: "false"},
					Value: &ast.Boolean{Token: token.Token{Literal: "false"}, Value: false},
				},
				Body: whenFalse,
			},
		},
	}
}

func (b *astBuilder) bind(prefix, typName string, val ast.Expression) *ast.Identifier {
	name := b.freshName(prefix)
	id := oakIdent(name)
	b.stmts = append(b.stmts, &ast.VariableDeclaration{
		Token: token.Token{Literal: name},
		Name:  id,
		Type:  oakIdent(typName),
		Value: val,
	})
	return id
}

// instantiate extracts the body of Oak function `fnName` from isa/arm64's parsed
// AST, binds its formal parameters to `args` (and optional struct-field map
// `fields` like "f.n" -> expr), hygienically renames all local variables into
// SSA declarations on `b.stmts`, and returns the resulting Oak AST expression.
func (b *astBuilder) instantiate(fnName string, args []ast.Expression, fields map[string]ast.Expression) (ast.Expression, error) {
	fn, ok := b.spec.Funcs[fnName]
	if !ok {
		return nil, fmt.Errorf("isa/arm64 spec has no Oak function %q", fnName)
	}
	if len(args) != len(fn.Parameters) {
		return nil, fmt.Errorf("isa/arm64 instantiate %s: got %d args, want %d", fnName, len(args), len(fn.Parameters))
	}
	env := make(map[string]ast.Expression, len(fn.Parameters))
	for i, p := range fn.Parameters {
		env[p.Name.Value] = args[i]
	}
	res, err := b.substExpr(fn.Body, env, fields)
	if err != nil {
		return nil, err
	}
	if fn.ReturnType != nil {
		switch res.(type) {
		case *ast.MatchExpression, *ast.BlockExpression:
			if rt, ok := fn.ReturnType.(*ast.Identifier); ok {
				return b.bind(fnName, rt.Value, res), nil
			}
		}
	}
	return res, nil
}

// instantiateAddWithCarry instantiates `add_with_carry_64` or `add_with_carry_32`
// directly from `state.oak`'s parsed AST, returning the value expression and the
// four scalar NZCV flag expressions extracted from its `AddResult*` RecordLiteral.
func (b *astBuilder) instantiateAddWithCarry(sf uint8, lhs, rhs, carryIn ast.Expression) (val ast.Expression, flags [4]ast.Expression, err error) {
	fnName := "add_with_carry_32"
	if sf == 1 {
		fnName = "add_with_carry_64"
	}
	fn, ok := b.spec.Funcs[fnName]
	if !ok {
		return nil, flags, fmt.Errorf("missing %s", fnName)
	}
	env := map[string]ast.Expression{
		fn.Parameters[0].Name.Value: lhs,
		fn.Parameters[1].Name.Value: rhs,
		fn.Parameters[2].Name.Value: carryIn,
	}
	blk, ok := fn.Body.(*ast.BlockExpression)
	if !ok || blk.Block == nil || len(blk.Block.Statements) == 0 {
		return nil, flags, fmt.Errorf("%s body is not a block", fnName)
	}
	stmts := blk.Block.Statements
	for _, st := range stmts[:len(stmts)-1] {
		if err := b.emitSubstStmt(st, env, nil); err != nil {
			return nil, flags, err
		}
	}
	tail, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement)
	if !ok {
		return nil, flags, fmt.Errorf("%s tail is not an expression statement", fnName)
	}
	rec, ok := tail.Expression.(*ast.RecordLiteral)
	if !ok {
		return nil, flags, fmt.Errorf("%s tail is not a record literal", fnName)
	}
	valExpr, ok := rec.Fields["value"]
	if !ok {
		return nil, flags, fmt.Errorf("%s record missing value field", fnName)
	}
	val, err = b.substExpr(valExpr, env, nil)
	if err != nil {
		return nil, flags, err
	}
	flagsField, ok := rec.Fields["flags"]
	if !ok {
		return nil, flags, fmt.Errorf("%s record missing flags field", fnName)
	}
	fRec, ok := flagsField.(*ast.RecordLiteral)
	if !ok {
		return nil, flags, fmt.Errorf("%s flags field is not a record literal", fnName)
	}
	for i, name := range []string{"n", "z", "c", "v"} {
		fExpr, ok := fRec.Fields[name]
		if !ok {
			return nil, flags, fmt.Errorf("%s flags missing %s", fnName, name)
		}
		fe, err := b.substExpr(fExpr, env, nil)
		if err != nil {
			return nil, flags, err
		}
		flags[i] = b.bind(fnName+"_"+name, "u32", fe)
	}
	return val, flags, nil
}

// instantiateFlags instantiates a `Flags`-returning Oak function (such as
// `flags_from_nzcv`, `eval_fcmp32`, `eval_fcmp64`), unpacking its NZCV fields.
func (b *astBuilder) instantiateFlags(fnName string, args []ast.Expression) (flags [4]ast.Expression, err error) {
	fn, ok := b.spec.Funcs[fnName]
	if !ok {
		return flags, fmt.Errorf("missing %s", fnName)
	}
	if len(args) != len(fn.Parameters) {
		return flags, fmt.Errorf("%s: got %d args, want %d", fnName, len(args), len(fn.Parameters))
	}
	env := make(map[string]ast.Expression, len(fn.Parameters))
	for i, p := range fn.Parameters {
		env[p.Name.Value] = args[i]
	}
	body := fn.Body
	if blk, isBlk := body.(*ast.BlockExpression); isBlk && blk.Block != nil && len(blk.Block.Statements) > 0 {
		for _, st := range blk.Block.Statements[:len(blk.Block.Statements)-1] {
			if err := b.emitSubstStmt(st, env, nil); err != nil {
				return flags, err
			}
		}
		tail, ok := blk.Block.Statements[len(blk.Block.Statements)-1].(*ast.ExpressionStatement)
		if !ok {
			return flags, fmt.Errorf("%s tail is not an expression statement", fnName)
		}
		body = tail.Expression
	}
	var extractFlags func(e ast.Expression) ([4]ast.Expression, error)
	extractFlags = func(e ast.Expression) ([4]ast.Expression, error) {
		var out [4]ast.Expression
		switch n := e.(type) {
		case *ast.RecordLiteral:
			for i, name := range []string{"n", "z", "c", "v"} {
				fe, ok := n.Fields[name]
				if !ok {
					return out, fmt.Errorf("%s Flags missing %s", fnName, name)
				}
				se, err := b.substExpr(fe, env, nil)
				if err != nil {
					return out, err
				}
				out[i] = b.bind(fnName+"_"+name, "u32", se)
			}
			return out, nil
		case *ast.MatchExpression:
			if len(n.Arms) != 2 {
				return out, fmt.Errorf("%s Flags match has %d arms", fnName, len(n.Arms))
			}
			cond, err := b.substExpr(n.Scrutinee, env, nil)
			if err != nil {
				return out, err
			}
			condID := b.bind(fnName+"_c", "Bool", cond)
			tFlags, err := extractFlags(n.Arms[0].Body)
			if err != nil {
				return out, err
			}
			fFlags, err := extractFlags(n.Arms[1].Body)
			if err != nil {
				return out, err
			}
			for i, name := range []string{"n", "z", "c", "v"} {
				out[i] = b.bind(fnName+"_"+name, "u32", oakTernary(condID, tFlags[i], fFlags[i]))
			}
			return out, nil
		default:
			return out, fmt.Errorf("%s body returns unsupported Flags AST %T", fnName, e)
		}
	}
	return extractFlags(body)
}

// instantiateVec128 instantiates a `Vec128`-returning Oak function from
// `fp_neon.oak`, unpacking its returned `Vec128 { lo, hi }` into two scalar
// `u64` Oak AST expressions.
func (b *astBuilder) instantiateVec128(fnName string, args []ast.Expression, fields map[string]ast.Expression) (lo, hi ast.Expression, err error) {
	fn, ok := b.spec.Funcs[fnName]
	if !ok {
		return nil, nil, fmt.Errorf("missing %s", fnName)
	}
	env := make(map[string]ast.Expression, len(fn.Parameters))
	for i, p := range fn.Parameters {
		if i < len(args) {
			env[p.Name.Value] = args[i]
		}
	}
	body := fn.Body
	if blk, isBlk := body.(*ast.BlockExpression); isBlk && blk.Block != nil && len(blk.Block.Statements) > 0 {
		for _, st := range blk.Block.Statements[:len(blk.Block.Statements)-1] {
			if err := b.emitSubstStmt(st, env, fields); err != nil {
				return nil, nil, err
			}
		}
		tail, ok := blk.Block.Statements[len(blk.Block.Statements)-1].(*ast.ExpressionStatement)
		if !ok {
			return nil, nil, fmt.Errorf("%s tail is not an expression statement", fnName)
		}
		body = tail.Expression
	}
	var extractVec func(e ast.Expression, localEnv map[string]ast.Expression) (ast.Expression, ast.Expression, error)
	extractVec = func(e ast.Expression, localEnv map[string]ast.Expression) (ast.Expression, ast.Expression, error) {
		switch n := e.(type) {
		case *ast.RecordLiteral:
			loE, err := b.substExpr(n.Fields["lo"], localEnv, fields)
			if err != nil {
				return nil, nil, err
			}
			hiE, err := b.substExpr(n.Fields["hi"], localEnv, fields)
			if err != nil {
				return nil, nil, err
			}
			return loE, hiE, nil
		case *ast.Identifier:
			if fields != nil {
				if l, okL := fields[n.Value+".lo"]; okL {
					if h, okH := fields[n.Value+".hi"]; okH {
						return l, h, nil
					}
				}
			}
			return nil, nil, fmt.Errorf("%s identifier %q not in Vec128 fields", fnName, n.Value)
		case *ast.BlockExpression:
			subEnv := make(map[string]ast.Expression, len(localEnv))
			for k, v := range localEnv {
				subEnv[k] = v
			}
			for _, st := range n.Block.Statements[:len(n.Block.Statements)-1] {
				if err := b.emitSubstStmt(st, subEnv, fields); err != nil {
					return nil, nil, err
				}
			}
			tail, ok := n.Block.Statements[len(n.Block.Statements)-1].(*ast.ExpressionStatement)
			if !ok {
				return nil, nil, fmt.Errorf("%s inner block tail is not expr", fnName)
			}
			return extractVec(tail.Expression, subEnv)
		case *ast.MatchExpression:
			if len(n.Arms) != 2 {
				return nil, nil, fmt.Errorf("%s Vec128 match has %d arms", fnName, len(n.Arms))
			}
			cond, err := b.substExpr(n.Scrutinee, localEnv, fields)
			if err != nil {
				return nil, nil, err
			}
			condID := b.bind(fnName+"_c", "Bool", cond)
			l1, h1, err := extractVec(n.Arms[0].Body, localEnv)
			if err != nil {
				return nil, nil, err
			}
			l2, h2, err := extractVec(n.Arms[1].Body, localEnv)
			if err != nil {
				return nil, nil, err
			}
			return b.bind(fnName+"_lo", "u64", oakTernary(condID, l1, l2)),
				b.bind(fnName+"_hi", "u64", oakTernary(condID, h1, h2)), nil
		default:
			return nil, nil, fmt.Errorf("%s body does not return a Vec128 (%T)", fnName, e)
		}
	}
	return extractVec(body, env)
}

func (b *astBuilder) emitSubstStmt(st ast.Statement, env, fields map[string]ast.Expression) error {
	switch s := st.(type) {
	case *ast.VariableDeclaration:
		val, err := b.substExpr(s.Value, env, fields)
		if err != nil {
			return err
		}
		fresh := b.freshName(s.Name.Value)
		id := oakIdent(fresh)
		b.stmts = append(b.stmts, &ast.VariableDeclaration{
			Token: s.Token,
			Name:  id,
			Type:  s.Type,
			Value: val,
		})
		env[s.Name.Value] = id
		return nil
	default:
		return fmt.Errorf("unsupported statement %T in isa/arm64 model function", st)
	}
}

func (b *astBuilder) substExpr(expr ast.Expression, env, fields map[string]ast.Expression) (ast.Expression, error) {
	if expr == nil {
		return nil, nil
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		if v, ok := env[e.Value]; ok {
			return v, nil
		}
		if c, ok := b.spec.Consts[e.Value]; ok {
			return b.substExpr(c, map[string]ast.Expression{}, nil)
		}
		return e, nil
	case *ast.IntegerLiteral:
		cp := *e
		return &cp, nil
	case *ast.FloatLiteral:
		cp := *e
		return &cp, nil
	case *ast.Boolean:
		cp := *e
		return &cp, nil
	case *ast.PrefixExpression:
		r, err := b.substExpr(e.Right, env, fields)
		if err != nil {
			return nil, err
		}
		return &ast.PrefixExpression{Token: e.Token, Operator: e.Operator, Right: r}, nil
	case *ast.InfixExpression:
		l, err := b.substExpr(e.Left, env, fields)
		if err != nil {
			return nil, err
		}
		r, err := b.substExpr(e.Right, env, fields)
		if err != nil {
			return nil, err
		}
		return &ast.InfixExpression{Token: e.Token, Left: l, Operator: e.Operator, Right: r}, nil
	case *ast.IndexExpression:
		if e.Dot && fields != nil {
			if lhs, okL := e.Left.(*ast.Identifier); okL {
				if rhs, okR := e.Index.(*ast.Identifier); okR {
					if v, ok := fields[lhs.Value+"."+rhs.Value]; ok {
						return v, nil
					}
				}
			}
		}
		l, err := b.substExpr(e.Left, env, fields)
		if err != nil {
			return nil, err
		}
		idx, err := b.substExpr(e.Index, env, fields)
		if err != nil {
			return nil, err
		}
		return &ast.IndexExpression{Token: e.Token, Left: l, Index: idx, Dot: e.Dot, TypeForm: e.TypeForm}, nil
	case *ast.InvocationExpression:
		args := make([]ast.Expression, len(e.Arguments))
		for i, a := range e.Arguments {
			sa, err := b.substExpr(a, env, fields)
			if err != nil {
				return nil, err
			}
			args[i] = sa
		}
		if fnID, ok := e.Function.(*ast.Identifier); ok {
			if callee, isModelFn := b.spec.Funcs[fnID.Value]; isModelFn {
				// Forward struct fields when passing a Vec128/Flags variable to a helper
				// (e.g., `tbl_lookup_byte(tbl, ...)` inside `eval_vec_tbl16b`).
				var subFields map[string]ast.Expression
				if fields != nil {
					for i, origArg := range e.Arguments {
						if argID, okA := origArg.(*ast.Identifier); okA && i < len(callee.Parameters) {
							pName := callee.Parameters[i].Name.Value
							for fk, fv := range fields {
								if strings.HasPrefix(fk, argID.Value+".") {
									if subFields == nil {
										subFields = map[string]ast.Expression{}
									}
									subFields[pName+fk[len(argID.Value):]] = fv
								}
							}
						}
					}
				}
				return b.instantiate(fnID.Value, args, subFields)
			}
		}
		fnExpr, err := b.substExpr(e.Function, env, fields)
		if err != nil {
			return nil, err
		}
		// The call is rebuilt with the binding its checker recorded: whether
		// a call is a compiler-known library's is read off the call
		// (ast.CallLibrary; docs/spec/92-ffi.md section 2), not off the
		// spelling of its callee, so a copy that dropped the binding would
		// turn a library call into a call of nothing. The model's own
		// source is parsed and never checked, and carries none today.
		return &ast.InvocationExpression{Token: e.Token, Function: fnExpr, Arguments: args, CheckedBinding: e.CheckedBinding}, nil
	case *ast.MatchExpression:
		scrut, err := b.substExpr(e.Scrutinee, env, fields)
		if err != nil {
			return nil, err
		}
		arms := make([]*ast.MatchArm, len(e.Arms))
		for i, arm := range e.Arms {
			armSub := &astBuilder{spec: b.spec, seq: b.seq}
			armEnv := make(map[string]ast.Expression, len(env))
			for k, v := range env {
				armEnv[k] = v
			}
			body, err := armSub.substExpr(arm.Body, armEnv, fields)
			if err != nil {
				return nil, err
			}
			b.seq = armSub.seq
			if len(armSub.stmts) > 0 {
				stmts := append(armSub.stmts, &ast.ExpressionStatement{Expression: body})
				body = &ast.BlockExpression{
					Token: token.Token{Literal: "{"},
					Block: &ast.BlockStatement{Statements: stmts},
				}
			}
			arms[i] = &ast.MatchArm{Token: arm.Token, Pattern: arm.Pattern, Body: body}
		}
		return &ast.MatchExpression{Token: e.Token, Scrutinee: scrut, Arms: arms}, nil
	case *ast.BlockExpression:
		if e.Block == nil || len(e.Block.Statements) == 0 {
			return e, nil
		}
		localEnv := make(map[string]ast.Expression, len(env))
		for k, v := range env {
			localEnv[k] = v
		}
		stmts := e.Block.Statements
		for _, st := range stmts[:len(stmts)-1] {
			if err := b.emitSubstStmt(st, localEnv, fields); err != nil {
				return nil, err
			}
		}
		tail, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement)
		if !ok {
			return nil, fmt.Errorf("block tail is not an expression statement (%T)", stmts[len(stmts)-1])
		}
		return b.substExpr(tail.Expression, localEnv, fields)
	default:
		return nil, fmt.Errorf("unsupported AST expression %T in isa/arm64 model substitution", expr)
	}
}

type symbolicState struct {
	x        [32]ast.Expression // X0..X30; X31 = XZR
	w        [32]ast.Expression // W0..W30 exact u32 view when written as 32-bit
	vLo      [32]ast.Expression // V0..V31 low 64 bits (u64)
	vHi      [32]ast.Expression // V0..V31 high 64 bits (u64)
	vS       [32]ast.Expression // V0..V31 low 32 bits (u32), when written as scalar sN
	flags    [4]ast.Expression  // N, Z, C, V (u32 0/1)
	hasFlags bool

	// Byte-addressed stack frame memory for [sp, #imm] spills/locals, plus
	// callee-saved register preservation tracking (AAPCS64 x19..x30 & d8..d15).
	spOffset   int64
	frame      map[int64]ast.Expression
	savedFrame map[int64]string
	savedGP    [32]string
	savedFP    [32]string

	// NEON scalar popcount pipeline provenance (`fmov -> cnt v.8b -> addv b -> umov w`)
	// so `umov wD, vN.b[0]` yields the exact scalar `eval_cnt32`/`eval_cnt64` AST
	// from `fp_neon.oak`.
	vecScalar32 [32]ast.Expression
	vecScalar64 [32]ast.Expression
	vecCnt32    [32]ast.Expression
	vecCnt64    [32]ast.Expression
	vecPop32    [32]ast.Expression
	vecPop64    [32]ast.Expression
}

func (st *symbolicState) clone() *symbolicState {
	cp := *st
	if st.frame != nil {
		cp.frame = make(map[int64]ast.Expression, len(st.frame))
		for k, v := range st.frame {
			cp.frame[k] = v
		}
	}
	if st.savedFrame != nil {
		cp.savedFrame = make(map[int64]string, len(st.savedFrame))
		for k, v := range st.savedFrame {
			cp.savedFrame[k] = v
		}
	}
	return &cp
}

func (st *symbolicState) readX(r uint8) (ast.Expression, error) {
	r &= 31
	if r == 31 {
		return oakUint("u64", 0), nil
	}
	if st.x[r] == nil {
		return nil, fmt.Errorf("unbound GP register read: x%d", r)
	}
	return st.x[r], nil
}

func (st *symbolicState) readW(r uint8) (ast.Expression, error) {
	r &= 31
	if r == 31 {
		return oakUint("u32", 0), nil
	}
	if st.w[r] != nil {
		return st.w[r], nil
	}
	if st.x[r] == nil {
		return nil, fmt.Errorf("unbound GP register read: w%d", r)
	}
	return oakCast("u32_trunc_u64", st.x[r]), nil
}

func (st *symbolicState) writeX(b *astBuilder, r uint8, val ast.Expression) {
	r &= 31
	if r == 31 {
		return
	}
	st.x[r] = b.bind(fmt.Sprintf("x%d", r), "u64", val)
	st.w[r] = nil
	st.savedGP[r] = ""
}

func (st *symbolicState) writeW(b *astBuilder, r uint8, val ast.Expression) {
	r &= 31
	if r == 31 {
		return
	}
	w := b.bind(fmt.Sprintf("w%d", r), "u32", val)
	st.w[r] = w
	st.x[r] = oakCast("u64", w)
	st.savedGP[r] = ""
}

func (st *symbolicState) readVLo(r uint8) (ast.Expression, error) {
	r &= 31
	if st.vLo[r] == nil {
		return nil, fmt.Errorf("unbound vector register read: v%d/d%d", r, r)
	}
	return st.vLo[r], nil
}

func (st *symbolicState) readVHi(r uint8) (ast.Expression, error) {
	r &= 31
	if st.vLo[r] == nil {
		return nil, fmt.Errorf("unbound vector register read: v%d", r)
	}
	if st.vHi[r] == nil {
		return oakUint("u64", 0), nil
	}
	return st.vHi[r], nil
}

func (st *symbolicState) readVS(r uint8) (ast.Expression, error) {
	r &= 31
	if st.vS[r] != nil {
		return st.vS[r], nil
	}
	if st.vLo[r] == nil {
		return nil, fmt.Errorf("unbound scalar FP register read: s%d", r)
	}
	return oakCast("u32_trunc_u64", st.vLo[r]), nil
}

func (st *symbolicState) clearVecPop(r uint8) {
	r &= 31
	st.vecScalar32[r] = nil
	st.vecScalar64[r] = nil
	st.vecCnt32[r] = nil
	st.vecCnt64[r] = nil
	st.vecPop32[r] = nil
	st.vecPop64[r] = nil
}

func (st *symbolicState) writeV(b *astBuilder, r uint8, lo, hi ast.Expression) {
	r &= 31
	st.clearVecPop(r)
	st.savedFP[r] = ""
	st.vLo[r] = b.bind(fmt.Sprintf("v%dlo", r), "u64", lo)
	st.vHi[r] = b.bind(fmt.Sprintf("v%dhi", r), "u64", hi)
	st.vS[r] = oakCast("u32_trunc_u64", st.vLo[r])
}

func (st *symbolicState) writeD(b *astBuilder, r uint8, val ast.Expression) {
	st.writeV(b, r, val, oakUint("u64", 0))
}

func (st *symbolicState) writeS(b *astBuilder, r uint8, val ast.Expression) {
	r &= 31
	st.clearVecPop(r)
	st.savedFP[r] = ""
	s := b.bind(fmt.Sprintf("s%d", r), "u32", val)
	st.vS[r] = s
	st.vLo[r] = oakCast("u64", s)
	st.vHi[r] = oakUint("u64", 0)
}

func (st *symbolicState) storeSaved(addr int64, tag string, widthBytes int) {
	if st.savedFrame == nil {
		st.savedFrame = map[int64]string{}
	}
	st.savedFrame[addr] = tag
	for i := 0; i < widthBytes; i++ {
		delete(st.frame, addr+int64(i))
	}
}

func (st *symbolicState) storeBytes(b *astBuilder, addr int64, val ast.Expression, widthBytes int) {
	if st.frame == nil {
		st.frame = map[int64]ast.Expression{}
	}
	for i := 0; i < widthBytes; i++ {
		delete(st.savedFrame, addr+int64(i))
	}
	val64 := val
	if widthBytes <= 4 {
		val64 = oakCast("u64", val)
	}
	vID := b.bind("st", "u64", val64)
	for i := 0; i < widthBytes; i++ {
		var shifted ast.Expression = vID
		if i > 0 {
			shifted = oakInfix(">>", vID, oakUint("u64", uint64(i*8)))
		}
		byteExpr := oakCast("u8_trunc_u64", oakInfix("&", shifted, oakUint("u64", 0xFF)))
		st.frame[addr+int64(i)] = b.bind("mem", "u8", byteExpr)
	}
}

func (st *symbolicState) loadBytes(b *astBuilder, addr int64, widthBytes int) (ast.Expression, error) {
	if st.frame == nil {
		return nil, fmt.Errorf("load from uninitialized stack frame at offset %d", addr)
	}
	var acc ast.Expression
	for i := 0; i < widthBytes; i++ {
		be, ok := st.frame[addr+int64(i)]
		if !ok {
			return nil, fmt.Errorf("load from unwritten stack frame byte at offset %d", addr+int64(i))
		}
		var piece ast.Expression
		if widthBytes <= 4 {
			piece = oakCast("u32", be)
			if i > 0 {
				piece = oakInfix("<<", piece, oakUint("u32", uint64(i*8)))
			}
		} else {
			piece = oakCast("u64", be)
			if i > 0 {
				piece = oakInfix("<<", piece, oakUint("u64", uint64(i*8)))
			}
		}
		if acc == nil {
			acc = piece
		} else {
			acc = oakInfix("|", acc, piece)
		}
	}
	return acc, nil
}

func signExtend(val uint32, bits uint) int64 {
	shift := 64 - bits
	return (int64(val) << shift) >> shift
}

// stepDecoded executes one decoded non-branch instruction on `st` by
// instantiating the corresponding Oak AST functions directly from `b.spec`.
func (b *astBuilder) stepDecoded(st *symbolicState, d DecodedInsn) error {
	switch d.Class {
	case ClassNop:
		return nil

	case ClassAddSubReg:
		if d.SF == 1 {
			lhs, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			rhs, err := st.readX(d.Rm)
			if err != nil {
				return err
			}
			if d.Imm6 != 0 {
				rhs, err = b.instantiate("shift_reg64", []ast.Expression{rhs, oakUint("u8", uint64(d.Shift)), oakUint("u8", uint64(d.Imm6))}, nil)
				if err != nil {
					return err
				}
			}
			if d.S == 1 {
				rhsIn := rhs
				carry := oakUint("u32", 0)
				if d.Op == 1 {
					rhsIn = oakPrefix("^", rhs)
					carry = oakUint("u32", 1)
				}
				val, fl, err := b.instantiateAddWithCarry(1, lhs, rhsIn, carry)
				if err != nil {
					return err
				}
				st.writeX(b, d.Rd, val)
				st.flags = fl
				st.hasFlags = true
				return nil
			}
			fnName := "eval_add64"
			if d.Op == 1 {
				fnName = "eval_sub64"
			}
			val, err := b.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		lhs, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		rhs, err := st.readW(d.Rm)
		if err != nil {
			return err
		}
		if d.Imm6 != 0 {
			rhs, err = b.instantiate("shift_reg32", []ast.Expression{rhs, oakUint("u8", uint64(d.Shift)), oakUint("u8", uint64(d.Imm6))}, nil)
			if err != nil {
				return err
			}
		}
		if d.S == 1 {
			rhsIn := rhs
			carry := oakUint("u32", 0)
			if d.Op == 1 {
				rhsIn = oakPrefix("^", rhs)
				carry = oakUint("u32", 1)
			}
			val, fl, err := b.instantiateAddWithCarry(0, lhs, rhsIn, carry)
			if err != nil {
				return err
			}
			st.writeW(b, d.Rd, val)
			st.flags = fl
			st.hasFlags = true
			return nil
		}
		fnName := "eval_add32"
		if d.Op == 1 {
			fnName = "eval_sub32"
		}
		val, err := b.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassAddSubExt:
		if d.Rn == 31 || (d.S == 0 && d.Rd == 31) {
			return fmt.Errorf("extended add/sub involving SP not supported in scalar extractor")
		}
		if d.SF == 1 {
			lhs, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			rmVal, err := st.readX(d.Rm)
			if err != nil {
				return err
			}
			rhs, err := b.instantiate("extend_reg64", []ast.Expression{rmVal, oakUint("u8", uint64(d.Option)), oakUint("u8", uint64(d.Imm3))}, nil)
			if err != nil {
				return err
			}
			if d.S == 1 {
				rhsIn := rhs
				carry := oakUint("u32", 0)
				if d.Op == 1 {
					rhsIn = oakPrefix("^", rhs)
					carry = oakUint("u32", 1)
				}
				val, fl, err := b.instantiateAddWithCarry(1, lhs, rhsIn, carry)
				if err != nil {
					return err
				}
				st.writeX(b, d.Rd, val)
				st.flags = fl
				st.hasFlags = true
				return nil
			}
			fnName := "eval_add64"
			if d.Op == 1 {
				fnName = "eval_sub64"
			}
			val, err := b.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		lhs, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		rmVal, err := st.readW(d.Rm)
		if err != nil {
			return err
		}
		rhs, err := b.instantiate("extend_reg32", []ast.Expression{rmVal, oakUint("u8", uint64(d.Option)), oakUint("u8", uint64(d.Imm3))}, nil)
		if err != nil {
			return err
		}
		if d.S == 1 {
			rhsIn := rhs
			carry := oakUint("u32", 0)
			if d.Op == 1 {
				rhsIn = oakPrefix("^", rhs)
				carry = oakUint("u32", 1)
			}
			val, fl, err := b.instantiateAddWithCarry(0, lhs, rhsIn, carry)
			if err != nil {
				return err
			}
			st.writeW(b, d.Rd, val)
			st.flags = fl
			st.hasFlags = true
			return nil
		}
		fnName := "eval_add32"
		if d.Op == 1 {
			fnName = "eval_sub32"
		}
		val, err := b.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassAddSubImm:
		immVal := uint64(d.Imm12)
		if d.Sh == 1 {
			immVal <<= 12
		}
		// Stack pointer adjustment: `sub sp, sp, #imm` / `add sp, sp, #imm`.
		if d.SF == 1 && d.S == 0 && d.Rn == 31 && d.Rd == 31 {
			if d.Op == 1 {
				st.spOffset -= int64(immVal)
			} else {
				st.spOffset += int64(immVal)
			}
			return nil
		}
		if d.Rn == 31 || (d.S == 0 && d.Rd == 31) {
			return fmt.Errorf("SP-relative add/sub immediate to non-SP register not supported in scalar extractor")
		}
		if d.SF == 1 {
			lhs, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			rhs := oakUint("u64", immVal)
			if d.S == 1 {
				rhsIn := rhs
				carry := oakUint("u32", 0)
				if d.Op == 1 {
					rhsIn = oakPrefix("^", rhs)
					carry = oakUint("u32", 1)
				}
				val, fl, err := b.instantiateAddWithCarry(1, lhs, rhsIn, carry)
				if err != nil {
					return err
				}
				st.writeX(b, d.Rd, val)
				st.flags = fl
				st.hasFlags = true
				return nil
			}
			fnName := "eval_add64"
			if d.Op == 1 {
				fnName = "eval_sub64"
			}
			val, err := b.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		lhs, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		rhs := oakUint("u32", immVal)
		if d.S == 1 {
			rhsIn := rhs
			carry := oakUint("u32", 0)
			if d.Op == 1 {
				rhsIn = oakPrefix("^", rhs)
				carry = oakUint("u32", 1)
			}
			val, fl, err := b.instantiateAddWithCarry(0, lhs, rhsIn, carry)
			if err != nil {
				return err
			}
			st.writeW(b, d.Rd, val)
			st.flags = fl
			st.hasFlags = true
			return nil
		}
		fnName := "eval_add32"
		if d.Op == 1 {
			fnName = "eval_sub32"
		}
		val, err := b.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassLogicalReg:
		widthSuffix := "32"
		if d.SF == 1 {
			widthSuffix = "64"
		}
		fnMap := [4][2]string{
			{"eval_and", "eval_bic"},
			{"eval_orr", "eval_orn"},
			{"eval_eor", "eval_eon"},
			{"eval_and", "eval_bic"},
		}
		fnName := fnMap[d.Opc][d.N] + widthSuffix
		if d.SF == 1 {
			lhs, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			rhs, err := st.readX(d.Rm)
			if err != nil {
				return err
			}
			if d.Imm6 != 0 {
				rhs, err = b.instantiate("shift_reg64", []ast.Expression{rhs, oakUint("u8", uint64(d.Shift)), oakUint("u8", uint64(d.Imm6))}, nil)
				if err != nil {
					return err
				}
			}
			val, err := b.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
			if err != nil {
				return err
			}
			vID := b.bind("log64", "u64", val)
			st.writeX(b, d.Rd, vID)
			if d.Opc == 3 {
				st.flags = [4]ast.Expression{
					b.bind("fn", "u32", oakCast("u32_trunc_u64", oakInfix(">>", vID, oakUint("u64", 63)))),
					b.bind("fz", "u32", oakTernary(oakInfix("==", vID, oakUint("u64", 0)), oakUint("u32", 1), oakUint("u32", 0))),
					oakUint("u32", 0),
					oakUint("u32", 0),
				}
				st.hasFlags = true
			}
			return nil
		}
		lhs, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		rhs, err := st.readW(d.Rm)
		if err != nil {
			return err
		}
		if d.Imm6 != 0 {
			rhs, err = b.instantiate("shift_reg32", []ast.Expression{rhs, oakUint("u8", uint64(d.Shift)), oakUint("u8", uint64(d.Imm6))}, nil)
			if err != nil {
				return err
			}
		}
		val, err := b.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
		if err != nil {
			return err
		}
		vID := b.bind("log32", "u32", val)
		st.writeW(b, d.Rd, vID)
		if d.Opc == 3 {
			st.flags = [4]ast.Expression{
				b.bind("fn", "u32", oakInfix(">>", vID, oakUint("u32", 31))),
				b.bind("fz", "u32", oakTernary(oakInfix("==", vID, oakUint("u32", 0)), oakUint("u32", 1), oakUint("u32", 0))),
				oakUint("u32", 0),
				oakUint("u32", 0),
			}
			st.hasFlags = true
		}
		return nil

	case ClassLogicalImm:
		if d.Opc != 3 && d.Rd == 31 {
			return fmt.Errorf("logical immediate writing SP not supported in scalar extractor")
		}
		maskExpr, err := b.instantiate("decode_bitmask", []ast.Expression{
			oakUint("u8", uint64(d.SF)), oakUint("u8", uint64(d.N)),
			oakUint("u8", uint64(d.Immr)), oakUint("u8", uint64(d.Imms)),
		}, nil)
		if err != nil {
			return err
		}
		fnBase := []string{"eval_and", "eval_orr", "eval_eor", "eval_and"}[d.Opc]
		if d.SF == 1 {
			lhs, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			val, err := b.instantiate(fnBase+"64", []ast.Expression{lhs, maskExpr}, nil)
			if err != nil {
				return err
			}
			vID := b.bind("logi64", "u64", val)
			st.writeX(b, d.Rd, vID)
			if d.Opc == 3 {
				st.flags = [4]ast.Expression{
					b.bind("fn", "u32", oakCast("u32_trunc_u64", oakInfix(">>", vID, oakUint("u64", 63)))),
					b.bind("fz", "u32", oakTernary(oakInfix("==", vID, oakUint("u64", 0)), oakUint("u32", 1), oakUint("u32", 0))),
					oakUint("u32", 0),
					oakUint("u32", 0),
				}
				st.hasFlags = true
			}
			return nil
		}
		lhs, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		val, err := b.instantiate(fnBase+"32", []ast.Expression{lhs, oakCast("u32_trunc_u64", maskExpr)}, nil)
		if err != nil {
			return err
		}
		vID := b.bind("logi32", "u32", val)
		st.writeW(b, d.Rd, vID)
		if d.Opc == 3 {
			st.flags = [4]ast.Expression{
				b.bind("fn", "u32", oakInfix(">>", vID, oakUint("u32", 31))),
				b.bind("fz", "u32", oakTernary(oakInfix("==", vID, oakUint("u32", 0)), oakUint("u32", 1), oakUint("u32", 0))),
				oakUint("u32", 0),
				oakUint("u32", 0),
			}
			st.hasFlags = true
		}
		return nil

	case ClassMoveWide:
		if d.SF == 1 {
			var val ast.Expression
			var err error
			switch d.Opc {
			case 0:
				val, err = b.instantiate("eval_movn64", []ast.Expression{oakUint("u16", uint64(d.Imm16)), oakUint("u8", uint64(d.HW))}, nil)
			case 2:
				val, err = b.instantiate("eval_movz64", []ast.Expression{oakUint("u16", uint64(d.Imm16)), oakUint("u8", uint64(d.HW))}, nil)
			case 3:
				cur, rErr := st.readX(d.Rd)
				if rErr != nil {
					return rErr
				}
				val, err = b.instantiate("eval_movk64", []ast.Expression{cur, oakUint("u16", uint64(d.Imm16)), oakUint("u8", uint64(d.HW))}, nil)
			}
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		var val ast.Expression
		var err error
		switch d.Opc {
		case 0:
			val, err = b.instantiate("eval_movn32", []ast.Expression{oakUint("u16", uint64(d.Imm16)), oakUint("u8", uint64(d.HW))}, nil)
		case 2:
			val, err = b.instantiate("eval_movz32", []ast.Expression{oakUint("u16", uint64(d.Imm16)), oakUint("u8", uint64(d.HW))}, nil)
		case 3:
			cur, rErr := st.readW(d.Rd)
			if rErr != nil {
				return rErr
			}
			val, err = b.instantiate("eval_movk32", []ast.Expression{cur, oakUint("u16", uint64(d.Imm16)), oakUint("u8", uint64(d.HW))}, nil)
		}
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassBitfield:
		if d.SF == 1 {
			src, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			var val ast.Expression
			switch d.Opc {
			case 0:
				val, err = b.instantiate("eval_sbfm64", []ast.Expression{src, oakUint("u8", uint64(d.Immr)), oakUint("u8", uint64(d.Imms))}, nil)
			case 1:
				dst, rErr := st.readX(d.Rd)
				if rErr != nil {
					return rErr
				}
				val, err = b.instantiate("eval_bfm64", []ast.Expression{dst, src, oakUint("u8", uint64(d.Immr)), oakUint("u8", uint64(d.Imms))}, nil)
			case 2:
				val, err = b.instantiate("eval_ubfm64", []ast.Expression{src, oakUint("u8", uint64(d.Immr)), oakUint("u8", uint64(d.Imms))}, nil)
			}
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		src, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		var val ast.Expression
		switch d.Opc {
		case 0:
			val, err = b.instantiate("eval_sbfm32", []ast.Expression{src, oakUint("u8", uint64(d.Immr)), oakUint("u8", uint64(d.Imms))}, nil)
		case 1:
			dst, rErr := st.readW(d.Rd)
			if rErr != nil {
				return rErr
			}
			val, err = b.instantiate("eval_bfm32", []ast.Expression{dst, src, oakUint("u8", uint64(d.Immr)), oakUint("u8", uint64(d.Imms))}, nil)
		case 2:
			val, err = b.instantiate("eval_ubfm32", []ast.Expression{src, oakUint("u8", uint64(d.Immr)), oakUint("u8", uint64(d.Imms))}, nil)
		}
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassExtract:
		if d.SF == 1 {
			rn, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			rm, err := st.readX(d.Rm)
			if err != nil {
				return err
			}
			val, err := b.instantiate("eval_extr64", []ast.Expression{rn, rm, oakUint("u8", uint64(d.Imms))}, nil)
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		rn, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		rm, err := st.readW(d.Rm)
		if err != nil {
			return err
		}
		val, err := b.instantiate("eval_extr32", []ast.Expression{rn, rm, oakUint("u8", uint64(d.Imms))}, nil)
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassDp2Src:
		fnMap := map[uint8]string{
			2:  "eval_udiv",
			3:  "eval_sdiv",
			8:  "eval_lslv",
			9:  "eval_lsrv",
			10: "eval_asrv",
			11: "eval_rorv",
		}
		base, ok := fnMap[d.Opc]
		if !ok {
			return fmt.Errorf("dp2src opcode %d not mapped", d.Opc)
		}
		if d.SF == 1 {
			rn, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			rm, err := st.readX(d.Rm)
			if err != nil {
				return err
			}
			val, err := b.instantiate(base+"64", []ast.Expression{rn, rm}, nil)
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		rn, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		rm, err := st.readW(d.Rm)
		if err != nil {
			return err
		}
		val, err := b.instantiate(base+"32", []ast.Expression{rn, rm}, nil)
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassDp1Src:
		if d.SF == 1 {
			fnMap := map[uint8]string{
				0: "eval_rbit64",
				1: "eval_rev16_64",
				2: "eval_rev32_64",
				3: "eval_rev64",
				4: "eval_clz64",
				5: "eval_cls64",
			}
			fnName, ok := fnMap[d.Opc]
			if !ok {
				return fmt.Errorf("dp1src64 opcode %d not mapped", d.Opc)
			}
			rn, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			val, err := b.instantiate(fnName, []ast.Expression{rn}, nil)
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		fnMap := map[uint8]string{
			0: "eval_rbit32",
			1: "eval_rev16_32",
			2: "eval_rev32",
			4: "eval_clz32",
			5: "eval_cls32",
		}
		fnName, ok := fnMap[d.Opc]
		if !ok {
			return fmt.Errorf("dp1src32 opcode %d not mapped", d.Opc)
		}
		rn, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		val, err := b.instantiate(fnName, []ast.Expression{rn}, nil)
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassDp3Src:
		if d.SF == 1 {
			var val ast.Expression
			var err error
			switch d.Op31 {
			case 0:
				rn, rErr := st.readX(d.Rn)
				if rErr != nil {
					return rErr
				}
				rm, rErr := st.readX(d.Rm)
				if rErr != nil {
					return rErr
				}
				if d.Ra == 31 && d.O0 == 0 {
					val, err = b.instantiate("eval_mul64", []ast.Expression{rn, rm}, nil)
				} else if d.Ra == 31 && d.O0 == 1 {
					val, err = b.instantiate("eval_mneg64", []ast.Expression{rn, rm}, nil)
				} else {
					ra, aErr := st.readX(d.Ra)
					if aErr != nil {
						return aErr
					}
					if d.O0 == 0 {
						val, err = b.instantiate("eval_madd64", []ast.Expression{rn, rm, ra}, nil)
					} else {
						val, err = b.instantiate("eval_msub64", []ast.Expression{rn, rm, ra}, nil)
					}
				}
			case 1:
				rn, rErr := st.readW(d.Rn)
				if rErr != nil {
					return rErr
				}
				rm, rErr := st.readW(d.Rm)
				if rErr != nil {
					return rErr
				}
				ra, aErr := st.readX(d.Ra)
				if aErr != nil {
					return aErr
				}
				if d.O0 == 0 {
					val, err = b.instantiate("eval_smaddl64", []ast.Expression{rn, rm, ra}, nil)
				} else {
					prod, pErr := b.instantiate("eval_smaddl64", []ast.Expression{rn, rm, oakUint("u64", 0)}, nil)
					if pErr != nil {
						return pErr
					}
					val, err = b.instantiate("eval_sub64", []ast.Expression{ra, prod}, nil)
				}
			case 2:
				rn, rErr := st.readX(d.Rn)
				if rErr != nil {
					return rErr
				}
				rm, rErr := st.readX(d.Rm)
				if rErr != nil {
					return rErr
				}
				val, err = b.instantiate("eval_smulh64", []ast.Expression{rn, rm}, nil)
			case 5:
				rn, rErr := st.readW(d.Rn)
				if rErr != nil {
					return rErr
				}
				rm, rErr := st.readW(d.Rm)
				if rErr != nil {
					return rErr
				}
				ra, aErr := st.readX(d.Ra)
				if aErr != nil {
					return aErr
				}
				if d.O0 == 0 {
					val, err = b.instantiate("eval_umaddl64", []ast.Expression{rn, rm, ra}, nil)
				} else {
					prod, pErr := b.instantiate("eval_umaddl64", []ast.Expression{rn, rm, oakUint("u64", 0)}, nil)
					if pErr != nil {
						return pErr
					}
					val, err = b.instantiate("eval_sub64", []ast.Expression{ra, prod}, nil)
				}
			case 6:
				rn, rErr := st.readX(d.Rn)
				if rErr != nil {
					return rErr
				}
				rm, rErr := st.readX(d.Rm)
				if rErr != nil {
					return rErr
				}
				val, err = b.instantiate("eval_umulh64", []ast.Expression{rn, rm}, nil)
			default:
				return fmt.Errorf("dp3src op31=%d not supported", d.Op31)
			}
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		rn, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		rm, err := st.readW(d.Rm)
		if err != nil {
			return err
		}
		var val ast.Expression
		if d.Ra == 31 && d.O0 == 0 {
			val, err = b.instantiate("eval_mul32", []ast.Expression{rn, rm}, nil)
		} else if d.Ra == 31 && d.O0 == 1 {
			val, err = b.instantiate("eval_mneg32", []ast.Expression{rn, rm}, nil)
		} else {
			ra, aErr := st.readW(d.Ra)
			if aErr != nil {
				return aErr
			}
			if d.O0 == 0 {
				val, err = b.instantiate("eval_madd32", []ast.Expression{rn, rm, ra}, nil)
			} else {
				val, err = b.instantiate("eval_msub32", []ast.Expression{rn, rm, ra}, nil)
			}
		}
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassCondSel:
		if !st.hasFlags {
			return fmt.Errorf("cond_sel without prior flag-setting instruction")
		}
		flagFields := map[string]ast.Expression{
			"f.n": st.flags[0], "f.z": st.flags[1], "f.c": st.flags[2], "f.v": st.flags[3],
		}
		take, err := b.instantiate("cond_holds", []ast.Expression{oakUint("u8", uint64(d.Cond)), oakIdent("f")}, flagFields)
		if err != nil {
			return err
		}
		takeID := b.bind("cond", "Bool", take)
		fnMap := [2][2]string{{"eval_csel", "eval_csinc"}, {"eval_csinv", "eval_csneg"}}
		base := fnMap[d.Op][d.Op2]
		if d.SF == 1 {
			rn, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			rm, err := st.readX(d.Rm)
			if err != nil {
				return err
			}
			val, err := b.instantiate(base+"64", []ast.Expression{rn, rm, takeID}, nil)
			if err != nil {
				return err
			}
			st.writeX(b, d.Rd, val)
			return nil
		}
		rn, err := st.readW(d.Rn)
		if err != nil {
			return err
		}
		rm, err := st.readW(d.Rm)
		if err != nil {
			return err
		}
		val, err := b.instantiate(base+"32", []ast.Expression{rn, rm, takeID}, nil)
		if err != nil {
			return err
		}
		st.writeW(b, d.Rd, val)
		return nil

	case ClassCondCmp:
		if !st.hasFlags {
			return fmt.Errorf("cond_cmp without prior flag-setting instruction")
		}
		flagFields := map[string]ast.Expression{
			"f.n": st.flags[0], "f.z": st.flags[1], "f.c": st.flags[2], "f.v": st.flags[3],
		}
		take, err := b.instantiate("cond_holds", []ast.Expression{oakUint("u8", uint64(d.Cond)), oakIdent("f")}, flagFields)
		if err != nil {
			return err
		}
		takeID := b.bind("ccmp_c", "Bool", take)
		elseFlags, err := b.instantiateFlags("flags_from_nzcv", []ast.Expression{oakUint("u8", uint64(d.NZCV))})
		if err != nil {
			return err
		}
		var thenFlags [4]ast.Expression
		if d.SF == 1 {
			lhs, err := st.readX(d.Rn)
			if err != nil {
				return err
			}
			var rhs ast.Expression
			if d.IsImm == 1 {
				rhs = oakUint("u64", uint64(d.RmImm5))
			} else {
				rhs, err = st.readX(d.RmImm5)
				if err != nil {
					return err
				}
			}
			rhsIn, carry := rhs, oakUint("u32", 0)
			if d.Op == 1 {
				rhsIn = oakPrefix("^", rhs)
				carry = oakUint("u32", 1)
			}
			_, thenFlags, err = b.instantiateAddWithCarry(1, lhs, rhsIn, carry)
			if err != nil {
				return err
			}
		} else {
			lhs, err := st.readW(d.Rn)
			if err != nil {
				return err
			}
			var rhs ast.Expression
			if d.IsImm == 1 {
				rhs = oakUint("u32", uint64(d.RmImm5))
			} else {
				rhs, err = st.readW(d.RmImm5)
				if err != nil {
					return err
				}
			}
			rhsIn, carry := rhs, oakUint("u32", 0)
			if d.Op == 1 {
				rhsIn = oakPrefix("^", rhs)
				carry = oakUint("u32", 1)
			}
			_, thenFlags, err = b.instantiateAddWithCarry(0, lhs, rhsIn, carry)
			if err != nil {
				return err
			}
		}
		for i := 0; i < 4; i++ {
			st.flags[i] = b.bind("ccmp_f", "u32", oakTernary(takeID, thenFlags[i], elseFlags[i]))
		}
		st.hasFlags = true
		return nil

	case ClassLoadStoreUoff:
		if d.Rn != 31 {
			return fmt.Errorf("non-SP memory access %s [x%d, #%d] not supported in scalar frame extractor", d.Mnemonic, d.Rn, d.Imm12)
		}
		widthBytes := 1 << d.Size
		addr := st.spOffset + int64(d.Imm12)<<d.Size
		switch d.Opc {
		case 0: // STR / STRB / STRH
			if d.Size == 3 && d.Rt < 31 && st.savedGP[d.Rt] != "" && st.x[d.Rt] == nil {
				st.storeSaved(addr, st.savedGP[d.Rt], 8)
				return nil
			}
			if d.Size == 3 {
				v, err := st.readX(d.Rt)
				if err != nil {
					return err
				}
				st.storeBytes(b, addr, v, 8)
			} else {
				v, err := st.readW(d.Rt)
				if err != nil {
					return err
				}
				st.storeBytes(b, addr, v, widthBytes)
			}
			return nil
		case 1: // LDR / LDRB / LDRH
			if d.Size == 3 {
				if tag, ok := st.savedFrame[addr]; ok && strings.HasPrefix(tag, "x") {
					if d.Rt < 31 {
						st.x[d.Rt] = nil
						st.w[d.Rt] = nil
						st.savedGP[d.Rt] = tag
					}
					return nil
				}
			}
			loaded, err := st.loadBytes(b, addr, widthBytes)
			if err != nil {
				return err
			}
			if d.Size == 3 {
				st.writeX(b, d.Rt, loaded)
			} else {
				st.writeW(b, d.Rt, loaded)
			}
			return nil
		case 2, 3: // LDRSB / LDRSH / LDRSW
			loaded, err := st.loadBytes(b, addr, widthBytes)
			if err != nil {
				return err
			}
			if d.Opc == 2 { // 64-bit sign-extended
				sxtFn := map[uint8]string{0: "eval_sxtb64", 1: "eval_sxth64", 2: "eval_sxtw64"}[d.Size]
				val, err := b.instantiate(sxtFn, []ast.Expression{oakCast("u64", loaded)}, nil)
				if err != nil {
					return err
				}
				st.writeX(b, d.Rt, val)
			} else { // 32-bit sign-extended
				sxtFn := map[uint8]string{0: "eval_sxtb32", 1: "eval_sxth32"}[d.Size]
				val, err := b.instantiate(sxtFn, []ast.Expression{loaded}, nil)
				if err != nil {
					return err
				}
				st.writeW(b, d.Rt, val)
			}
			return nil
		}
		return fmt.Errorf("unsupported LoadStoreUoff opc=%d", d.Opc)

	case ClassLoadStorePair:
		if d.Rn != 31 {
			return fmt.Errorf("non-SP load/store pair %s not supported in scalar frame extractor", d.Mnemonic)
		}
		scale := uint(2)
		widthBytes := 4
		if d.SF == 1 {
			scale = 3
			widthBytes = 8
		}
		off := signExtend(uint32(d.Imm7), 7) << scale
		addr := st.spOffset + off
		if d.IsLoad == 0 {
			storeOne := func(r uint8, at int64) error {
				if d.SF == 1 && r < 31 && st.savedGP[r] != "" && st.x[r] == nil {
					st.storeSaved(at, st.savedGP[r], 8)
					return nil
				}
				if d.SF == 1 {
					v, err := st.readX(r)
					if err != nil {
						return err
					}
					st.storeBytes(b, at, v, 8)
				} else {
					v, err := st.readW(r)
					if err != nil {
						return err
					}
					st.storeBytes(b, at, v, 4)
				}
				return nil
			}
			if err := storeOne(d.Rt, addr); err != nil {
				return err
			}
			return storeOne(d.Rt2, addr+int64(widthBytes))
		}
		loadOne := func(r uint8, at int64) error {
			if d.SF == 1 {
				if tag, ok := st.savedFrame[at]; ok && strings.HasPrefix(tag, "x") {
					if r < 31 {
						st.x[r] = nil
						st.w[r] = nil
						st.savedGP[r] = tag
					}
					return nil
				}
			}
			v, err := st.loadBytes(b, at, widthBytes)
			if err != nil {
				return err
			}
			if d.SF == 1 {
				st.writeX(b, r, v)
			} else {
				st.writeW(b, r, v)
			}
			return nil
		}
		if err := loadOne(d.Rt, addr); err != nil {
			return err
		}
		return loadOne(d.Rt2, addr+int64(widthBytes))

	case ClassLoadStoreFpUoff:
		if d.Rn != 31 {
			return fmt.Errorf("non-SP FP memory access %s [x%d, #%d] not supported in scalar frame extractor", d.Mnemonic, d.Rn, d.Imm12)
		}
		isQ := d.Size == 0 && d.Opc >= 2
		sh := uint(d.Size & 3)
		if isQ {
			sh = 4
		}
		addr := st.spOffset + int64(d.Imm12)<<sh
		isLoad := (d.Opc & 1) == 1
		if !isLoad {
			switch {
			case isQ:
				lo, err := st.readVLo(d.Rt)
				if err != nil {
					return err
				}
				hi, err := st.readVHi(d.Rt)
				if err != nil {
					return err
				}
				st.storeBytes(b, addr, lo, 8)
				st.storeBytes(b, addr+8, hi, 8)
			case d.Size == 3:
				if st.savedFP[d.Rt] != "" && st.vLo[d.Rt] == nil {
					st.storeSaved(addr, st.savedFP[d.Rt], 8)
					return nil
				}
				v, err := st.readVLo(d.Rt)
				if err != nil {
					return err
				}
				st.storeBytes(b, addr, v, 8)
			case d.Size == 2:
				v, err := st.readVS(d.Rt)
				if err != nil {
					return err
				}
				st.storeBytes(b, addr, v, 4)
			default:
				return fmt.Errorf("unsupported FP store size=%d opc=%d", d.Size, d.Opc)
			}
			return nil
		}
		switch {
		case isQ:
			lo, err := st.loadBytes(b, addr, 8)
			if err != nil {
				return err
			}
			hi, err := st.loadBytes(b, addr+8, 8)
			if err != nil {
				return err
			}
			st.writeV(b, d.Rt, lo, hi)
		case d.Size == 3:
			if tag, ok := st.savedFrame[addr]; ok && strings.HasPrefix(tag, "d") {
				st.clearVecPop(d.Rt)
				st.vLo[d.Rt] = nil
				st.vHi[d.Rt] = nil
				st.vS[d.Rt] = nil
				st.savedFP[d.Rt] = tag
				return nil
			}
			v, err := st.loadBytes(b, addr, 8)
			if err != nil {
				return err
			}
			st.writeD(b, d.Rt, v)
		case d.Size == 2:
			v, err := st.loadBytes(b, addr, 4)
			if err != nil {
				return err
			}
			st.writeS(b, d.Rt, v)
		default:
			return fmt.Errorf("unsupported FP load size=%d opc=%d", d.Size, d.Opc)
		}
		return nil

	case ClassLoadStoreFpPair:
		if d.Rn != 31 {
			return fmt.Errorf("non-SP FP load/store pair %s not supported in scalar frame extractor", d.Mnemonic)
		}
		scale := uint((d.Opc & 3) + 2)
		widthBytes := 1 << scale
		off := signExtend(uint32(d.Imm7), 7) << scale
		addr := st.spOffset + off
		if d.IsLoad == 0 {
			storeFP := func(r uint8, at int64) error {
				switch d.Opc {
				case 0: // S (32-bit)
					v, err := st.readVS(r)
					if err != nil {
						return err
					}
					st.storeBytes(b, at, v, 4)
				case 1: // D (64-bit)
					if st.savedFP[r] != "" && st.vLo[r] == nil {
						st.storeSaved(at, st.savedFP[r], 8)
						return nil
					}
					v, err := st.readVLo(r)
					if err != nil {
						return err
					}
					st.storeBytes(b, at, v, 8)
				case 2: // Q (128-bit)
					lo, err := st.readVLo(r)
					if err != nil {
						return err
					}
					hi, err := st.readVHi(r)
					if err != nil {
						return err
					}
					st.storeBytes(b, at, lo, 8)
					st.storeBytes(b, at+8, hi, 8)
				default:
					return fmt.Errorf("unsupported FP pair store opc=%d", d.Opc)
				}
				return nil
			}
			if err := storeFP(d.Rt, addr); err != nil {
				return err
			}
			return storeFP(d.Rt2, addr+int64(widthBytes))
		}
		loadFP := func(r uint8, at int64) error {
			switch d.Opc {
			case 0: // S
				v, err := st.loadBytes(b, at, 4)
				if err != nil {
					return err
				}
				st.writeS(b, r, v)
			case 1: // D
				if tag, ok := st.savedFrame[at]; ok && strings.HasPrefix(tag, "d") {
					st.clearVecPop(r)
					st.vLo[r] = nil
					st.vHi[r] = nil
					st.vS[r] = nil
					st.savedFP[r] = tag
					return nil
				}
				v, err := st.loadBytes(b, at, 8)
				if err != nil {
					return err
				}
				st.writeD(b, r, v)
			case 2: // Q
				lo, err := st.loadBytes(b, at, 8)
				if err != nil {
					return err
				}
				hi, err := st.loadBytes(b, at+8, 8)
				if err != nil {
					return err
				}
				st.writeV(b, r, lo, hi)
			default:
				return fmt.Errorf("unsupported FP pair load opc=%d", d.Opc)
			}
			return nil
		}
		if err := loadFP(d.Rt, addr); err != nil {
			return err
		}
		return loadFP(d.Rt2, addr+int64(widthBytes))

	case ClassFp1Src:
		switch d.Opc {
		case 4: // fcvt sD, dN
			src, err := st.readVLo(d.Rn)
			if err != nil {
				return err
			}
			val, err := b.instantiate("eval_fcvt_d_to_s", []ast.Expression{src}, nil)
			if err != nil {
				return err
			}
			st.writeS(b, d.Rd, val)
			return nil
		case 5: // fcvt dD, sN
			src, err := st.readVS(d.Rn)
			if err != nil {
				return err
			}
			val, err := b.instantiate("eval_fcvt_s_to_d", []ast.Expression{src}, nil)
			if err != nil {
				return err
			}
			st.writeD(b, d.Rd, val)
			return nil
		}
		fnMap := []string{"eval_fmov", "eval_fabs", "eval_fneg", "eval_fsqrt"}
		if int(d.Opc) >= len(fnMap) {
			return fmt.Errorf("fp1src opc=%d", d.Opc)
		}
		if d.FType == 1 {
			src, err := st.readVLo(d.Rn)
			if err != nil {
				return err
			}
			val, err := b.instantiate(fnMap[d.Opc]+"64", []ast.Expression{src}, nil)
			if err != nil {
				return err
			}
			st.writeD(b, d.Rd, val)
			return nil
		}
		src, err := st.readVS(d.Rn)
		if err != nil {
			return err
		}
		val, err := b.instantiate(fnMap[d.Opc]+"32", []ast.Expression{src}, nil)
		if err != nil {
			return err
		}
		st.writeS(b, d.Rd, val)
		return nil

	case ClassFp2Src:
		fnMap := []string{"eval_fmul", "eval_fdiv", "eval_fadd", "eval_fsub"}
		if d.FType == 1 {
			rn, err := st.readVLo(d.Rn)
			if err != nil {
				return err
			}
			rm, err := st.readVLo(d.Rm)
			if err != nil {
				return err
			}
			val, err := b.instantiate(fnMap[d.Opc]+"64", []ast.Expression{rn, rm}, nil)
			if err != nil {
				return err
			}
			st.writeD(b, d.Rd, val)
			return nil
		}
		rn, err := st.readVS(d.Rn)
		if err != nil {
			return err
		}
		rm, err := st.readVS(d.Rm)
		if err != nil {
			return err
		}
		val, err := b.instantiate(fnMap[d.Opc]+"32", []ast.Expression{rn, rm}, nil)
		if err != nil {
			return err
		}
		st.writeS(b, d.Rd, val)
		return nil

	case ClassFpCmp:
		if d.FType == 1 {
			rn, err := st.readVLo(d.Rn)
			if err != nil {
				return err
			}
			var rm ast.Expression
			if d.IsZero == 1 {
				rm = oakUint("u64", 0)
			} else {
				rm, err = st.readVLo(d.Rm)
				if err != nil {
					return err
				}
			}
			fl, err := b.instantiateFlags("eval_fcmp64", []ast.Expression{rn, rm})
			if err != nil {
				return err
			}
			st.flags = fl
			st.hasFlags = true
			return nil
		}
		rn, err := st.readVS(d.Rn)
		if err != nil {
			return err
		}
		var rm ast.Expression
		if d.IsZero == 1 {
			rm = oakUint("u32", 0)
		} else {
			rm, err = st.readVS(d.Rm)
			if err != nil {
				return err
			}
		}
		fl, err := b.instantiateFlags("eval_fcmp32", []ast.Expression{rn, rm})
		if err != nil {
			return err
		}
		st.flags = fl
		st.hasFlags = true
		return nil

	case ClassFpIntConv:
		switch {
		case d.RMode == 0 && d.Opc == 7: // fmov sD/dD, wN/xN
			if d.SF == 1 {
				src, err := st.readX(d.Rn)
				if err != nil {
					return err
				}
				st.writeD(b, d.Rd, src)
				st.vecScalar64[d.Rd] = src
			} else {
				src, err := st.readW(d.Rn)
				if err != nil {
					return err
				}
				st.writeS(b, d.Rd, src)
				st.vecScalar32[d.Rd] = src
			}
			return nil
		case d.RMode == 0 && d.Opc == 6: // fmov wD/xD, sN/dN
			if d.SF == 1 {
				src, err := st.readVLo(d.Rn)
				if err != nil {
					return err
				}
				st.writeX(b, d.Rd, src)
			} else {
				src, err := st.readVS(d.Rn)
				if err != nil {
					return err
				}
				st.writeW(b, d.Rd, src)
			}
			return nil
		case d.RMode == 0 && (d.Opc == 2 || d.Opc == 3): // scvtf / ucvtf
			prefix := "eval_scvtf"
			if d.Opc == 3 {
				prefix = "eval_ucvtf"
			}
			var src ast.Expression
			var err error
			if d.SF == 1 {
				src, err = st.readX(d.Rn)
			} else {
				src, err = st.readW(d.Rn)
			}
			if err != nil {
				return err
			}
			if d.FType == 1 {
				suffix := "_w_to_d"
				if d.SF == 1 {
					suffix = "_x_to_d"
				}
				val, err := b.instantiate(prefix+suffix, []ast.Expression{src}, nil)
				if err != nil {
					return err
				}
				st.writeD(b, d.Rd, val)
				return nil
			}
			suffix := "_w_to_s"
			if d.SF == 1 {
				suffix = "_x_to_s"
			}
			val, err := b.instantiate(prefix+suffix, []ast.Expression{src}, nil)
			if err != nil {
				return err
			}
			st.writeS(b, d.Rd, val)
			return nil
		case d.RMode == 3 && (d.Opc == 0 || d.Opc == 1): // fcvtzs / fcvtzu
			prefix := "eval_fcvtzs"
			if d.Opc == 1 {
				prefix = "eval_fcvtzu"
			}
			var src ast.Expression
			var err error
			if d.FType == 1 {
				src, err = st.readVLo(d.Rn)
			} else {
				src, err = st.readVS(d.Rn)
			}
			if err != nil {
				return err
			}
			if d.SF == 1 {
				suffix := "_s_to_x"
				if d.FType == 1 {
					suffix = "_d_to_x"
				}
				val, err := b.instantiate(prefix+suffix, []ast.Expression{src}, nil)
				if err != nil {
					return err
				}
				st.writeX(b, d.Rd, val)
				return nil
			}
			suffix := "_s_to_w"
			if d.FType == 1 {
				suffix = "_d_to_w"
			}
			val, err := b.instantiate(prefix+suffix, []ast.Expression{src}, nil)
			if err != nil {
				return err
			}
			st.writeW(b, d.Rd, val)
			return nil
		}
		return fmt.Errorf("unhandled fp_int_conv rmode=%d opc=%d", d.RMode, d.Opc)

	case ClassSimdThreeSame:
		aLo, err := st.readVLo(d.Rn)
		if err != nil {
			return err
		}
		aHi, err := st.readVHi(d.Rn)
		if err != nil {
			return err
		}
		bLo, err := st.readVLo(d.Rm)
		if err != nil {
			return err
		}
		bHi, err := st.readVHi(d.Rm)
		if err != nil {
			return err
		}
		vecFields := map[string]ast.Expression{
			"a.lo": aLo, "a.hi": aHi,
			"b.lo": bLo, "b.hi": bHi,
		}
		var fnName string
		switch {
		case d.Opc == 16 && d.U == 0 && d.Size == 3:
			fnName = "eval_vec_add2d"
		case d.Opc == 3 && d.U == 0 && d.Size == 0:
			fnName = "eval_vec_and"
		case d.Opc == 3 && d.U == 0 && d.Size == 2:
			fnName = "eval_vec_orr"
		case d.Opc == 3 && d.U == 1 && d.Size == 0:
			fnName = "eval_vec_eor"
		case d.Opc == 17 && d.U == 1 && d.Size == 0:
			fnName = "eval_vec_cmeq16b"
		case d.Opc == 13 && d.U == 1 && d.Size == 0:
			fnName = "eval_vec_umin16b"
		case d.Opc == 12 && d.U == 1 && d.Size == 0:
			fnName = "eval_vec_umax16b"
		case d.Opc == 5 && d.U == 1 && d.Size == 0:
			fnName = "eval_vec_uqsub16b"
		}
		if fnName != "" {
			lo, hi, err := b.instantiateVec128(fnName, []ast.Expression{oakIdent("a"), oakIdent("b")}, vecFields)
			if err != nil {
				return err
			}
			if d.Q == 0 {
				hi = oakUint("u64", 0)
			}
			st.writeV(b, d.Rd, lo, hi)
			return nil
		}
		return fmt.Errorf("unhandled simd_three_same opc=%d u=%d size=%d", d.Opc, d.U, d.Size)

	case ClassSimdTwoMisc:
		// CNT vD.{8b,16b}, vN.{8b,16b}
		aLo, err := st.readVLo(d.Rn)
		if err != nil {
			return err
		}
		aHi, err := st.readVHi(d.Rn)
		if err != nil {
			return err
		}
		s32, s64 := st.vecScalar32[d.Rn], st.vecScalar64[d.Rn]
		fnName := "eval_vec_cnt8b"
		if d.Q == 1 {
			fnName = "eval_vec_cnt16b"
		}
		lo, hi, err := b.instantiateVec128(fnName, []ast.Expression{oakIdent("a")}, map[string]ast.Expression{"a.lo": aLo, "a.hi": aHi})
		if err != nil {
			return err
		}
		st.writeV(b, d.Rd, lo, hi)
		if d.Q == 0 {
			st.vecCnt32[d.Rd] = s32
			st.vecCnt64[d.Rd] = s64
		}
		return nil

	case ClassSimdPairwise:
		aLo, err := st.readVLo(d.Rn)
		if err != nil {
			return err
		}
		aHi, err := st.readVHi(d.Rn)
		if err != nil {
			return err
		}
		val, err := b.instantiate("eval_vec_addp2d", []ast.Expression{oakIdent("a")}, map[string]ast.Expression{"a.lo": aLo, "a.hi": aHi})
		if err != nil {
			return err
		}
		st.writeD(b, d.Rd, val)
		return nil

	case ClassSimdAcross:
		aLo, err := st.readVLo(d.Rn)
		if err != nil {
			return err
		}
		aHi, err := st.readVHi(d.Rn)
		if err != nil {
			return err
		}
		c32, c64 := st.vecCnt32[d.Rn], st.vecCnt64[d.Rn]
		vecFields := map[string]ast.Expression{"a.lo": aLo, "a.hi": aHi}
		switch {
		case d.Size == 0 && d.U == 0 && d.Opc == 27: // ADDV bD, vN.{8b,16b}
			if d.Q == 0 && (c32 != nil || c64 != nil) {
				st.clearVecPop(d.Rd)
				st.vLo[d.Rd] = oakUint("u64", 0)
				st.vHi[d.Rd] = oakUint("u64", 0)
				st.vecPop32[d.Rd] = c32
				st.vecPop64[d.Rd] = c64
				return nil
			}
			fnName := "eval_vec_addv8b"
			if d.Q == 1 {
				fnName = "eval_vec_addv16b"
			}
			val, err := b.instantiate(fnName, []ast.Expression{oakIdent("a")}, vecFields)
			if err != nil {
				return err
			}
			st.writeD(b, d.Rd, oakCast("u64", val))
			return nil
		case d.Size == 0 && d.U == 1 && d.Opc == 10: // UMAXV
			fnName := "eval_vec_umaxv8b"
			if d.Q == 1 {
				fnName = "eval_vec_umaxv16b"
			}
			val, err := b.instantiate(fnName, []ast.Expression{oakIdent("a")}, vecFields)
			if err != nil {
				return err
			}
			st.writeD(b, d.Rd, oakCast("u64", val))
			return nil
		case d.Size == 0 && d.U == 1 && d.Opc == 26: // UMINV
			fnName := "eval_vec_uminv8b"
			if d.Q == 1 {
				fnName = "eval_vec_uminv16b"
			}
			val, err := b.instantiate(fnName, []ast.Expression{oakIdent("a")}, vecFields)
			if err != nil {
				return err
			}
			st.writeD(b, d.Rd, oakCast("u64", val))
			return nil
		case d.Size == 0 && d.U == 1 && d.Opc == 3 && d.Q == 1: // UADDLV
			val, err := b.instantiate("eval_vec_uaddlv16b", []ast.Expression{oakIdent("a")}, vecFields)
			if err != nil {
				return err
			}
			st.writeD(b, d.Rd, oakCast("u64", val))
			return nil
		}
		return fmt.Errorf("unhandled simd_across size=%d u=%d opc=%d q=%d", d.Size, d.U, d.Opc, d.Q)

	case ClassSimdCopy:
		switch d.Imm4 {
		case 1: // DUP general
			switch d.Imm5 {
			case 1:
				rn, err := st.readW(d.Rn)
				if err != nil {
					return err
				}
				lo, hi, err := b.instantiateVec128("eval_vec_dup16b", []ast.Expression{rn}, nil)
				if err != nil {
					return err
				}
				if d.Q == 0 {
					hi = oakUint("u64", 0)
				}
				st.writeV(b, d.Rd, lo, hi)
				return nil
			case 4:
				rn, err := st.readW(d.Rn)
				if err != nil {
					return err
				}
				lo, hi, err := b.instantiateVec128("eval_vec_dup4s", []ast.Expression{rn}, nil)
				if err != nil {
					return err
				}
				if d.Q == 0 {
					hi = oakUint("u64", 0)
				}
				st.writeV(b, d.Rd, lo, hi)
				return nil
			case 8:
				rn, err := st.readX(d.Rn)
				if err != nil {
					return err
				}
				lo, hi, err := b.instantiateVec128("eval_vec_dup2d", []ast.Expression{rn}, nil)
				if err != nil {
					return err
				}
				st.writeV(b, d.Rd, lo, hi)
				return nil
			}
		case 7: // UMOV
			if (d.Imm5&1) == 1 && (d.Imm5>>1) == 0 && d.Q == 0 {
				if st.vecPop64[d.Rn] != nil {
					val, err := b.instantiate("eval_cnt64", []ast.Expression{st.vecPop64[d.Rn]}, nil)
					if err != nil {
						return err
					}
					st.writeX(b, d.Rd, val)
					return nil
				}
				if st.vecPop32[d.Rn] != nil {
					val, err := b.instantiate("eval_cnt32", []ast.Expression{st.vecPop32[d.Rn]}, nil)
					if err != nil {
						return err
					}
					st.writeW(b, d.Rd, val)
					return nil
				}
			}
			vLo, err := st.readVLo(d.Rn)
			if err != nil {
				return err
			}
			vHi, err := st.readVHi(d.Rn)
			if err != nil {
				return err
			}
			vecFields := map[string]ast.Expression{"v.lo": vLo, "v.hi": vHi}
			if (d.Imm5 & 1) == 1 {
				idx := d.Imm5 >> 1
				val, err := b.instantiate("eval_vec_umov_b", []ast.Expression{oakIdent("v"), oakUint("u8", uint64(idx))}, vecFields)
				if err != nil {
					return err
				}
				st.writeW(b, d.Rd, val)
				return nil
			}
			if (d.Imm5&15) == 8 && d.Q == 1 {
				idx := d.Imm5 >> 4
				val, err := b.instantiate("eval_vec_umov_d", []ast.Expression{oakIdent("v"), oakUint("u8", uint64(idx))}, vecFields)
				if err != nil {
					return err
				}
				st.writeX(b, d.Rd, val)
				return nil
			}
		}
		return fmt.Errorf("unhandled simd_copy imm4=%d imm5=%d q=%d", d.Imm4, d.Imm5, d.Q)

	case ClassSimdExt:
		nLo, err := st.readVLo(d.Rn)
		if err != nil {
			return err
		}
		nHi, err := st.readVHi(d.Rn)
		if err != nil {
			return err
		}
		mLo, err := st.readVLo(d.Rm)
		if err != nil {
			return err
		}
		mHi, err := st.readVHi(d.Rm)
		if err != nil {
			return err
		}
		fnName := "eval_vec_ext8b"
		if d.Q == 1 {
			fnName = "eval_vec_ext16b"
		}
		lo, hi, err := b.instantiateVec128(fnName, []ast.Expression{oakIdent("n"), oakIdent("m"), oakUint("u8", uint64(d.Imm4))}, map[string]ast.Expression{
			"n.lo": nLo, "n.hi": nHi, "m.lo": mLo, "m.hi": mHi,
		})
		if err != nil {
			return err
		}
		st.writeV(b, d.Rd, lo, hi)
		return nil

	case ClassSimdTbl:
		tLo, err := st.readVLo(d.Rn)
		if err != nil {
			return err
		}
		tHi, err := st.readVHi(d.Rn)
		if err != nil {
			return err
		}
		iLo, err := st.readVLo(d.Rm)
		if err != nil {
			return err
		}
		iHi, err := st.readVHi(d.Rm)
		if err != nil {
			return err
		}
		fnName := "eval_vec_tbl8b"
		if d.Q == 1 {
			fnName = "eval_vec_tbl16b"
		}
		lo, hi, err := b.instantiateVec128(fnName, []ast.Expression{oakIdent("tbl"), oakIdent("idx_v")}, map[string]ast.Expression{
			"tbl.lo": tLo, "tbl.hi": tHi, "idx_v.lo": iLo, "idx_v.hi": iHi,
		})
		if err != nil {
			return err
		}
		st.writeV(b, d.Rd, lo, hi)
		return nil

	case ClassSimdModImm:
		if d.Op == 0 && d.CMode == 14 {
			lo, hi, err := b.instantiateVec128("eval_vec_movi16b", []ast.Expression{oakUint("u8", uint64(d.Imm8))}, nil)
			if err != nil {
				return err
			}
			if d.Q == 0 {
				hi = oakUint("u64", 0)
			}
			st.writeV(b, d.Rd, lo, hi)
			return nil
		}
		return fmt.Errorf("unhandled simd_mod_imm op=%d cmode=%d", d.Op, d.CMode)

	case ClassSimdShiftImm:
		if d.Immh == 1 && d.Opc == 0 {
			vLo, err := st.readVLo(d.Rn)
			if err != nil {
				return err
			}
			vHi, err := st.readVHi(d.Rn)
			if err != nil {
				return err
			}
			shift := 8 - d.Immb
			fnName := "eval_vec_sshr16b"
			if d.U == 1 {
				fnName = "eval_vec_ushr16b"
			}
			lo, hi, err := b.instantiateVec128(fnName, []ast.Expression{oakIdent("v"), oakUint("u8", uint64(shift))}, map[string]ast.Expression{
				"v.lo": vLo, "v.hi": vHi,
			})
			if err != nil {
				return err
			}
			if d.Q == 0 {
				hi = oakUint("u64", 0)
			}
			st.writeV(b, d.Rd, lo, hi)
			return nil
		}
		return fmt.Errorf("unhandled simd_shift_imm immh=%d opc=%d", d.Immh, d.Opc)

	default:
		return fmt.Errorf("unhandled decoded A64 instruction %s (%s, word=%#08x)", d.Mnemonic, d.Class, d.Word)
	}
}

func bindInitialState(sig *ast.FunctionStatement, explicit []RegisterBinding) (*symbolicState, error) {
	st := &symbolicState{}
	// AAPCS64 callee-saved registers: x19..x30 and d8..d15 must be preserved across a call.
	for r := 19; r <= 30; r++ {
		st.savedGP[r] = fmt.Sprintf("x%d", r)
	}
	for r := 8; r <= 15; r++ {
		st.savedFP[r] = fmt.Sprintf("d%d", r)
	}
	paramTypes := make(map[string]string, len(sig.Parameters))
	for _, p := range sig.Parameters {
		paramTypes[p.Name.Value] = strings.TrimSpace(p.Type.String())
	}

	bindOne := func(paramName, typName string, class asm.RegClass, num int) error {
		p := ast.Expression(oakIdent(paramName))
		switch class {
		case asm.ClassX, asm.ClassW:
			if num < 0 || num >= 31 {
				return fmt.Errorf("invalid GP binding register %d for %s", num, paramName)
			}
			switch typName {
			case "u64":
				st.x[num] = p
				st.w[num] = nil
			case "i64":
				st.x[num] = oakCast("u64_bits_i64", p)
				st.w[num] = nil
			case "u32", "rune":
				st.w[num] = p
				st.x[num] = oakCast("u64", p)
			case "i32":
				w32 := oakCast("u32_bits_i32", p)
				st.w[num] = w32
				st.x[num] = oakCast("u64", w32)
			case "u16", "u8", "byte":
				w32 := oakCast("u32", p)
				st.w[num] = w32
				st.x[num] = oakCast("u64", w32)
			case "i16", "i8":
				w32 := oakCast("u32_bits_i32", oakCast("i32", p))
				st.w[num] = w32
				st.x[num] = oakCast("u64", w32)
			case "Bool":
				w32 := oakTernary(p, oakUint("u32", 1), oakUint("u32", 0))
				st.w[num] = w32
				st.x[num] = oakCast("u64", w32)
			default:
				return fmt.Errorf("unsupported integer parameter type %q for %s", typName, paramName)
			}
			return nil
		case asm.ClassV:
			if num < 0 || num >= 32 {
				return fmt.Errorf("invalid vector binding register %d for %s", num, paramName)
			}
			switch typName {
			case "f64":
				st.vLo[num] = oakCast("u64_bits_f64", p)
				st.vHi[num] = oakUint("u64", 0)
			case "f32":
				s := oakCast("u32_bits_f32", p)
				st.vS[num] = s
				st.vLo[num] = oakCast("u64", s)
				st.vHi[num] = oakUint("u64", 0)
			default:
				return fmt.Errorf("unsupported vector parameter type %q for %s", typName, paramName)
			}
			return nil
		default:
			return fmt.Errorf("unsupported register class %v for %s", class, paramName)
		}
	}

	if len(explicit) > 0 {
		for _, eb := range explicit {
			typName, ok := paramTypes[eb.Param]
			if !ok {
				return nil, fmt.Errorf("binding parameter %q not found in signature", eb.Param)
			}
			if err := bindOne(eb.Param, typName, eb.Class, eb.Num); err != nil {
				return nil, err
			}
		}
		return st, nil
	}

	gpIdx, fpIdx := 0, 0
	for _, p := range sig.Parameters {
		typName := strings.TrimSpace(p.Type.String())
		switch typName {
		case "f32", "f64":
			if fpIdx >= 8 {
				return nil, fmt.Errorf("more than 8 AAPCS64 FP parameters not supported")
			}
			if err := bindOne(p.Name.Value, typName, asm.ClassV, fpIdx); err != nil {
				return nil, err
			}
			fpIdx++
		case "u64", "i64":
			if gpIdx >= 8 {
				return nil, fmt.Errorf("more than 8 AAPCS64 GP parameters not supported")
			}
			if err := bindOne(p.Name.Value, typName, asm.ClassX, gpIdx); err != nil {
				return nil, err
			}
			gpIdx++
		case "u32", "i32", "u16", "i16", "u8", "i8", "byte", "rune", "Bool":
			if gpIdx >= 8 {
				return nil, fmt.Errorf("more than 8 AAPCS64 GP parameters not supported")
			}
			if err := bindOne(p.Name.Value, typName, asm.ClassW, gpIdx); err != nil {
				return nil, err
			}
			gpIdx++
		default:
			return nil, fmt.Errorf("unsupported AAPCS64 parameter type %q for %s", typName, p.Name.Value)
		}
	}
	return st, nil
}

func extractReturnValue(st *symbolicState, retType string) (ast.Expression, error) {
	if st.spOffset != 0 {
		return nil, fmt.Errorf("unbalanced stack pointer on return (spOffset=%d)", st.spOffset)
	}
	for r := 19; r <= 30; r++ {
		want := fmt.Sprintf("x%d", r)
		if st.savedGP[r] != want {
			return nil, fmt.Errorf("callee-saved GP register %s clobbered on return (got %q)", want, st.savedGP[r])
		}
	}
	for r := 8; r <= 15; r++ {
		want := fmt.Sprintf("d%d", r)
		if st.savedFP[r] != want {
			return nil, fmt.Errorf("callee-saved FP register %s clobbered on return (got %q)", want, st.savedFP[r])
		}
	}
	switch retType {
	case "u64":
		return st.readX(0)
	case "i64":
		v, err := st.readX(0)
		if err != nil {
			return nil, err
		}
		return oakCast("i64_bits_u64", v), nil
	case "u32", "rune":
		return st.readW(0)
	case "i32":
		v, err := st.readW(0)
		if err != nil {
			return nil, err
		}
		return oakCast("i32_bits_u32", v), nil
	case "u16":
		v, err := st.readW(0)
		if err != nil {
			return nil, err
		}
		return oakCast("u16_trunc_u32", v), nil
	case "i16":
		v, err := st.readW(0)
		if err != nil {
			return nil, err
		}
		return oakCast("i16_trunc_i32", oakCast("i32_bits_u32", v)), nil
	case "u8", "byte":
		v, err := st.readW(0)
		if err != nil {
			return nil, err
		}
		return oakCast("u8_trunc_u32", v), nil
	case "i8":
		v, err := st.readW(0)
		if err != nil {
			return nil, err
		}
		return oakCast("i8_trunc_i32", oakCast("i32_bits_u32", v)), nil
	case "Bool":
		v, err := st.readW(0)
		if err != nil {
			return nil, err
		}
		return oakInfix("!=", oakInfix("&", v, oakUint("u32", 1)), oakUint("u32", 0)), nil
	case "f64":
		v, err := st.readVLo(0)
		if err != nil {
			return nil, err
		}
		return oakCast("f64_bits_u64", v), nil
	case "f32":
		v, err := st.readVS(0)
		if err != nil {
			return nil, err
		}
		return oakCast("f32_bits_u32", v), nil
	default:
		return nil, fmt.Errorf("unsupported return type %q for encoded-word semantics extraction", retType)
	}
}

// ExtractSemantics decodes every 32-bit A64 machine word in `words` through
// `DecodeWord` and constructs an equivalent pure Oak AST expression directly
// from `spec` (`state.oak`, `step.oak`, `fp_neon.oak`).
func ExtractSemantics(spec *Spec, words []uint32, sig *ast.FunctionStatement, bindings ...RegisterBinding) (ast.Expression, error) {
	if spec == nil {
		var err error
		spec, err = Model()
		if err != nil {
			return nil, err
		}
	}
	if len(words) == 0 {
		return nil, fmt.Errorf("empty machine word slice")
	}
	if sig == nil || sig.ReturnType == nil {
		return nil, fmt.Errorf("missing function signature or return type")
	}

	decoded := make([]DecodedInsn, len(words))
	for i, w := range words {
		d, ok := DecodeWord(w)
		if !ok {
			return nil, fmt.Errorf("word[%d]=%#08x failed isa/arm64 decode", i, w)
		}
		decoded[i] = d
	}

	st0, err := bindInitialState(sig, bindings)
	if err != nil {
		return nil, err
	}
	retType := strings.TrimSpace(sig.ReturnType.String())
	reached := make([]bool, len(decoded))
	seq := 0

	var execFrom func(pc int, st *symbolicState, depth int) (*ast.BlockExpression, error)
	execFrom = func(pc int, st *symbolicState, depth int) (*ast.BlockExpression, error) {
		if depth > 64 {
			return nil, fmt.Errorf("branch depth exceeded at word[%d]", pc)
		}
		b := &astBuilder{spec: spec, seq: seq}
		cur := st.clone()
		for pc < len(decoded) {
			reached[pc] = true
			d := decoded[pc]
			switch d.Class {
			case ClassBranchReg:
				// Only canonical AAPCS64 `ret` (`ret x30`, word == 0xD65F03C0) is accepted.
				if d.Opc != 2 || d.Rn != 30 {
					return nil, fmt.Errorf("word[%d]=%#08x: non-canonical branch-register %s x%d (only ret x30 accepted)", pc, d.Word, d.Mnemonic, d.Rn)
				}
				res, err := extractReturnValue(cur, retType)
				if err != nil {
					return nil, fmt.Errorf("word[%d]=%#08x: %w", pc, d.Word, err)
				}
				seq = b.seq
				stmts := append(b.stmts, &ast.ExpressionStatement{Expression: res})
				return &ast.BlockExpression{
					Token: token.Token{Literal: "{"},
					Block: &ast.BlockStatement{Statements: stmts},
				}, nil

			case ClassBranchImm:
				if d.IsLink == 1 {
					return nil, fmt.Errorf("word[%d]=%#08x: bl call not supported in standalone encoded-word verifier", pc, d.Word)
				}
				delta := signExtend(d.Imm26, 26)
				target := pc + int(delta)
				if target <= pc || target >= len(decoded) {
					return nil, fmt.Errorf("word[%d]=%#08x: non-forward or out-of-range branch target %d", pc, d.Word, target)
				}
				pc = target
				continue

			case ClassBranchCond:
				if !cur.hasFlags {
					return nil, fmt.Errorf("word[%d]=%#08x: b.cond without prior flag-setting instruction", pc, d.Word)
				}
				delta := signExtend(d.Imm19, 19)
				target := pc + int(delta)
				if target <= pc || target >= len(decoded) {
					return nil, fmt.Errorf("word[%d]=%#08x: non-forward or out-of-range b.cond target %d", pc, d.Word, target)
				}
				flagFields := map[string]ast.Expression{
					"f.n": cur.flags[0], "f.z": cur.flags[1], "f.c": cur.flags[2], "f.v": cur.flags[3],
				}
				cond, err := b.instantiate("cond_holds", []ast.Expression{oakUint("u8", uint64(d.Cond)), oakIdent("f")}, flagFields)
				if err != nil {
					return nil, err
				}
				condID := b.bind("brcond", "Bool", cond)
				seq = b.seq
				takenBlk, err := execFrom(target, cur, depth+1)
				if err != nil {
					return nil, err
				}
				fallBlk, err := execFrom(pc+1, cur, depth+1)
				if err != nil {
					return nil, err
				}
				stmts := append(b.stmts, &ast.ExpressionStatement{Expression: oakTernary(condID, takenBlk, fallBlk)})
				return &ast.BlockExpression{
					Token: token.Token{Literal: "{"},
					Block: &ast.BlockStatement{Statements: stmts},
				}, nil

			case ClassCompareBranch:
				delta := signExtend(d.Imm19, 19)
				target := pc + int(delta)
				if target <= pc || target >= len(decoded) {
					return nil, fmt.Errorf("word[%d]=%#08x: non-forward or out-of-range %s target %d", pc, d.Word, d.Mnemonic, target)
				}
				var cond ast.Expression
				if d.SF == 1 {
					v, err := cur.readX(d.Rt)
					if err != nil {
						return nil, err
					}
					op := "=="
					if d.IsNZ == 1 {
						op = "!="
					}
					cond = oakInfix(op, v, oakUint("u64", 0))
				} else {
					v, err := cur.readW(d.Rt)
					if err != nil {
						return nil, err
					}
					op := "=="
					if d.IsNZ == 1 {
						op = "!="
					}
					cond = oakInfix(op, v, oakUint("u32", 0))
				}
				condID := b.bind("cbcond", "Bool", cond)
				seq = b.seq
				takenBlk, err := execFrom(target, cur, depth+1)
				if err != nil {
					return nil, err
				}
				fallBlk, err := execFrom(pc+1, cur, depth+1)
				if err != nil {
					return nil, err
				}
				stmts := append(b.stmts, &ast.ExpressionStatement{Expression: oakTernary(condID, takenBlk, fallBlk)})
				return &ast.BlockExpression{
					Token: token.Token{Literal: "{"},
					Block: &ast.BlockStatement{Statements: stmts},
				}, nil

			case ClassTestBranch:
				delta := signExtend(uint32(d.Imm14), 14)
				target := pc + int(delta)
				if target <= pc || target >= len(decoded) {
					return nil, fmt.Errorf("word[%d]=%#08x: non-forward or out-of-range %s target %d", pc, d.Word, d.Mnemonic, target)
				}
				v, err := cur.readX(d.Rt)
				if err != nil {
					return nil, err
				}
				bitVal := oakInfix("&", oakInfix(">>", v, oakUint("u64", uint64(d.BitPos&63))), oakUint("u64", 1))
				op := "=="
				if d.IsNZ == 1 {
					op = "!="
				}
				condID := b.bind("tbcond", "Bool", oakInfix(op, bitVal, oakUint("u64", 0)))
				seq = b.seq
				takenBlk, err := execFrom(target, cur, depth+1)
				if err != nil {
					return nil, err
				}
				fallBlk, err := execFrom(pc+1, cur, depth+1)
				if err != nil {
					return nil, err
				}
				stmts := append(b.stmts, &ast.ExpressionStatement{Expression: oakTernary(condID, takenBlk, fallBlk)})
				return &ast.BlockExpression{
					Token: token.Token{Literal: "{"},
					Block: &ast.BlockStatement{Statements: stmts},
				}, nil

			default:
				if err := b.stepDecoded(cur, d); err != nil {
					return nil, fmt.Errorf("word[%d]=%#08x: %w", pc, d.Word, err)
				}
				pc++
			}
		}
		return nil, fmt.Errorf("control fell off end of %d encoded words without ret", len(decoded))
	}

	body, err := execFrom(0, st0, 0)
	if err != nil {
		return nil, err
	}
	for i, r := range reached {
		if !r {
			return nil, fmt.Errorf("unreachable instruction at word[%d]=%#08x (%s)", i, words[i], decoded[i].Mnemonic)
		}
	}
	return body, nil
}

// VerifyEncodedWords decodes every 32-bit A64 machine word in `words` through
// `isa/arm64`, extracts its semantics directly from `isa/arm64`'s Oak AST
// (`state.oak`, `step.oak`, `fp_neon.oak`), and verifies full-domain equivalence
// against `oakBody` using Oak's bit-level/word-level theorem decider — with
// zero hand-coded Go instruction semantics in the verification path.
func VerifyEncodedWords(name string, words []uint32, sig *ast.FunctionStatement, oakBody ast.Expression) (asm.Verdict, error) {
	spec, err := Model()
	if err != nil {
		return asm.Verdict{Kind: asm.VerdictTrusted, Message: err.Error()}, err
	}
	return VerifyEncodedWordsWith(spec, name, words, sig, oakBody, nil)
}

// VerifyEncodedWordsWith is VerifyEncodedWords with an explicit Spec (allowing
// negative mutation testing against an overlay Spec) and optional callee map /
// explicit register bindings.
func VerifyEncodedWordsWith(
	spec *Spec,
	name string,
	words []uint32,
	sig *ast.FunctionStatement,
	oakBody ast.Expression,
	callees map[string]*ast.FunctionStatement,
	bindings ...RegisterBinding,
) (asm.Verdict, error) {
	if oakBody == nil {
		err := fmt.Errorf("verify %s: nil oakBody", name)
		return asm.Verdict{Kind: asm.VerdictTrusted, Message: err.Error()}, err
	}
	extracted, err := ExtractSemantics(spec, words, sig, bindings...)
	if err != nil {
		return asm.Verdict{
			Kind:    asm.VerdictTrusted,
			Message: fmt.Sprintf("encoded arm64 %s: %v", name, err),
		}, err
	}

	retType := strings.TrimSpace(sig.ReturnType.String())
	var claim ast.Expression
	switch retType {
	case "f32":
		// IEEE bit-pattern equality up to canonical NaN payload (matching
		// asm/verify.go's floatCanonicalNaN rule): exact bits including sign
		// of +/-0.0 and +/-Inf, with any NaN canonicalized to 0x7FC00000.
		lb := oakIdent("__verify_fp_l")
		rb := oakIdent("__verify_fp_r")
		lCanon := oakTernary(
			oakInfix(">", oakInfix("&", lb, oakUint("u32", 0x7FFFFFFF)), oakUint("u32", 0x7F800000)),
			oakUint("u32", 0x7FC00000),
			lb,
		)
		rCanon := oakTernary(
			oakInfix(">", oakInfix("&", rb, oakUint("u32", 0x7FFFFFFF)), oakUint("u32", 0x7F800000)),
			oakUint("u32", 0x7FC00000),
			rb,
		)
		claim = &ast.BlockExpression{
			Token: token.Token{Literal: "{"},
			Block: &ast.BlockStatement{
				Statements: []ast.Statement{
					&ast.VariableDeclaration{Token: token.Token{Literal: lb.Value}, Name: lb, Type: oakIdent("u32"), Value: oakCast("u32_bits_f32", extracted)},
					&ast.VariableDeclaration{Token: token.Token{Literal: rb.Value}, Name: rb, Type: oakIdent("u32"), Value: oakCast("u32_bits_f32", oakBody)},
					&ast.ExpressionStatement{Expression: oakInfix("==", lCanon, rCanon)},
				},
			},
		}
	case "f64":
		lb := oakIdent("__verify_fp_l")
		rb := oakIdent("__verify_fp_r")
		lCanon := oakTernary(
			oakInfix(">", oakInfix("&", lb, oakUint("u64", 0x7FFFFFFFFFFFFFFF)), oakUint("u64", 0x7FF0000000000000)),
			oakUint("u64", 0x7FF8000000000000),
			lb,
		)
		rCanon := oakTernary(
			oakInfix(">", oakInfix("&", rb, oakUint("u64", 0x7FFFFFFFFFFFFFFF)), oakUint("u64", 0x7FF0000000000000)),
			oakUint("u64", 0x7FF8000000000000),
			rb,
		)
		claim = &ast.BlockExpression{
			Token: token.Token{Literal: "{"},
			Block: &ast.BlockStatement{
				Statements: []ast.Statement{
					&ast.VariableDeclaration{Token: token.Token{Literal: lb.Value}, Name: lb, Type: oakIdent("u64"), Value: oakCast("u64_bits_f64", extracted)},
					&ast.VariableDeclaration{Token: token.Token{Literal: rb.Value}, Name: rb, Type: oakIdent("u64"), Value: oakCast("u64_bits_f64", oakBody)},
					&ast.ExpressionStatement{Expression: oakInfix("==", lCanon, rCanon)},
				},
			},
		}
	default:
		claim = oakInfix("==", extracted, oakBody)
	}

	thmSig := &ast.FunctionStatement{
		Token:      sig.Token,
		Name:       oakIdent("__verify_encoded_" + name),
		Parameters: sig.Parameters,
		ReturnType: oakIdent("Bool"),
		Theorem:    true,
		Body:       claim,
	}

	dec := asm.DecideTheorem(thmSig, callees)
	switch dec.Kind {
	case asm.DecisionProven:
		return asm.Verdict{
			Kind:    asm.VerdictProven,
			Message: fmt.Sprintf("encoded arm64 %s (%d words): proven equal to Oak body via isa/arm64 AST (%s)", name, len(words), dec.Message),
		}, nil
	case asm.DecisionRefuted:
		return asm.Verdict{
			Kind:    asm.VerdictMismatch,
			Message: fmt.Sprintf("encoded arm64 %s (%d words) disagrees with Oak body via isa/arm64 AST: %s", name, len(words), dec.Message),
		}, nil
	default:
		return asm.Verdict{
			Kind:    asm.VerdictTrusted,
			Message: fmt.Sprintf("encoded arm64 %s (%d words): undecided via isa/arm64 AST (%s)", name, len(words), dec.Message),
		}, nil
	}
}
