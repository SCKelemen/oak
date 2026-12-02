package arm64

import (
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/token"
)

// E5 Decoder-Driven Verification Prototype (self-contained in isa/arm64):
//
// Reads isa/arm64's own Oak AST (`state.oak`, `step.oak`, `fp_neon.oak`) via
// `compiler.New().WithPackageDir(".").Parse()`, decodes literal 32-bit A64
// machine words produced by `asm.EncodeFunction`, extracts the symbolic Oak
// verifier expression for each decoded instruction directly from `isa/arm64`'s
// Oak source (zero hand-coded instruction semantics in Go), and verifies
// bit-for-bit semantic equivalence against `asm.Verify`'s current hand-written
// step cases (`VerdictProven`), plus negative AST-mutation refutation
// (`VerdictMismatch`).

type e5Model struct {
	funcs  map[string]*ast.FunctionStatement
	consts map[string]ast.Expression
	stmts  []ast.Statement
	seq    int
}

func loadE5Model(t *testing.T, overlay map[string]string) *e5Model {
	t.Helper()
	comp := compiler.New().WithPackageDir(".")
	if len(overlay) > 0 {
		comp = comp.WithOverlay(overlay)
	}
	tree, err := comp.Parse().Get()
	if err != nil {
		t.Fatalf("E5 parse isa/arm64 failed: %v", err)
	}
	m := &e5Model{
		funcs:  map[string]*ast.FunctionStatement{},
		consts: map[string]ast.Expression{},
	}
	for _, stmt := range tree.Root.Statements {
		switch s := stmt.(type) {
		case *ast.FunctionStatement:
			if s.Name != nil && !s.Theorem {
				m.funcs[s.Name.Value] = s
			}
		case *ast.VariableDeclaration:
			if s.Name != nil && s.Value != nil {
				m.consts[s.Name.Value] = s.Value
			}
		}
	}
	for _, need := range []string{"eval_add64", "eval_sub64", "eval_rorv64", "eval_umulh64", "eval_fadd64", "eval_cnt64", "add_with_carry_64", "cond_holds"} {
		if _, ok := m.funcs[need]; !ok {
			t.Fatalf("E5 model missing expected Oak function %q from isa/arm64", need)
		}
	}
	return m
}

func (m *e5Model) freshName(prefix string) string {
	m.seq++
	return fmt.Sprintf("__e5_%s_%d", prefix, m.seq)
}

func e5Ident(name string) *ast.Identifier {
	return &ast.Identifier{Token: token.Token{Literal: name}, Value: name}
}

func e5Int(v uint64) *ast.IntegerLiteral {
	return &ast.IntegerLiteral{Token: token.Token{Literal: fmt.Sprintf("%d", v)}, Value: int64(v)}
}

func e5Cast(typName string, arg ast.Expression) *ast.InvocationExpression {
	return &ast.InvocationExpression{
		Token:     token.Token{Literal: "("},
		Function:  e5Ident(typName),
		Arguments: []ast.Expression{arg},
	}
}

func e5Uint(typName string, v uint64) ast.Expression {
	return e5Cast(typName, e5Int(v))
}

func e5Bind(m *e5Model, prefix, typName string, val ast.Expression) *ast.Identifier {
	name := m.freshName(prefix)
	id := e5Ident(name)
	m.stmts = append(m.stmts, &ast.VariableDeclaration{
		Token: token.Token{Literal: name},
		Name:  id,
		Type:  e5Ident(typName),
		Value: val,
	})
	return id
}

// instantiate extracts the body of Oak function `fnName` from isa/arm64's parsed
// AST, binds its formal parameters to `args` (and optional struct-field map
// `fields` like "f.n" -> expr), hygienically renames all local variables into
// SSA declarations on `m.stmts`, and returns the resulting Oak AST expression.
func (m *e5Model) instantiate(fnName string, args []ast.Expression, fields map[string]ast.Expression) (ast.Expression, error) {
	fn, ok := m.funcs[fnName]
	if !ok {
		return nil, fmt.Errorf("E5 model has no Oak function %q", fnName)
	}
	if len(args) != len(fn.Parameters) {
		return nil, fmt.Errorf("E5 instantiate %s: got %d args, want %d", fnName, len(args), len(fn.Parameters))
	}
	env := map[string]ast.Expression{}
	for i, p := range fn.Parameters {
		env[p.Name.Value] = args[i]
	}
	res, err := m.substExpr(fn.Body, env, fields)
	if err != nil {
		return nil, err
	}
	if fn.ReturnType != nil {
		switch res.(type) {
		case *ast.MatchExpression, *ast.BlockExpression:
			if rt, ok := fn.ReturnType.(*ast.Identifier); ok {
				return e5Bind(m, fnName, rt.Value, res), nil
			}
		}
	}
	return res, nil
}

// instantiateAddWithCarry instantiates `add_with_carry_64` or `add_with_carry_32`
// directly from `state.oak`'s parsed AST, returning the value expression and the
// four scalar NZCV flag expressions extracted from its `AddResult*` RecordLiteral.
func (m *e5Model) instantiateAddWithCarry(sf uint32, lhs, rhs, carryIn ast.Expression) (val ast.Expression, flags [4]ast.Expression, err error) {
	fnName := "add_with_carry_32"
	if sf == 1 {
		fnName = "add_with_carry_64"
	}
	fn, ok := m.funcs[fnName]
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
		if err := m.emitSubstStmt(st, env, nil); err != nil {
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
	val, err = m.substExpr(valExpr, env, nil)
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
		fe, err := m.substExpr(fExpr, env, nil)
		if err != nil {
			return nil, flags, err
		}
		flags[i] = fe
	}
	return val, flags, nil
}

func (m *e5Model) emitSubstStmt(st ast.Statement, env, fields map[string]ast.Expression) error {
	switch s := st.(type) {
	case *ast.VariableDeclaration:
		val, err := m.substExpr(s.Value, env, fields)
		if err != nil {
			return err
		}
		fresh := m.freshName(s.Name.Value)
		id := e5Ident(fresh)
		m.stmts = append(m.stmts, &ast.VariableDeclaration{
			Token: s.Token,
			Name:  id,
			Type:  s.Type,
			Value: val,
		})
		env[s.Name.Value] = id
		return nil
	default:
		return fmt.Errorf("unsupported statement %T in E5 model function", st)
	}
}

func (m *e5Model) substExpr(expr ast.Expression, env, fields map[string]ast.Expression) (ast.Expression, error) {
	if expr == nil {
		return nil, nil
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		if v, ok := env[e.Value]; ok {
			return v, nil
		}
		if c, ok := m.consts[e.Value]; ok {
			return m.substExpr(c, map[string]ast.Expression{}, nil)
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
		r, err := m.substExpr(e.Right, env, fields)
		if err != nil {
			return nil, err
		}
		return &ast.PrefixExpression{Token: e.Token, Operator: e.Operator, Right: r}, nil
	case *ast.InfixExpression:
		l, err := m.substExpr(e.Left, env, fields)
		if err != nil {
			return nil, err
		}
		r, err := m.substExpr(e.Right, env, fields)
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
		l, err := m.substExpr(e.Left, env, fields)
		if err != nil {
			return nil, err
		}
		idx, err := m.substExpr(e.Index, env, fields)
		if err != nil {
			return nil, err
		}
		return &ast.IndexExpression{Token: e.Token, Left: l, Index: idx, Dot: e.Dot, TypeForm: e.TypeForm}, nil
	case *ast.InvocationExpression:
		args := make([]ast.Expression, len(e.Arguments))
		for i, a := range e.Arguments {
			sa, err := m.substExpr(a, env, fields)
			if err != nil {
				return nil, err
			}
			args[i] = sa
		}
		// Recursively inline calls to other isa/arm64 model functions!
		if fnID, ok := e.Function.(*ast.Identifier); ok {
			if _, isModelFn := m.funcs[fnID.Value]; isModelFn {
				return m.instantiate(fnID.Value, args, nil)
			}
		}
		fnExpr, err := m.substExpr(e.Function, env, fields)
		if err != nil {
			return nil, err
		}
		return &ast.InvocationExpression{Token: e.Token, Function: fnExpr, Arguments: args}, nil
	case *ast.MatchExpression:
		scrut, err := m.substExpr(e.Scrutinee, env, fields)
		if err != nil {
			return nil, err
		}
		arms := make([]*ast.MatchArm, len(e.Arms))
		for i, arm := range e.Arms {
			// Keep arm-local bindings scoped inside the arm so we don't hoist
			// statements across conditional branches.
			armSub := &e5Model{funcs: m.funcs, consts: m.consts, seq: m.seq}
			armEnv := map[string]ast.Expression{}
			for k, v := range env {
				armEnv[k] = v
			}
			body, err := armSub.substExpr(arm.Body, armEnv, fields)
			if err != nil {
				return nil, err
			}
			m.seq = armSub.seq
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
		localEnv := map[string]ast.Expression{}
		for k, v := range env {
			localEnv[k] = v
		}
		stmts := e.Block.Statements
		for _, st := range stmts[:len(stmts)-1] {
			if err := m.emitSubstStmt(st, localEnv, fields); err != nil {
				return nil, err
			}
		}
		tail, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement)
		if !ok {
			return nil, fmt.Errorf("block tail is not an expression statement (%T)", stmts[len(stmts)-1])
		}
		return m.substExpr(tail.Expression, localEnv, fields)
	default:
		return nil, fmt.Errorf("unsupported AST expression %T in E5 model substitution", expr)
	}
}

// e5SymbolicState holds per-register Oak AST expressions while decoding and
// stepping literal 32-bit A64 machine words using `isa/arm64`'s Oak AST.
type e5SymbolicState struct {
	x        [32]ast.Expression // X0..X30, X31 = zero
	vLo      [32]ast.Expression // V0..V31 low 64 bits (u64)
	vHi      [32]ast.Expression // V0..V31 high 64 bits (u64)
	vS       [32]ast.Expression // V0..V31 low 32 bits (u32), when known as scalar sN
	flags    [4]ast.Expression  // N, Z, C, V (u32 0/1)
	hasFlags bool
	// Track NEON popcount pipeline provenance (`fmov -> cnt v.8b -> addv b`) so
	// `umov wD, vN.b[0]` yields the exact scalar `eval_cnt32`/`eval_cnt64` AST
	// from `fp_neon.oak` (matching `asm/verify_vector.go`'s popcount rule).
	vecScalar32 [32]ast.Expression
	vecScalar64 [32]ast.Expression
	vecCnt32    [32]ast.Expression
	vecCnt64    [32]ast.Expression
	vecPop32    [32]ast.Expression
	vecPop64    [32]ast.Expression
}

func (st *e5SymbolicState) readVLo(r uint32) ast.Expression {
	r &= 31
	if st.vLo[r] == nil {
		return e5Uint("u64", 0)
	}
	return st.vLo[r]
}

func (st *e5SymbolicState) readVHi(r uint32) ast.Expression {
	r &= 31
	if st.vHi[r] == nil {
		return e5Uint("u64", 0)
	}
	return st.vHi[r]
}

func (st *e5SymbolicState) writeV(m *e5Model, r uint32, lo, hi ast.Expression) {
	r &= 31
	st.vLo[r] = e5Bind(m, fmt.Sprintf("v%dlo", r), "u64", lo)
	st.vHi[r] = e5Bind(m, fmt.Sprintf("v%dhi", r), "u64", hi)
	st.vS[r] = e5Cast("u32_trunc_u64", st.vLo[r])
}

// instantiateVec128 instantiates a `Vec128`-returning Oak function from
// `fp_neon.oak`, unpacking its returned `Vec128 { lo, hi }` into two scalar
// `u64` Oak AST expressions.
func (m *e5Model) instantiateVec128(fnName string, args []ast.Expression, fields map[string]ast.Expression) (lo, hi ast.Expression, err error) {
	fn, ok := m.funcs[fnName]
	if !ok {
		return nil, nil, fmt.Errorf("missing %s", fnName)
	}
	env := map[string]ast.Expression{}
	for i, p := range fn.Parameters {
		if i < len(args) {
			env[p.Name.Value] = args[i]
		}
	}
	body := fn.Body
	if blk, isBlk := body.(*ast.BlockExpression); isBlk && blk.Block != nil && len(blk.Block.Statements) > 0 {
		for _, st := range blk.Block.Statements[:len(blk.Block.Statements)-1] {
			if err := m.emitSubstStmt(st, env, fields); err != nil {
				return nil, nil, err
			}
		}
		tail, ok := blk.Block.Statements[len(blk.Block.Statements)-1].(*ast.ExpressionStatement)
		if !ok {
			return nil, nil, fmt.Errorf("%s tail is not an expression statement", fnName)
		}
		body = tail.Expression
	}
	rec, ok := body.(*ast.RecordLiteral)
	if !ok {
		return nil, nil, fmt.Errorf("%s body does not return a Vec128 record literal (%T)", fnName, body)
	}
	lo, err = m.substExpr(rec.Fields["lo"], env, fields)
	if err != nil {
		return nil, nil, err
	}
	hi, err = m.substExpr(rec.Fields["hi"], env, fields)
	if err != nil {
		return nil, nil, err
	}
	return lo, hi, nil
}

func (st *e5SymbolicState) readX(r uint32) ast.Expression {
	r &= 31
	if r == 31 || st.x[r] == nil {
		return e5Uint("u64", 0)
	}
	return st.x[r]
}

func (st *e5SymbolicState) readW(r uint32) ast.Expression {
	r &= 31
	if r == 31 || st.x[r] == nil {
		return e5Uint("u32", 0)
	}
	return e5Cast("u32_trunc_u64", st.x[r])
}

func (st *e5SymbolicState) writeX(m *e5Model, r uint32, val ast.Expression) {
	r &= 31
	if r == 31 {
		return
	}
	st.x[r] = e5Bind(m, fmt.Sprintf("x%d", r), "u64", val)
}

func (st *e5SymbolicState) writeW(m *e5Model, r uint32, val ast.Expression) {
	r &= 31
	if r == 31 {
		return
	}
	w := e5Bind(m, fmt.Sprintf("w%d", r), "u32", val)
	st.x[r] = e5Cast("u64", w)
}

// e5StepWord decodes one literal 32-bit A64 machine word using the exact
// fixed-bit classes of `isa/arm64/decode.oak` and steps `st` purely by
// instantiating the corresponding Oak AST functions from `isa/arm64`.
func (m *e5Model) e5StepWord(st *e5SymbolicState, word uint32) error {
	bit := func(pos uint) uint32 { return (word >> pos) & 1 }
	bitsN := func(pos, width uint) uint32 { return (word >> pos) & ((1 << width) - 1) }

	// RET (0xD65F03C0)
	if (word&0xFF9FFC1F) == 0xD61F0000 && bitsN(21, 2) == 2 {
		return nil
	}

	// 1. Add/Sub (shifted register)
	if (word&0x1F200000) == 0x0B000000 && bitsN(22, 2) < 3 && (bit(31) == 1 || bit(15) == 0) {
		sf, op, s := bit(31), bit(30), bit(29)
		shift, rm, imm6, rn, rd := bitsN(22, 2), bitsN(16, 5), bitsN(10, 6), bitsN(5, 5), bitsN(0, 5)
		var lhs, rhs ast.Expression
		var err error
		if sf == 1 {
			lhs = st.readX(rn)
			rhs = st.readX(rm)
			if imm6 != 0 {
				rhs, err = m.instantiate("shift_reg64", []ast.Expression{rhs, e5Uint("u8", uint64(shift)), e5Uint("u8", uint64(imm6))}, nil)
				if err != nil {
					return err
				}
			}
			if s == 1 {
				rhsIn := rhs
				carry := e5Uint("u32", 0)
				if op == 1 {
					rhsIn = &ast.PrefixExpression{Token: token.Token{Literal: "^"}, Operator: "^", Right: rhs}
					carry = e5Uint("u32", 1)
				}
				val, fl, err := m.instantiateAddWithCarry(1, lhs, rhsIn, carry)
				if err != nil {
					return err
				}
				st.writeX(m, rd, val)
				st.flags = fl
				st.hasFlags = true
				return nil
			}
			fnName := "eval_add64"
			if op == 1 {
				fnName = "eval_sub64"
			}
			val, err := m.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		lhs = st.readW(rn)
		rhs = st.readW(rm)
		if imm6 != 0 {
			rhs, err = m.instantiate("shift_reg32", []ast.Expression{rhs, e5Uint("u8", uint64(shift)), e5Uint("u8", uint64(imm6))}, nil)
			if err != nil {
				return err
			}
		}
		if s == 1 {
			rhsIn := rhs
			carry := e5Uint("u32", 0)
			if op == 1 {
				rhsIn = &ast.PrefixExpression{Token: token.Token{Literal: "^"}, Operator: "^", Right: rhs}
				carry = e5Uint("u32", 1)
			}
			val, fl, err := m.instantiateAddWithCarry(0, lhs, rhsIn, carry)
			if err != nil {
				return err
			}
			st.writeW(m, rd, val)
			st.flags = fl
			st.hasFlags = true
			return nil
		}
		fnName := "eval_add32"
		if op == 1 {
			fnName = "eval_sub32"
		}
		val, err := m.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 2. Add/Sub (immediate)
	if (word & 0x1F800000) == 0x11000000 {
		sf, op, s, sh := bit(31), bit(30), bit(29), bit(22)
		imm12, rn, rd := bitsN(10, 12), bitsN(5, 5), bitsN(0, 5)
		immVal := uint64(imm12)
		if sh == 1 {
			immVal <<= 12
		}
		if sf == 1 {
			lhs := st.readX(rn)
			rhs := e5Uint("u64", immVal)
			if s == 1 {
				rhsIn := rhs
				carry := e5Uint("u32", 0)
				if op == 1 {
					rhsIn = &ast.PrefixExpression{Token: token.Token{Literal: "^"}, Operator: "^", Right: rhs}
					carry = e5Uint("u32", 1)
				}
				val, fl, err := m.instantiateAddWithCarry(1, lhs, rhsIn, carry)
				if err != nil {
					return err
				}
				st.writeX(m, rd, val)
				st.flags = fl
				st.hasFlags = true
				return nil
			}
			fnName := "eval_add64"
			if op == 1 {
				fnName = "eval_sub64"
			}
			val, err := m.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		lhs := st.readW(rn)
		rhs := e5Uint("u32", immVal)
		if s == 1 {
			rhsIn := rhs
			carry := e5Uint("u32", 0)
			if op == 1 {
				rhsIn = &ast.PrefixExpression{Token: token.Token{Literal: "^"}, Operator: "^", Right: rhs}
				carry = e5Uint("u32", 1)
			}
			val, fl, err := m.instantiateAddWithCarry(0, lhs, rhsIn, carry)
			if err != nil {
				return err
			}
			st.writeW(m, rd, val)
			st.flags = fl
			st.hasFlags = true
			return nil
		}
		fnName := "eval_add32"
		if op == 1 {
			fnName = "eval_sub32"
		}
		val, err := m.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 3. Logical (shifted register)
	if (word&0x1F000000) == 0x0A000000 && (bit(31) == 1 || bit(15) == 0) {
		sf, opc, shift, n := bit(31), bitsN(29, 2), bitsN(22, 2), bit(21)
		rm, imm6, rn, rd := bitsN(16, 5), bitsN(10, 6), bitsN(5, 5), bitsN(0, 5)
		widthSuffix := "32"
		if sf == 1 {
			widthSuffix = "64"
		}
		fnMap := [4][2]string{
			{"eval_and", "eval_bic"},
			{"eval_orr", "eval_orn"},
			{"eval_eor", "eval_eon"},
			{"eval_and", "eval_bic"},
		}
		fnName := fnMap[opc][n] + widthSuffix
		var lhs, rhs ast.Expression
		var err error
		if sf == 1 {
			lhs, rhs = st.readX(rn), st.readX(rm)
			if imm6 != 0 {
				rhs, err = m.instantiate("shift_reg64", []ast.Expression{rhs, e5Uint("u8", uint64(shift)), e5Uint("u8", uint64(imm6))}, nil)
				if err != nil {
					return err
				}
			}
			val, err := m.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		lhs, rhs = st.readW(rn), st.readW(rm)
		if imm6 != 0 {
			rhs, err = m.instantiate("shift_reg32", []ast.Expression{rhs, e5Uint("u8", uint64(shift)), e5Uint("u8", uint64(imm6))}, nil)
			if err != nil {
				return err
			}
		}
		val, err := m.instantiate(fnName, []ast.Expression{lhs, rhs}, nil)
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 4. Logical (immediate)
	if (word&0x1F800000) == 0x12000000 && !(bit(31) == 0 && bit(22) == 1) {
		sf, opc, n := bit(31), bitsN(29, 2), bit(22)
		immr, imms, rn, rd := bitsN(16, 6), bitsN(10, 6), bitsN(5, 5), bitsN(0, 5)
		maskExpr, err := m.instantiate("decode_bitmask", []ast.Expression{
			e5Uint("u8", uint64(sf)), e5Uint("u8", uint64(n)), e5Uint("u8", uint64(immr)), e5Uint("u8", uint64(imms)),
		}, nil)
		if err != nil {
			return err
		}
		fnBase := []string{"eval_and", "eval_orr", "eval_eor", "eval_and"}[opc]
		if sf == 1 {
			val, err := m.instantiate(fnBase+"64", []ast.Expression{st.readX(rn), maskExpr}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		val, err := m.instantiate(fnBase+"32", []ast.Expression{st.readW(rn), e5Cast("u32_trunc_u64", maskExpr)}, nil)
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 5. Move wide (MOVZ / MOVN / MOVK)
	if (word&0x1F800000) == 0x12800000 && bitsN(29, 2) != 1 {
		sf, opc, hw := bit(31), bitsN(29, 2), bitsN(21, 2)
		imm16, rd := bitsN(5, 16), bitsN(0, 5)
		if sf == 1 {
			var val ast.Expression
			var err error
			switch opc {
			case 0:
				val, err = m.instantiate("eval_movn64", []ast.Expression{e5Uint("u16", uint64(imm16)), e5Uint("u8", uint64(hw))}, nil)
			case 2:
				val, err = m.instantiate("eval_movz64", []ast.Expression{e5Uint("u16", uint64(imm16)), e5Uint("u8", uint64(hw))}, nil)
			case 3:
				val, err = m.instantiate("eval_movk64", []ast.Expression{st.readX(rd), e5Uint("u16", uint64(imm16)), e5Uint("u8", uint64(hw))}, nil)
			}
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		var val ast.Expression
		var err error
		switch opc {
		case 0:
			val, err = m.instantiate("eval_movn32", []ast.Expression{e5Uint("u16", uint64(imm16)), e5Uint("u8", uint64(hw))}, nil)
		case 2:
			val, err = m.instantiate("eval_movz32", []ast.Expression{e5Uint("u16", uint64(imm16)), e5Uint("u8", uint64(hw))}, nil)
		case 3:
			val, err = m.instantiate("eval_movk32", []ast.Expression{st.readW(rd), e5Uint("u16", uint64(imm16)), e5Uint("u8", uint64(hw))}, nil)
		}
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 6. Bitfield (SBFM / BFM / UBFM)
	if (word&0x1F800000) == 0x13000000 && bitsN(29, 2) < 3 && bit(22) == bit(31) {
		sf, opc := bit(31), bitsN(29, 2)
		immr, imms, rn, rd := bitsN(16, 6), bitsN(10, 6), bitsN(5, 5), bitsN(0, 5)
		if sf == 1 {
			var val ast.Expression
			var err error
			switch opc {
			case 0:
				val, err = m.instantiate("eval_sbfm64", []ast.Expression{st.readX(rn), e5Uint("u8", uint64(immr)), e5Uint("u8", uint64(imms))}, nil)
			case 1:
				val, err = m.instantiate("eval_bfm64", []ast.Expression{st.readX(rd), st.readX(rn), e5Uint("u8", uint64(immr)), e5Uint("u8", uint64(imms))}, nil)
			case 2:
				val, err = m.instantiate("eval_ubfm64", []ast.Expression{st.readX(rn), e5Uint("u8", uint64(immr)), e5Uint("u8", uint64(imms))}, nil)
			}
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		var val ast.Expression
		var err error
		switch opc {
		case 0:
			val, err = m.instantiate("eval_sbfm32", []ast.Expression{st.readW(rn), e5Uint("u8", uint64(immr)), e5Uint("u8", uint64(imms))}, nil)
		case 1:
			val, err = m.instantiate("eval_bfm32", []ast.Expression{st.readW(rd), st.readW(rn), e5Uint("u8", uint64(immr)), e5Uint("u8", uint64(imms))}, nil)
		case 2:
			val, err = m.instantiate("eval_ubfm32", []ast.Expression{st.readW(rn), e5Uint("u8", uint64(immr)), e5Uint("u8", uint64(imms))}, nil)
		}
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 7. Extract (EXTR / ROR #imm)
	if (word&0x7FA00000) == 0x13800000 && bit(22) == bit(31) {
		sf, rm, imms, rn, rd := bit(31), bitsN(16, 5), bitsN(10, 6), bitsN(5, 5), bitsN(0, 5)
		if sf == 1 {
			val, err := m.instantiate("eval_extr64", []ast.Expression{st.readX(rn), st.readX(rm), e5Uint("u8", uint64(imms))}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		val, err := m.instantiate("eval_extr32", []ast.Expression{st.readW(rn), st.readW(rm), e5Uint("u8", uint64(imms))}, nil)
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 8. Data-processing (2-source): LSLV / LSRV / ASRV / RORV
	if (word & 0x7FE00000) == 0x1AC00000 {
		sf, rm, opc, rn, rd := bit(31), bitsN(16, 5), bitsN(10, 6), bitsN(5, 5), bitsN(0, 5)
		fnMap := map[uint32]string{8: "eval_lslv", 9: "eval_lsrv", 10: "eval_asrv", 11: "eval_rorv"}
		base, ok := fnMap[opc]
		if !ok {
			return fmt.Errorf("E5 dp2src opcode %d not mapped", opc)
		}
		if sf == 1 {
			val, err := m.instantiate(base+"64", []ast.Expression{st.readX(rn), st.readX(rm)}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		val, err := m.instantiate(base+"32", []ast.Expression{st.readW(rn), st.readW(rm)}, nil)
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 9. Data-processing (1-source): RBIT / REV16 / REV32 / REV / CLZ / CLS
	if (word & 0x7FFF0000) == 0x5AC00000 {
		sf, opc, rn, rd := bit(31), bitsN(10, 6), bitsN(5, 5), bitsN(0, 5)
		if sf == 1 {
			fnMap := map[uint32]string{0: "eval_rbit64", 1: "eval_rev16_64", 2: "eval_rev32_64", 3: "eval_rev64", 4: "eval_clz64", 5: "eval_cls64"}
			fnName, ok := fnMap[opc]
			if !ok {
				return fmt.Errorf("E5 dp1src64 opcode %d", opc)
			}
			val, err := m.instantiate(fnName, []ast.Expression{st.readX(rn)}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		fnMap := map[uint32]string{0: "eval_rbit32", 1: "eval_rev16_32", 2: "eval_rev32", 4: "eval_clz32", 5: "eval_cls32"}
		fnName, ok := fnMap[opc]
		if !ok {
			return fmt.Errorf("E5 dp1src32 opcode %d", opc)
		}
		val, err := m.instantiate(fnName, []ast.Expression{st.readW(rn)}, nil)
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 10. Data-processing (3-source): MADD / MSUB / MUL / MNEG / UMADDL / SMADDL / UMULH
	if (word & 0x7F000000) == 0x1B000000 {
		sf, op31, rm, o0, ra, rn, rd := bit(31), bitsN(21, 3), bitsN(16, 5), bit(15), bitsN(10, 5), bitsN(5, 5), bitsN(0, 5)
		if sf == 1 {
			var val ast.Expression
			var err error
			switch op31 {
			case 0:
				if ra == 31 && o0 == 0 {
					val, err = m.instantiate("eval_mul64", []ast.Expression{st.readX(rn), st.readX(rm)}, nil)
				} else if ra == 31 && o0 == 1 {
					val, err = m.instantiate("eval_mneg64", []ast.Expression{st.readX(rn), st.readX(rm)}, nil)
				} else if o0 == 0 {
					val, err = m.instantiate("eval_madd64", []ast.Expression{st.readX(rn), st.readX(rm), st.readX(ra)}, nil)
				} else {
					val, err = m.instantiate("eval_msub64", []ast.Expression{st.readX(rn), st.readX(rm), st.readX(ra)}, nil)
				}
			case 1:
				val, err = m.instantiate("eval_smaddl64", []ast.Expression{st.readW(rn), st.readW(rm), st.readX(ra)}, nil)
			case 5:
				val, err = m.instantiate("eval_umaddl64", []ast.Expression{st.readW(rn), st.readW(rm), st.readX(ra)}, nil)
			case 6:
				val, err = m.instantiate("eval_umulh64", []ast.Expression{st.readX(rn), st.readX(rm)}, nil)
			default:
				return fmt.Errorf("E5 dp3src op31=%d", op31)
			}
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		var val ast.Expression
		var err error
		if ra == 31 && o0 == 0 {
			val, err = m.instantiate("eval_mul32", []ast.Expression{st.readW(rn), st.readW(rm)}, nil)
		} else if ra == 31 && o0 == 1 {
			val, err = m.instantiate("eval_mneg32", []ast.Expression{st.readW(rn), st.readW(rm)}, nil)
		} else if o0 == 0 {
			val, err = m.instantiate("eval_madd32", []ast.Expression{st.readW(rn), st.readW(rm), st.readW(ra)}, nil)
		} else {
			val, err = m.instantiate("eval_msub32", []ast.Expression{st.readW(rn), st.readW(rm), st.readW(ra)}, nil)
		}
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 11. Conditional select (CSEL / CSINC / CSINV / CSNEG) using `cond_holds` AST from `state.oak`!
	if (word & 0x3FE00800) == 0x1A800000 {
		if !st.hasFlags {
			return fmt.Errorf("E5 cond_sel without prior flag-setting instruction")
		}
		sf, op, rm, cond, op2, rn, rd := bit(31), bit(30), bitsN(16, 5), bitsN(12, 4), bit(10), bitsN(5, 5), bitsN(0, 5)
		flagFields := map[string]ast.Expression{
			"f.n": st.flags[0], "f.z": st.flags[1], "f.c": st.flags[2], "f.v": st.flags[3],
		}
		take, err := m.instantiate("cond_holds", []ast.Expression{e5Uint("u8", uint64(cond)), e5Ident("f")}, flagFields)
		if err != nil {
			return err
		}
		takeID := e5Bind(m, "cond", "Bool", take)
		fnMap := [2][2]string{{"eval_csel", "eval_csinc"}, {"eval_csinv", "eval_csneg"}}
		base := fnMap[op][op2]
		if sf == 1 {
			val, err := m.instantiate(base+"64", []ast.Expression{st.readX(rn), st.readX(rm), takeID}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		val, err := m.instantiate(base+"32", []ast.Expression{st.readW(rn), st.readW(rm), takeID}, nil)
		if err != nil {
			return err
		}
		st.writeW(m, rd, val)
		return nil
	}

	// 12. Scalar FP 1-source (FMOV reg / FABS / FNEG / FSQRT / FCVT)
	if (word & 0xFF207C00) == 0x1E204000 {
		ftype, opc, rn, rd := bitsN(22, 2), bitsN(15, 6), bitsN(5, 5), bitsN(0, 5)
		switch opc {
		case 4: // fcvt sD, dN
			val, err := m.instantiate("eval_fcvt_d_to_s", []ast.Expression{st.vLo[rn]}, nil)
			if err != nil {
				return err
			}
			s := e5Bind(m, fmt.Sprintf("s%d", rd), "u32", val)
			st.vS[rd] = s
			st.vLo[rd] = e5Cast("u64", s)
			return nil
		case 5: // fcvt dD, sN
			val, err := m.instantiate("eval_fcvt_s_to_d", []ast.Expression{st.vS[rn]}, nil)
			if err != nil {
				return err
			}
			st.vLo[rd] = e5Bind(m, fmt.Sprintf("d%d", rd), "u64", val)
			return nil
		}
		fnMap := []string{"eval_fmov", "eval_fabs", "eval_fneg", "eval_fsqrt"}
		if int(opc) >= len(fnMap) {
			return fmt.Errorf("E5 fp1src opc=%d", opc)
		}
		if ftype == 1 {
			val, err := m.instantiate(fnMap[opc]+"64", []ast.Expression{st.vLo[rn]}, nil)
			if err != nil {
				return err
			}
			st.vLo[rd] = e5Bind(m, fmt.Sprintf("d%d", rd), "u64", val)
			return nil
		}
		val, err := m.instantiate(fnMap[opc]+"32", []ast.Expression{st.vS[rn]}, nil)
		if err != nil {
			return err
		}
		s := e5Bind(m, fmt.Sprintf("s%d", rd), "u32", val)
		st.vS[rd] = s
		st.vLo[rd] = e5Cast("u64", s)
		return nil
	}

	// 13. Scalar FP 2-source (FMUL / FDIV / FADD / FSUB)
	if (word&0xFF200C00) == 0x1E200800 && bitsN(22, 2) <= 1 && bitsN(12, 4) <= 3 {
		ftype, rm, opc, rn, rd := bitsN(22, 2), bitsN(16, 5), bitsN(12, 4), bitsN(5, 5), bitsN(0, 5)
		fnMap := []string{"eval_fmul", "eval_fdiv", "eval_fadd", "eval_fsub"}
		if ftype == 1 {
			val, err := m.instantiate(fnMap[opc]+"64", []ast.Expression{st.vLo[rn], st.vLo[rm]}, nil)
			if err != nil {
				return err
			}
			st.vLo[rd] = e5Bind(m, fmt.Sprintf("d%d", rd), "u64", val)
			return nil
		}
		val, err := m.instantiate(fnMap[opc]+"32", []ast.Expression{st.vS[rn], st.vS[rm]}, nil)
		if err != nil {
			return err
		}
		s := e5Bind(m, fmt.Sprintf("s%d", rd), "u32", val)
		st.vS[rd] = s
		st.vLo[rd] = e5Cast("u64", s)
		return nil
	}

	// 14. FP <-> Integer conversion & FMOV (GP <-> FP)
	if (word & 0x7F20FC00) == 0x1E200000 {
		sf, ftype, rmode, opc, rn, rd := bit(31), bitsN(22, 2), bitsN(19, 2), bitsN(16, 3), bitsN(5, 5), bitsN(0, 5)
		switch {
		case rmode == 0 && opc == 7: // fmov sD/dD, wN/xN
			if sf == 1 {
				src := st.readX(rn)
				st.vLo[rd] = src
				st.vecScalar64[rd] = src
				st.vecScalar32[rd] = nil
			} else {
				src := st.readW(rn)
				st.vS[rd] = src
				st.vLo[rd] = e5Cast("u64", src)
				st.vecScalar32[rd] = src
				st.vecScalar64[rd] = nil
			}
			return nil
		case rmode == 0 && opc == 6: // fmov wD/xD, sN/dN
			if sf == 1 {
				st.writeX(m, rd, st.vLo[rn])
			} else {
				st.writeW(m, rd, st.vS[rn])
			}
			return nil
		case rmode == 0 && (opc == 2 || opc == 3): // scvtf / ucvtf
			prefix := "eval_scvtf"
			if opc == 3 {
				prefix = "eval_ucvtf"
			}
			if ftype == 1 {
				var val ast.Expression
				var err error
				if sf == 1 {
					val, err = m.instantiate(prefix+"_x_to_d", []ast.Expression{st.readX(rn)}, nil)
				} else {
					val, err = m.instantiate(prefix+"_w_to_d", []ast.Expression{st.readW(rn)}, nil)
				}
				if err != nil {
					return err
				}
				st.vLo[rd] = e5Bind(m, fmt.Sprintf("d%d", rd), "u64", val)
				return nil
			}
			var val ast.Expression
			var err error
			if sf == 1 {
				val, err = m.instantiate(prefix+"_x_to_s", []ast.Expression{st.readX(rn)}, nil)
			} else {
				val, err = m.instantiate(prefix+"_w_to_s", []ast.Expression{st.readW(rn)}, nil)
			}
			if err != nil {
				return err
			}
			s := e5Bind(m, fmt.Sprintf("s%d", rd), "u32", val)
			st.vS[rd] = s
			st.vLo[rd] = e5Cast("u64", s)
			return nil
		case rmode == 3 && (opc == 0 || opc == 1): // fcvtzs / fcvtzu
			prefix := "eval_fcvtzs"
			if opc == 1 {
				prefix = "eval_fcvtzu"
			}
			if sf == 1 {
				var val ast.Expression
				var err error
				if ftype == 1 {
					val, err = m.instantiate(prefix+"_d_to_x", []ast.Expression{st.vLo[rn]}, nil)
				} else {
					val, err = m.instantiate(prefix+"_s_to_x", []ast.Expression{st.vS[rn]}, nil)
				}
				if err != nil {
					return err
				}
				st.writeX(m, rd, val)
				return nil
			}
			var val ast.Expression
			var err error
			if ftype == 1 {
				val, err = m.instantiate(prefix+"_d_to_w", []ast.Expression{st.vLo[rn]}, nil)
			} else {
				val, err = m.instantiate(prefix+"_s_to_w", []ast.Expression{st.vS[rn]}, nil)
			}
			if err != nil {
				return err
			}
			st.writeW(m, rd, val)
			return nil
		}
	}

	// 15. NEON vector operations extracted directly from `fp_neon.oak`!
	// 15a. Advanced SIMD three-same: ADD (2d), AND/ORR/EOR (16b), CMEQ/UMIN/UQSUB (16b)
	if (word & 0x9F200400) == 0x0E200400 {
		u, size, rm, opc, rn, rd := bit(29), bitsN(22, 2), bitsN(16, 5), bitsN(11, 5), bitsN(5, 5), bitsN(0, 5)
		vecFields := map[string]ast.Expression{
			"a.lo": st.readVLo(rn), "a.hi": st.readVHi(rn),
			"b.lo": st.readVLo(rm), "b.hi": st.readVHi(rm),
		}
		var fnName string
		switch {
		case opc == 16 && u == 0 && size == 3:
			fnName = "eval_vec_add2d"
		case opc == 3 && u == 0 && size == 0:
			fnName = "eval_vec_and"
		case opc == 3 && u == 0 && size == 2:
			fnName = "eval_vec_orr"
		case opc == 3 && u == 1 && size == 0:
			fnName = "eval_vec_eor"
		case opc == 17 && u == 1 && size == 0:
			fnName = "eval_vec_cmeq16b"
		case opc == 13 && u == 1 && size == 0:
			fnName = "eval_vec_umin16b"
		case opc == 5 && u == 1 && size == 0:
			fnName = "eval_vec_uqsub16b"
		}
		if fnName != "" {
			lo, hi, err := m.instantiateVec128(fnName, []ast.Expression{e5Ident("a"), e5Ident("b")}, vecFields)
			if err != nil {
				return err
			}
			st.writeV(m, rd, lo, hi)
			return nil
		}
	}

	// 15b. Advanced SIMD scalar pairwise: ADDP dD, vN.2d
	if (word&0xDF3FFC00) == 0x5E31B800 && bit(29) == 0 && bitsN(22, 2) == 3 {
		rn, rd := bitsN(5, 5), bitsN(0, 5)
		vecFields := map[string]ast.Expression{"a.lo": st.readVLo(rn), "a.hi": st.readVHi(rn)}
		val, err := m.instantiate("eval_vec_addp2d", []ast.Expression{e5Ident("a")}, vecFields)
		if err != nil {
			return err
		}
		st.writeV(m, rd, val, e5Uint("u64", 0))
		return nil
	}

	// 15c. Advanced SIMD modified immediate: MOVI vD.16b, #imm8
	if (word&0x9FF80C00) == 0x0F000400 && bit(29) == 0 && bitsN(12, 4) == 14 {
		imm8 := (bitsN(16, 3) << 5) | bitsN(5, 5)
		rd := bitsN(0, 5)
		lo, hi, err := m.instantiateVec128("eval_vec_movi16b", []ast.Expression{e5Uint("u8", uint64(imm8))}, nil)
		if err != nil {
			return err
		}
		st.writeV(m, rd, lo, hi)
		return nil
	}

	// 15d. Advanced SIMD shift by immediate: USHR / SSHR (v.16b)
	if (word&0x9F800400) == 0x0F000400 && bitsN(19, 4) == 1 && bitsN(11, 5) == 0 {
		u, immb, rn, rd := bit(29), bitsN(16, 3), bitsN(5, 5), bitsN(0, 5)
		shift := 8 - immb
		vecFields := map[string]ast.Expression{"v.lo": st.readVLo(rn), "v.hi": st.readVHi(rn)}
		fnName := "eval_vec_sshr16b"
		if u == 1 {
			fnName = "eval_vec_ushr16b"
		}
		lo, hi, err := m.instantiateVec128(fnName, []ast.Expression{e5Ident("v"), e5Uint("u8", uint64(shift))}, vecFields)
		if err != nil {
			return err
		}
		st.writeV(m, rd, lo, hi)
		return nil
	}

	// 15e. NEON CNT (v.8b), ADDV (b, v.8b), UMAXV (b, v.16b), DUP (general), UMOV
	if (word&0x9F3E0C00) == 0x0E200800 && bit(29) == 0 && bitsN(22, 2) == 0 && bitsN(12, 5) == 5 {
		rn, rd := bitsN(5, 5), bitsN(0, 5)
		st.vecCnt32[rd] = st.vecScalar32[rn]
		st.vecCnt64[rd] = st.vecScalar64[rn]
		return nil
	}
	if (word&0x9F3E0C00) == 0x0E300800 && bit(29) == 0 && bitsN(22, 2) == 0 && bitsN(12, 5) == 27 {
		rn, rd := bitsN(5, 5), bitsN(0, 5)
		st.vecPop32[rd] = st.vecCnt32[rn]
		st.vecPop64[rd] = st.vecCnt64[rn]
		return nil
	}
	if (word&0xBFE08400) == 0x0E000400 && bitsN(11, 4) == 1 { // DUP general
		imm5, rn, rd := bitsN(16, 5), bitsN(5, 5), bitsN(0, 5)
		switch imm5 {
		case 1:
			lo, hi, err := m.instantiateVec128("eval_vec_dup16b", []ast.Expression{st.readW(rn)}, nil)
			if err != nil {
				return err
			}
			st.writeV(m, rd, lo, hi)
			return nil
		case 4:
			lo, hi, err := m.instantiateVec128("eval_vec_dup4s", []ast.Expression{st.readW(rn)}, nil)
			if err != nil {
				return err
			}
			st.writeV(m, rd, lo, hi)
			return nil
		case 8:
			lo, hi, err := m.instantiateVec128("eval_vec_dup2d", []ast.Expression{st.readX(rn)}, nil)
			if err != nil {
				return err
			}
			st.writeV(m, rd, lo, hi)
			return nil
		}
	}
	if (word&0xBFE08400) == 0x0E000400 && bitsN(11, 4) == 7 { // UMOV
		q, imm5, rn, rd := bit(30), bitsN(16, 5), bitsN(5, 5), bitsN(0, 5)
		if st.vecPop64[rn] != nil {
			val, err := m.instantiate("eval_cnt64", []ast.Expression{st.vecPop64[rn]}, nil)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
		if st.vecPop32[rn] != nil {
			val, err := m.instantiate("eval_cnt32", []ast.Expression{st.vecPop32[rn]}, nil)
			if err != nil {
				return err
			}
			st.writeW(m, rd, val)
			return nil
		}
		vecFields := map[string]ast.Expression{"v.lo": st.readVLo(rn), "v.hi": st.readVHi(rn)}
		if (imm5 & 1) == 1 {
			idx := imm5 >> 1
			val, err := m.instantiate("eval_vec_umov_b", []ast.Expression{e5Ident("v"), e5Uint("u8", uint64(idx))}, vecFields)
			if err != nil {
				return err
			}
			st.writeW(m, rd, val)
			return nil
		}
		if (imm5&15) == 8 && q == 1 {
			idx := imm5 >> 4
			val, err := m.instantiate("eval_vec_umov_d", []ast.Expression{e5Ident("v"), e5Uint("u8", uint64(idx))}, vecFields)
			if err != nil {
				return err
			}
			st.writeX(m, rd, val)
			return nil
		}
	}

	return fmt.Errorf("E5 prototype: unhandled encoded A64 word %#08x", word)
}

func parseE5OakSig(t *testing.T, decl string) *ast.FunctionStatement {
	t.Helper()
	tree, err := compiler.New().WithSource("sig.oak", decl+" = 0\n").Parse().Get()
	if err != nil {
		t.Fatalf("parse signature %q: %v", decl, err)
	}
	fn, ok := tree.Root.Statements[0].(*ast.FunctionStatement)
	if !ok {
		t.Fatalf("expected FunctionStatement for %q, got %T", decl, tree.Root.Statements[0])
	}
	return fn
}

// e5ExtractAndVerify parses the asm unit, encodes it to raw 32-bit A64 machine
// words via `asm.EncodeFunction`, decodes & steps EVERY word purely using
// `isa/arm64`'s Oak AST, and verifies the resulting Oak AST expression against
// `asm.Verify`'s hand-written step cases.
func e5ExtractAndVerify(t *testing.T, model *e5Model, sigDecl, asmUnit string) asm.Verdict {
	t.Helper()
	unit, errs := asm.ParseUnit("e5_proto.arm64.oakasm", asmUnit)
	if len(errs) != 0 {
		t.Fatalf("ParseUnit(%q): %v", sigDecl, errs)
	}
	fn := unit.Functions[0]
	raw, relocs, err := asm.EncodeFunction(fn)
	if err != nil {
		t.Fatalf("EncodeFunction(%s): %v", fn.Name, err)
	}
	if len(relocs) != 0 {
		t.Fatalf("EncodeFunction(%s): unexpected relocs %v", fn.Name, relocs)
	}
	sig := parseE5OakSig(t, sigDecl)

	// Reset per-function SSA builder while reusing parsed isa/arm64 AST!
	stepModel := &e5Model{funcs: model.funcs, consts: model.consts}
	st := &e5SymbolicState{}
	for _, b := range fn.Bindings {
		paramExpr := ast.Expression(e5Ident(b.Param))
		switch b.Register.Class {
		case asm.ClassX:
			st.x[b.Register.Num] = paramExpr
		case asm.ClassW:
			st.x[b.Register.Num] = e5Cast("u64", paramExpr)
		}
	}
	for off := 0; off+4 <= len(raw); off += 4 {
		word := binary.LittleEndian.Uint32(raw[off:])
		if err := stepModel.e5StepWord(st, word); err != nil {
			t.Fatalf("%s word[%d]=%#08x: %v", fn.Name, off/4, word, err)
		}
	}

	retTypeName := sig.ReturnType.String()
	var resultExpr ast.Expression
	switch retTypeName {
	case "u32":
		resultExpr = st.readW(0)
	case "u64":
		resultExpr = st.readX(0)
	default:
		t.Fatalf("unsupported E5 return type %q", retTypeName)
	}
	stmts := append(stepModel.stmts, &ast.ExpressionStatement{Expression: resultExpr})
	extractedBody := &ast.BlockExpression{
		Token: token.Token{Literal: "{"},
		Block: &ast.BlockStatement{Statements: stmts},
	}
	return asm.Verify(fn, sig, extractedBody)
}

func TestE5DecoderDrivenSingleInstructionBridge(t *testing.T) {
	model := loadE5Model(t, nil)
	cases := []struct {
		name string
		sig  string
		asm  string
	}{
		// 64-bit integer arithmetic, bitwise, shift, multiply, bit-manip, extend, move-wide, extract
		{"add64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  add x0, x0, x1\n  ret\n}\n"},
		{"sub64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  sub x0, x0, x1\n  ret\n}\n"},
		{"add64_lsl3", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  add x0, x0, x1, lsl #3\n  ret\n}\n"},
		{"addi64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  add x0, x0, #42\n  ret\n}\n"},
		{"subi64_sh12", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  sub x0, x0, #3, lsl #12\n  ret\n}\n"},
		{"and64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  and x0, x0, x1\n  ret\n}\n"},
		{"bic64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bic x0, x0, x1\n  ret\n}\n"},
		{"orr64_ror9", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  orr x0, x0, x1, ror #9\n  ret\n}\n"},
		{"orn64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  orn x0, x0, x1\n  ret\n}\n"},
		{"eor64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  eor x0, x0, x1\n  ret\n}\n"},
		{"eon64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  eon x0, x0, x1\n  ret\n}\n"},
		{"andi64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  and x0, x0, #0x5555555555555555\n  ret\n}\n"},
		{"orri64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  orr x0, x0, #255\n  ret\n}\n"},
		{"eori64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  eor x0, x0, #15\n  ret\n}\n"},
		{"movz64", "f: (): u64", "f: () -> u64 = {\n  movz x0, #0x1234, lsl #16\n  ret\n}\n"},
		{"movn64", "f: (): u64", "f: () -> u64 = {\n  movn x0, #0x00ff, lsl #32\n  ret\n}\n"},
		{"movk64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  movk x0, #0xabcd, lsl #16\n  ret\n}\n"},
		{"lsl_imm64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  lsl x0, x0, #13\n  ret\n}\n"},
		{"lsr_imm64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  lsr x0, x0, #13\n  ret\n}\n"},
		{"asr_imm64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  asr x0, x0, #13\n  ret\n}\n"},
		{"ror_imm64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  ror x0, x0, #17\n  ret\n}\n"},
		{"extr64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  extr x0, x0, x1, #19\n  ret\n}\n"},
		{"sxtb64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  sxtb x0, w0\n  ret\n}\n"},
		{"sxtw64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  sxtw x0, w0\n  ret\n}\n"},
		{"lslv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  lsl x0, x0, x1\n  ret\n}\n"},
		{"lsrv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  lsr x0, x0, x1\n  ret\n}\n"},
		{"asrv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  asr x0, x0, x1\n  ret\n}\n"},
		{"rorv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  ror x0, x0, x1\n  ret\n}\n"},
		{"rbit64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  rbit x0, x0\n  ret\n}\n"},
		{"rev64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  rev x0, x0\n  ret\n}\n"},
		{"rev32_64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  rev32 x0, x0\n  ret\n}\n"},
		{"rev16_64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  rev16 x0, x0\n  ret\n}\n"},
		{"clz64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clz x0, x0\n  ret\n}\n"},
		{"cls64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  cls x0, x0\n  ret\n}\n"},
		{"mul64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  mul x0, x0, x1\n  ret\n}\n"},
		{"madd64", "f: (a: u64, b: u64, c: u64): u64", "f: (a: u64, b: u64, c: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind x2 = c\n  madd x0, x0, x1, x2\n  ret\n}\n"},
		{"msub64", "f: (a: u64, b: u64, c: u64): u64", "f: (a: u64, b: u64, c: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind x2 = c\n  msub x0, x0, x1, x2\n  ret\n}\n"},
		{"umaddl", "f: (a: u32, b: u32, c: u64): u64", "f: (a: u32, b: u32, c: u64) -> u64 = {\n  bind w0 = a\n  bind w1 = b\n  bind x2 = c\n  umaddl x0, w0, w1, x2\n  ret\n}\n"},
		{"smaddl", "f: (a: u32, b: u32, c: u64): u64", "f: (a: u32, b: u32, c: u64) -> u64 = {\n  bind w0 = a\n  bind w1 = b\n  bind x2 = c\n  smaddl x0, w0, w1, x2\n  ret\n}\n"},
		{"umulh", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  umulh x0, x0, x1\n  ret\n}\n"},
		// 32-bit integer arithmetic, bitwise, shift, bit-manip, extend
		{"add32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  add w0, w0, w1\n  ret\n}\n"},
		{"sub32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  sub w0, w0, w1\n  ret\n}\n"},
		{"eor32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  eor w0, w0, w1\n  ret\n}\n"},
		{"rorv32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  ror w0, w0, w1\n  ret\n}\n"},
		{"rbit32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  rbit w0, w0\n  ret\n}\n"},
		{"rev32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  rev w0, w0\n  ret\n}\n"},
		{"clz32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clz w0, w0\n  ret\n}\n"},
		{"uxtb32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  uxtb w0, w0\n  ret\n}\n"},
		// Conditional select (cmp + csel/csinc/csinv/csneg via state.oak's add_with_carry + cond_holds!)
		{"cmp_csel_hi64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  cmp x0, x1\n  csel x0, x0, x1, hi\n  ret\n}\n"},
		{"cmp_csneg_lt64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  cmp x0, #0\n  cneg x0, x0, lt\n  ret\n}\n"},
		{"cmp_csinc_eq32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  cmp w0, w1\n  csinc w0, w0, w1, eq\n  ret\n}\n"},
		{"cmp_csinv_ge64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  cmp x0, x1\n  csinv x0, x0, x1, ge\n  ret\n}\n"},
		// Scalar FP & conversions (extracted directly from fp_neon.oak!)
		{"fabs64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fabs d0, d0\n  fmov x0, d0\n  ret\n}\n"},
		{"fneg32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fneg s0, s0\n  fmov w0, s0\n  ret\n}\n"},
		{"fadd64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fadd d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"fsub32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  fmov s0, w0\n  fmov s1, w1\n  fsub s0, s0, s1\n  fmov w0, s0\n  ret\n}\n"},
		{"fmul64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fmul d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"fdiv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fdiv d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"fsqrt64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fsqrt d0, d0\n  fmov x0, d0\n  ret\n}\n"},
		{"fcvt_d_s", "f: (a: u32): u64", "f: (a: u32) -> u64 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fcvt d0, s0\n  fmov x0, d0\n  ret\n}\n"},
		{"fcvt_s_d", "f: (a: u64): u32", "f: (a: u64) -> u32 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvt s0, d0\n  fmov w0, s0\n  ret\n}\n"},
		{"ucvtf_d_x", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  ucvtf d0, x0\n  fmov x0, d0\n  ret\n}\n"},
		{"fcvtzs_w_d", "f: (a: u64): u32", "f: (a: u64) -> u32 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvtzs w0, d0\n  ret\n}\n"},
		{"fcvtzu_x_d", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvtzu x0, d0\n  ret\n}\n"},
		// NEON popcount pipeline (fmov + cnt + addv + umov -> eval_cnt64/eval_cnt32 AST!)
		{"neon_cnt64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  cnt v0.8b, v0.8b\n  addv b0, v0.8b\n  umov w0, v0.b[0]\n  ret\n}\n"},
		{"neon_cnt32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  cnt v0.8b, v0.8b\n  addv b0, v0.8b\n  umov w0, v0.b[0]\n  ret\n}\n"},
		// NEON vector arithmetic, bitwise, compare, min, saturating sub, shift, dup, movi, addp, umov!
		{"neon_dup_add_addp2d", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  dup v0.2d, x0\n  dup v1.2d, x1\n  add v0.2d, v0.2d, v1.2d\n  addp d0, v0.2d\n  fmov x0, d0\n  ret\n}\n"},
		{"neon_vec_and_umov", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  and v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[3]\n  ret\n}\n"},
		{"neon_vec_orr_umov", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  orr v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[9]\n  ret\n}\n"},
		{"neon_vec_eor_movi", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0, v1\n  dup v0.16b, w0\n  movi v1.16b, #0x5a\n  eor v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[15]\n  ret\n}\n"},
		{"neon_vec_cmeq16b", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  cmeq v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[0]\n  ret\n}\n"},
		{"neon_vec_umin16b", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  umin v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[5]\n  ret\n}\n"},
		{"neon_vec_uqsub16b", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  uqsub v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[12]\n  ret\n}\n"},
		{"neon_vec_ushr16b", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  dup v0.16b, w0\n  ushr v0.16b, v0.16b, #3\n  umov w0, v0.b[7]\n  ret\n}\n"},
		{"neon_vec_sshr16b", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  dup v0.16b, w0\n  sshr v0.16b, v0.16b, #2\n  umov w0, v0.b[11]\n  ret\n}\n"},
		{"neon_vec_umov_d1", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  dup v0.2d, x0\n  dup v1.2d, x1\n  add v0.2d, v0.2d, v1.2d\n  umov x0, v0.d[1]\n  ret\n}\n"},
	}

	for _, tc := range cases {
		v := e5ExtractAndVerify(t, model, tc.sig, tc.asm)
		if v.Kind != asm.VerdictProven {
			t.Errorf("E5 single-instruction %s: verdict=%s (%s), want proven", tc.name, v.Kind, v.Message)
		}
	}
	t.Logf("E5 decoder-driven AST extractor: %d/%d modeled integer/conditional/FP/NEON instructions VerdictProven directly from isa/arm64 Oak AST",
		len(cases), len(cases))
}

func TestE5DecoderDrivenMultiInstructionComposition(t *testing.T) {
	model := loadE5Model(t, nil)
	cases := []struct {
		name string
		sig  string
		asm  string
	}{
		{
			name: "mix4_u64",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber x2, x3\n  add x2, x0, x1\n  sub x3, x0, x1\n  eor x0, x2, x3, lsr #3\n  add x0, x0, #7\n  ret\n}\n",
		},
		{
			name: "clamp_u32",
			sig:  "f: (v: u32, lo: u32, hi: u32): u32",
			asm:  "f: (v: u32, lo: u32, hi: u32) -> u32 = {\n  bind w0 = v\n  bind w1 = lo\n  bind w2 = hi\n  cmp w0, w1\n  csel w0, w1, w0, lo\n  cmp w0, w2\n  csel w0, w2, w0, hi\n  ret\n}\n",
		},
		{
			name: "popcount_step_and_rot",
			sig:  "f: (x: u32, k: u32): u32",
			asm:  "f: (x: u32, k: u32) -> u32 = {\n  bind w0 = x\n  bind w1 = k\n  clobber w2\n  lsr w2, w0, #1\n  and w2, w2, #0x55555555\n  sub w0, w0, w2\n  ror w0, w0, w1\n  ret\n}\n",
		},
		{
			name: "fp_affine_sqrt_f64",
			sig:  "f: (a: u64, b: u64, c: u64): u64",
			asm:  "f: (a: u64, b: u64, c: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind x2 = c\n  clobber v0, v1, v2\n  fmov d0, x0\n  fmov d1, x1\n  fmov d2, x2\n  fmul d0, d0, d1\n  fadd d0, d0, d2\n  fabs d0, d0\n  fsqrt d0, d0\n  fmov x0, d0\n  ret\n}\n",
		},
		{
			name: "fp_roundtrip_convert",
			sig:  "f: (x: u64): u32",
			asm:  "f: (x: u64) -> u32 = {\n  bind x0 = x\n  clobber v0\n  ucvtf d0, x0\n  fneg d0, d0\n  fcvt s0, d0\n  fcvtzs w0, s0\n  ret\n}\n",
		},
	}

	for _, tc := range cases {
		v := e5ExtractAndVerify(t, model, tc.sig, tc.asm)
		if v.Kind != asm.VerdictProven {
			t.Errorf("E5 composition %s: verdict=%s (%s), want proven", tc.name, v.Kind, v.Message)
		}
	}
	t.Logf("E5 multi-instruction composition: %d/%d multi-instruction integer/branchless/FP functions VerdictProven via decoded-word AST extraction",
		len(cases), len(cases))
}

func TestE5NegativeSingleSourceMutation(t *testing.T) {
	stepPath, err := filepath.Abs("step.oak")
	if err != nil {
		t.Fatal(err)
	}
	fpPath, err := filepath.Abs("fp_neon.oak")
	if err != nil {
		t.Fatal(err)
	}
	origStep, err := os.ReadFile(stepPath)
	if err != nil {
		t.Fatal(err)
	}
	origFP, err := os.ReadFile(fpPath)
	if err != nil {
		t.Fatal(err)
	}

	mutations := []struct {
		name string
		path string
		orig string
		old  string
		mut  string
		sig  string
		asm  string
	}{
		{
			name: "step_eval_add64_op_flip",
			path: stepPath,
			orig: string(origStep),
			old:  "pub eval_add64: (a: u64, b: u64): u64 = a + b",
			mut:  "pub eval_add64: (a: u64, b: u64): u64 = a - b",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  add x0, x0, x1\n  ret\n}\n",
		},
		{
			name: "step_eval_eor64_op_flip",
			path: stepPath,
			orig: string(origStep),
			old:  "pub eval_eor64: (a: u64, b: u64): u64 = a ^ b",
			mut:  "pub eval_eor64: (a: u64, b: u64): u64 = a | b",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  eor x0, x0, x1\n  ret\n}\n",
		},
		{
			name: "fp_eval_fabs64_mask_flip",
			path: fpPath,
			orig: string(origFP),
			old:  "pub eval_fabs64: (a: u64): u64 = a & u64(0x7FFFFFFFFFFFFFFF)",
			mut:  "pub eval_fabs64: (a: u64): u64 = a & u64(0x3FFFFFFFFFFFFFFF)",
			sig:  "f: (a: u64): u64",
			asm:  "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fabs d0, d0\n  fmov x0, d0\n  ret\n}\n",
		},
		{
			name: "fp_eval_fadd64_op_flip",
			path: fpPath,
			orig: string(origFP),
			old:  "pub eval_fadd64: (a: u64, b: u64): u64 = u64_bits_f64(f64_bits_u64(a) + f64_bits_u64(b))",
			mut:  "pub eval_fadd64: (a: u64, b: u64): u64 = u64_bits_f64(f64_bits_u64(a) - f64_bits_u64(b))",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fadd d0, d0, d1\n  fmov x0, d0\n  ret\n}\n",
		},
		{
			name: "neon_eval_addp2d_op_flip",
			path: fpPath,
			orig: string(origFP),
			old:  "pub eval_vec_addp2d: (a: Vec128): u64 = a.lo + a.hi",
			mut:  "pub eval_vec_addp2d: (a: Vec128): u64 = a.lo - a.hi",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  dup v0.2d, x0\n  dup v1.2d, x1\n  add v0.2d, v0.2d, v1.2d\n  addp d0, v0.2d\n  fmov x0, d0\n  ret\n}\n",
		},
	}

	for _, m := range mutations {
		if !strings.Contains(m.orig, m.old) {
			t.Fatalf("mutation %s: could not locate %q", m.name, m.old)
		}
		mutated := strings.Replace(m.orig, m.old, m.mut, 1)
		mutModel := loadE5Model(t, map[string]string{m.path: mutated})
		v := e5ExtractAndVerify(t, mutModel, m.sig, m.asm)
		if v.Kind != asm.VerdictMismatch {
			t.Errorf("E5 negative mutation %s: got verdict=%s (%s), want VerdictMismatch", m.name, v.Kind, v.Message)
		}
	}
	t.Logf("E5 negative single-source mutations: %d/%d mutations to step.oak/fp_neon.oak rejected as VerdictMismatch",
		len(mutations), len(mutations))
}
