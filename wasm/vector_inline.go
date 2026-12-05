package wasm

import (
	"slices"
	"strconv"

	"github.com/SCKelemen/oak/optir"
)

const maxVectorInlineInstructions = 2048 // total added stack instructions per module

// A local.get in the template identifies a formal parameter. The caller
// substitutes its already evaluated SSA local when writing actual Wasm.
type vectorInstruction struct {
	op        byte
	immediate uint32
}

func (f *function) vectorExpression() []vectorInstruction {
	block := f.entry
	if f.structured == nil || len(f.cfg.Blocks) != 1 || len(block.Operations) > 32 ||
		block.Terminator.Kind != optir.TerminatorReturn || len(block.Terminator.Values) != 1 ||
		len(f.cfg.Results) != 1 || f.cfg.Results[0] != "v128" {
		return nil
	}
	values := make(map[optir.ValueID][]vectorInstruction)
	for i, p := range block.Parameters {
		// Other parameter types can require a domain guard on function entry.
		if p.Type != "v128" && p.Type != "u32" {
			return nil
		}
		values[p.ID] = []vectorInstruction{{0x20, uint32(i)}}
	}
	constants := make(map[optir.ValueID]uint32)
	for _, op := range block.Operations {
		if len(op.Results) != 1 || len(op.Attributes) != 1 || op.Attributes[0].Name != optir.AttributeValue ||
			op.MemoryAccessID != "" || op.MemoryCallID != "" {
			return nil
		}
		r := op.Results[0]
		name := op.Attributes[0].Value
		switch op.Code {
		case optir.OpConstInt:
			if len(op.Operands) != 0 || len(op.Effects) != 0 {
				return nil
			}
			width := 32
			if r.Type == "u8" {
				width = 8
			} else if r.Type != "u32" {
				return nil
			}
			n, err := strconv.ParseUint(name, 10, width)
			if err != nil {
				return nil
			}
			constants[r.ID] = uint32(n)
			values[r.ID] = []vectorInstruction{{0x41, uint32(n)}}
		case optir.OpLinearSIMD:
			sig, ok := byteVectorInstructions[name]
			if !ok || !f.signature(op, sig.result, sig.args...) {
				return nil
			}
			// Only register operations may move into the result expression.
			// An immediate shift below the lane width is total. A dynamic
			// or out-of-range shift retains its original call and trap order.
			if name == "shr_u8x16" {
				n, ok := constants[op.Operands[1]]
				if !ok || n >= 8 || !slices.Equal(op.Effects, []optir.Effect{optir.EffectTrap}) {
					return nil
				}
			} else if !pureVectorOp(op) {
				return nil
			}
			var expr []vectorInstruction
			for _, id := range op.Operands {
				arg := values[id]
				if len(arg) == 0 || len(expr)+len(arg) >= 64 {
					return nil
				}
				expr = append(expr, arg...)
				// Keep shared computations in their original SSA local. Only
				// constants and parameter reads are cheap enough to duplicate.
				if len(arg) > 1 {
					delete(values, id)
				}
			}
			if sig.scalar {
				values[r.ID] = append(expr, vectorInstruction{sig.code, 0})
			} else {
				values[r.ID] = append(expr, vectorInstruction{0xfd, uint32(sig.code)})
			}
		default:
			return nil
		}
	}
	expr := values[block.Terminator.Values[0]]
	if len(expr) < 2 {
		return nil
	}
	return expr
}

func (f *function) emitVectorCall(b *binary, op optir.Operation, callee *function) bool {
	expr := callee.vectorLeaf
	if len(expr) == 0 || f.inlineBudget == nil || len(expr) > *f.inlineBudget {
		return false
	}
	for _, id := range op.Operands {
		// A planned stack expression still needs to run at its one SSA use.
		// Keep the ordinary call if an argument has no materialized local.
		if _, ok := f.locals[id]; !ok {
			return false
		}
		if _, deferred := f.stackDefinitions[id]; deferred {
			return false
		}
	}
	for _, ins := range expr {
		switch ins.op {
		case 0x20:
			f.get(b, op.Operands[ins.immediate])
		case 0x41:
			b.i32(int32(ins.immediate))
		case 0xfd:
			b.op(0xfd, byte(ins.immediate))
		default:
			b.op(ins.op)
		}
	}
	*f.inlineBudget -= len(expr)
	return true
}
