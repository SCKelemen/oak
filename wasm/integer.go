package wasm

import (
	"fmt"
	"strconv"

	"github.com/SCKelemen/oak/optir"
)

// integerShape is the width and signedness of an Oak fixed-width integer the
// profile carries. u8/u16/i8/i16 travel in an i32 carrier in canonical form:
// zero-extended for unsigned and sign-extended for signed types. Every
// operation that can leave that range re-establishes it (normalize), so i32
// comparisons, division and equality observe exactly the Oak value.
func integerShape(t optir.Type) (bits int, signed bool, ok bool) {
	switch t {
	case "u8":
		return 8, false, true
	case "u16":
		return 16, false, true
	case "u32":
		return 32, false, true
	case "u64":
		return 64, false, true
	case "i8":
		return 8, true, true
	case "i16":
		return 16, true, true
	case "i32":
		return 32, true, true
	case "i64":
		return 64, true, true
	}
	return 0, false, false
}

func narrowInteger(t optir.Type) bool {
	bits, _, ok := integerShape(t)
	return ok && bits < 32
}

// normalize re-establishes a narrow carrier after an i32 result that may have
// left the Oak range. Oak's +, -, * and unary minus wrap mod 2^N in the
// operand's own width at the expression itself (docs/spec/20-types.md
// section 11.1): unsigned keeps the low N bits, signed reinterprets them as
// two's complement. ((x & mask) ^ bias) - bias sign-extends from bit N-1
// using only scalar-v1 i32.and/xor/sub. 32- and 64-bit carriers are exact.
func (b *binary) normalize(t optir.Type) {
	bits, signed, ok := integerShape(t)
	if !ok || bits >= 32 {
		return
	}
	mask := int32(1)<<bits - 1
	b.i32(mask)
	b.op(0x71) // i32.and
	if signed {
		bias := int32(1) << (bits - 1)
		b.i32(bias)
		b.op(0x73) // i32.xor
		b.i32(bias)
		b.op(0x6b) // i32.sub
	}
}

// narrowGuard traps on an export argument outside its narrow Oak range, as
// the Bool guard does for values other than 0/1. An unsigned value is in range
// exactly when x <= mask (unsigned); a signed one exactly when x + bias <= mask
// (unsigned), i.e. -bias <= x < bias.
func (f *function) narrowGuard(b *binary, p optir.Value) {
	bits, signed, _ := integerShape(p.Type)
	mask := int32(1)<<bits - 1
	f.get(b, p.ID)
	if signed {
		b.i32(int32(1) << (bits - 1))
		b.op(0x6a) // i32.add
	}
	b.i32(mask)
	b.op(0x4b, 0x04, 0x40, 0x00, 0x0b) // i32.gt_u; if; unreachable; end
}

// validShiftLiteral checks the actual SSA definition against its Oak width.
func validShiftLiteral(op optir.Operation) bool {
	if op.Code != optir.OpConstInt || len(op.Results) != 1 || len(op.Attributes) != 1 || op.Attributes[0].Name != optir.AttributeValue {
		return false
	}
	bits, signed, ok := integerShape(op.Results[0].Type)
	count, err := strconv.ParseUint(op.Attributes[0].Value, 10, 64)
	return ok && !signed && err == nil && count < uint64(bits)
}

// shift lowers Oak's checked shifts (docs/spec/10-syntax.md section 3b): both
// operands have one unsigned type, the right shift is logical, and a count
// that reaches the width traps. Wasm takes shift counts modulo the carrier
// width (Core spec, Numerics: ishl/ishr_u,
// https://webassembly.github.io/spec/core/exec/numerics.html#op-ishl), so a
// bare shl/shr_u would silently turn `x << 8` on u8 or `x << 32` on u32 into a
// smaller shift. The explicit guard runs first and traps; after it the count
// is below the Oak width, hence below the carrier width, and Wasm's shift is
// exact. A single-use literal below the Oak width needs no guard. Other
// counts stay in locals so the guard never re-evaluates their definitions.
// A narrow left shift drops the bits shifted past N.
func (f *function) shift(b *binary, op optir.Operation, functions map[string]*function) error {
	if len(op.Operands) != 2 {
		return fmt.Errorf("malformed %s in %s", op.Code, Profile)
	}
	t := op.Results[0].Type
	bits, signed, ok := integerShape(t)
	if !ok || signed || f.types[op.Operands[0]] != t || f.types[op.Operands[1]] != t {
		return fmt.Errorf("%s on %s is outside Oak's unsigned same-width shift rule", op.Code, t)
	}
	if !validShiftLiteral(f.stackDefinitions[op.Operands[1]]) {
		if err := f.emitValue(b, op.Operands[1], functions); err != nil {
			return err
		}
		if bits == 64 {
			b.op(0x42)
			b.s(64)
			b.op(0x5a) // i64.ge_u
		} else {
			b.i32(int32(bits))
			b.op(0x4f) // i32.ge_u
		}
		b.op(0x04, 0x40, 0x00, 0x0b) // if; unreachable; end
	}
	if err := f.emitValue(b, op.Operands[0], functions); err != nil {
		return err
	}
	if err := f.emitValue(b, op.Operands[1], functions); err != nil {
		return err
	}
	opcode := byte(0x74) // i32.shl
	if op.Code == optir.OpIntShr {
		opcode = 0x76 // i32.shr_u
	}
	if bits == 64 {
		opcode += 0x12 // i64.shl / i64.shr_u
	}
	b.op(opcode)
	if op.Code == optir.OpIntShl {
		b.normalize(t)
	}
	return nil
}

// convert lowers Oak's integer conversions. OpCastInt is value-preserving
// widening (same signedness, or unsigned into a strictly wider signed type);
// the named conversions follow docs/spec/20-types.md section 11.1. Canonical
// narrow carriers make every widening within i32 the identity; crossing to
// i64 extends by the source's signedness (Core spec, Numerics: extend_u /
// extend_s, https://webassembly.github.io/spec/core/exec/numerics.html#op-extend-u),
// and narrowing from i64 first takes the low 32 bits (wrap,
// https://webassembly.github.io/spec/core/exec/numerics.html#op-wrap).
func (f *function) convert(b *binary, op optir.Operation, functions map[string]*function) error {
	if len(op.Operands) != 1 {
		return fmt.Errorf("malformed %s in %s", op.Code, Profile)
	}
	source, target := f.types[op.Operands[0]], op.Results[0].Type
	sourceBits, sourceSigned, sourceOK := integerShape(source)
	targetBits, targetSigned, targetOK := integerShape(target)
	if !sourceOK || !targetOK {
		return fmt.Errorf("%s from %s to %s is outside %s", op.Code, source, target, Profile)
	}
	switch op.Code {
	case optir.OpCastInt:
		widening := (sourceSigned == targetSigned && sourceBits <= targetBits) || (!sourceSigned && targetSigned && sourceBits < targetBits)
		if !widening {
			return fmt.Errorf("%s from %s to %s is not value-preserving widening", op.Code, source, target)
		}
	case optir.OpIntTrunc, optir.OpIntSaturate:
		if sourceSigned != targetSigned || targetBits >= sourceBits {
			return fmt.Errorf("%s from %s to %s breaks its pair rule", op.Code, source, target)
		}
	case optir.OpIntBits:
		if sourceSigned == targetSigned || sourceBits != targetBits {
			return fmt.Errorf("%s from %s to %s breaks its pair rule", op.Code, source, target)
		}
	default:
		return fmt.Errorf("unsupported conversion %s", op.Code)
	}
	if op.Code == optir.OpIntSaturate {
		return f.saturate(b, op, sourceBits, targetBits, targetSigned, functions)
	}
	if err := f.emitValue(b, op.Operands[0], functions); err != nil {
		return err
	}
	switch {
	case sourceBits <= 32 && targetBits == 64:
		if sourceSigned {
			b.op(0xac) // i64.extend_i32_s
		} else {
			b.op(0xad) // i64.extend_i32_u
		}
	case sourceBits == 64 && targetBits < 64:
		b.op(0xa7) // i32.wrap_i64
	}
	if op.Code != optir.OpCastInt {
		// trunc keeps the low N bits; bits reinterprets them. Both are the
		// canonical carrier of those bits at the target type.
		b.normalize(target)
	}
	return nil
}

// saturate clamps to the target range. Unsigned: x >u MAX gives MAX. Signed:
// x lies in range exactly when (x - MIN) <=u (MAX - MIN) with wrapping
// subtraction in the source width; outside it the result is MAX for a
// positive x and MIN = ^MAX for a negative one, i.e. MAX ^ (0 - (x <s 0)).
// Either way exactly one operation-local if frame is used, the same budget
// the structural recognizers reserve for signed division, and an in-range
// value only changes carrier. The operand is a local (planStackExpressions),
// so reading it again re-evaluates nothing.
func (f *function) saturate(b *binary, op optir.Operation, sourceBits, targetBits int, signed bool, functions map[string]*function) error {
	max := uint64(1)<<(targetBits-1) - 1
	if !signed {
		max = uint64(1)<<targetBits - 1
	}
	wide := sourceBits == 64
	value := func() error { return f.emitValue(b, op.Operands[0], functions) }
	constant := func(v int64) {
		if wide {
			b.op(0x42)
			b.s(v)
		} else {
			b.i32(int32(v))
		}
	}
	pick := func(i32, i64 byte) {
		if wide {
			b.op(i64)
		} else {
			b.op(i32)
		}
	}
	if err := value(); err != nil {
		return err
	}
	if signed {
		constant(-int64(max) - 1)
		pick(0x6b, 0x7d) // sub
		constant(int64(uint64(1)<<targetBits - 1))
		pick(0x4d, 0x58) // le_u: in range
	} else {
		constant(int64(max))
		pick(0x4d, 0x58) // le_u: in range
	}
	b.op(0x04, 0x7f) // if (result i32)
	if err := value(); err != nil {
		return err
	}
	if wide {
		b.op(0xa7) // i32.wrap_i64: the value fits the target already
	}
	b.op(0x05) // else
	b.i32(int32(max))
	if signed {
		b.i32(0)
		if err := value(); err != nil {
			return err
		}
		constant(0)
		pick(0x48, 0x53) // lt_s
		b.op(0x6b, 0x73) // i32.sub; i32.xor
	}
	b.op(0x0b)
	return nil
}
