package wasm

import (
	"fmt"

	"github.com/SCKelemen/oak/optir"
)

// A view contains a byte offset and a length. Compute the exclusive end at
// 64 bits so an empty view may end at 4 GiB without wrapping to address zero.
func (f *function) byteViewOperation(b *binary, op optir.Operation, functions map[string]*function) error {
	read := op.Code == optir.OpViewRead8
	if (!read && (len(op.Operands) != 2 || op.Results[0].Type != "()")) ||
		(read && (len(op.Operands) != 3 || op.Results[0].Type != "u8")) {
		return fmt.Errorf("malformed %s", op.Code)
	}
	base, length := op.Operands[0], op.Operands[1]
	if f.types[base] != "u32" || f.types[length] != "u32" {
		return fmt.Errorf("%s requires a wasm32 offset and length", op.Code)
	}
	for _, id := range []optir.ValueID{base, length} {
		if err := f.emitValue(b, id, functions); err != nil {
			return err
		}
		b.op(0xad) // i64.extend_i32_u
	}
	if len(op.Attributes) > 0 {
		stride, err := linearSize(op)
		if err != nil {
			return err
		}
		if stride != 1 {
			b.op(0x42)
			b.s(int64(stride))
			b.op(0x7e)
		}
	}
	b.op(0x7c, 0x3f, 0, 0xad, 0x42, 16, 0x86, 0x56) // end > memory.size * 65536
	b.op(0x04, 0x40, 0, 0x0b)
	if !read {
		b.i32(0)
		return nil
	}
	index := op.Operands[2]
	width, signed, ok := integerShape(f.types[index])
	if !ok || signed {
		return fmt.Errorf("%s requires an unsigned index", op.Code)
	}
	f.get(b, index)
	if width != 64 {
		b.op(0xad)
	}
	f.get(b, length)
	b.op(0xad, 0x5a, 0x04, 0x40, 0, 0x0b) // index >= length
	f.get(b, base)
	f.get(b, index)
	if width == 64 {
		b.op(0xa7)
	}
	b.op(0x6a, 0x2d, 0, 0) // i32.add; i32.load8_u align=1 offset=0
	return nil
}
