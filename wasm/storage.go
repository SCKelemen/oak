package wasm

import (
	"encoding/hex"
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/internal/callgraph"
	"github.com/SCKelemen/oak/optir"
)

const maxStorage = 16 << 20

type storagePlan struct {
	data   []byte
	end    int
	active bool
}

func planStorage(functions []*function) (storagePlan, error) {
	layout := storagePlan{active: true}
	constants := map[string]int{}
	var names []string
	calls := map[string][]string{}
	owned := map[string]bool{}
	for _, f := range functions {
		names = append(names, f.cfg.Name)
		f.slots = map[optir.ValueID]int{}
		for _, block := range f.cfg.Blocks {
			for _, op := range block.Operations {
				if op.Code == optir.OpCall && len(op.Attributes) == 1 {
					calls[f.cfg.Name] = append(calls[f.cfg.Name], op.Attributes[0].Value)
				}
				if op.Code != optir.OpLinearData {
					continue
				}
				if len(op.Attributes) != 1 || op.Attributes[0].Name != optir.AttributeValue || len(op.Attributes[0].Value) > 2<<20 {
					return layout, fmt.Errorf("invalid linear data")
				}
				key := op.Attributes[0].Value
				at, exists := constants[key]
				if !exists {
					data, err := hex.DecodeString(key)
					if err != nil || len(data) == 0 {
						return layout, fmt.Errorf("invalid linear data encoding")
					}
					at = (len(layout.data) + 15) &^ 15
					if at+len(data) > 1<<20 {
						return layout, fmt.Errorf("linear data exceeds module limit")
					}
					layout.data = append(layout.data, make([]byte, at-len(layout.data))...)
					layout.data = append(layout.data, data...)
					constants[key] = at
				}
				f.slots[op.Results[0].ID] = at
			}
		}
	}
	layout.end = (len(layout.data) + 15) &^ 15
	for _, f := range functions {
		for _, block := range f.cfg.Blocks {
			for _, op := range block.Operations {
				if op.Code != optir.OpLinearSlot {
					continue
				}
				n, err := linearSize(op)
				if err != nil {
					return layout, err
				}
				f.slots[op.Results[0].ID] = layout.end
				owned[f.cfg.Name] = true
				layout.end = (layout.end + n + 15) &^ 15
				if layout.end > maxStorage {
					return layout, fmt.Errorf("linear storage exceeds %d bytes", maxStorage)
				}
			}
		}
	}
	if len(owned) == 0 {
		return layout, nil
	}
	for _, group := range callgraph.Components(names, func(n string) []string { return calls[n] }, func(s string) string { return s }) {
		for _, name := range group {
			if owned[name] && (len(group) > 1 || slices.Contains(calls[name], name)) {
				return layout, fmt.Errorf("recursive function %s requires addressable local storage", name)
			}
		}
	}
	return layout, nil
}

func linearSize(op optir.Operation) (int, error) {
	if len(op.Attributes) != 1 || op.Attributes[0].Name != optir.AttributeValue {
		return 0, fmt.Errorf("missing size on %s", op.Code)
	}
	n, err := strconv.Atoi(op.Attributes[0].Value)
	if err != nil || n <= 0 || n > 1<<20 {
		return 0, fmt.Errorf("invalid size on %s", op.Code)
	}
	return n, nil
}

func (f *function) signature(op optir.Operation, result optir.Type, types ...optir.Type) bool {
	if len(op.Results) != 1 || op.Results[0].Type != result || len(op.Operands) != len(types) {
		return false
	}
	for i, t := range types {
		if f.types[op.Operands[i]] != t {
			return false
		}
	}
	return true
}

func (f *function) rawArgs(b *binary, op optir.Operation) {
	for _, id := range op.Operands {
		f.get(b, id)
	}
}

func trapIf(b *binary) { b.op(0x04, 0x40, 0, 0x0b) }
func (f *function) indexAddr(b *binary, op optir.Operation, stride, access int) error {
	ids := op.Operands
	if len(ids) < 3 || f.types[ids[0]] != "u32" || f.types[ids[1]] != "u32" {
		return fmt.Errorf("invalid linear view")
	}
	width, signed, ok := integerShape(f.types[ids[2]])
	if !ok || signed {
		return fmt.Errorf("invalid view index")
	}
	// Check length first so subtracting the access width cannot wrap.
	// This guard is loop-invariant for repeated loads of the same view.
	if access > 1 {
		f.get(b, ids[1])
		b.i32(int32(access))
		b.op(0x49)
		trapIf(b)
	}
	f.get(b, ids[2])
	f.get(b, ids[1])
	if access > 1 {
		b.i32(int32(access - 1))
		b.op(0x6b)
	}
	if width == 64 {
		b.op(0xad, 0x5a)
	} else {
		b.op(0x4f)
	}
	trapIf(b)
	f.get(b, ids[0])
	f.get(b, ids[2])
	if width == 64 {
		b.op(0xa7)
	}
	if stride != 1 {
		b.i32(int32(stride))
		b.op(0x6c)
	}
	b.op(0x6a)
	return nil
}

func (f *function) storageOp(b *binary, op optir.Operation, functions map[string]*function) error {
	bad := func() error { return fmt.Errorf("malformed %s", op.Code) }
	if len(op.Attributes) != 1 || op.Attributes[0].Name != optir.AttributeValue {
		return bad()
	}
	effects := optir.LinearStorageEffects(op.Code, op.Attributes[0].Value)
	if !slices.Equal(effects, op.Effects) {
		return fmt.Errorf("malformed effects on %s", op.Code)
	}
	if op.Code == optir.OpLinearSIMD {
		return f.simdOp(b, op, functions)
	}
	if op.Code == optir.OpLinearData || op.Code == optir.OpLinearSlot {
		at, ok := f.slots[op.Results[0].ID]
		if !ok || !f.signature(op, "u32") {
			return bad()
		}
		b.i32(int32(at))
		return nil
	}
	n, err := linearSize(op)
	if err != nil {
		return err
	}
	switch op.Code {
	case optir.OpLinearIndex:
		if len(op.Operands) != 3 || op.Results[0].Type != "u32" {
			return bad()
		}
		return f.indexAddr(b, op, n, 1)
	case optir.OpLinearCopy:
		if !f.signature(op, "()", "u32", "u32") {
			return bad()
		}
		f.rawArgs(b, op)
		b.i32(int32(n))
		b.op(0xfc, 10, 0, 0)
	case optir.OpLinearZero:
		if !f.signature(op, "()", "u32") {
			return bad()
		}
		f.rawArgs(b, op)
		b.i32(0)
		b.i32(int32(n))
		b.op(0xfc, 11, 0)
	case optir.OpLinearLoad, optir.OpLinearStore:
		load := op.Code == optir.OpLinearLoad
		t := op.Results[0].Type
		if load {
			if !f.signature(op, t, "u32") {
				return bad()
			}
		} else {
			if len(op.Operands) != 2 {
				return bad()
			}
			t = f.types[op.Operands[1]]
			if !f.signature(op, "()", "u32", t) {
				return bad()
			}
		}
		width, signed, ok := integerShape(t)
		if !ok || width != n*8 {
			return bad()
		}
		var opcode byte
		if load {
			switch n {
			case 1:
				opcode = 0x2d
				if signed {
					opcode = 0x2c
				}
			case 2:
				opcode = 0x2f
				if signed {
					opcode = 0x2e
				}
			case 4:
				opcode = 0x28
			case 8:
				opcode = 0x29
			}
		} else {
			switch n {
			case 1:
				opcode = 0x3a
			case 2:
				opcode = 0x3b
			case 4:
				opcode = 0x36
			case 8:
				opcode = 0x37
			}
		}
		if opcode == 0 {
			return bad()
		}
		f.rawArgs(b, op)
		b.op(opcode, 0, 0)
		if load {
			return nil
		}
	default:
		return bad()
	}
	b.i32(0)
	return nil
}

func (f *function) simdOp(b *binary, op optir.Operation, functions map[string]*function) error {
	if len(op.Attributes) != 1 {
		return fmt.Errorf("missing vector operation")
	}
	name := op.Attributes[0].Value
	type vecSig struct {
		code   byte
		result optir.Type
		args   []optir.Type
	}
	sig := vecSig{}
	switch name {
	case "load_u8x16":
		sig = vecSig{0, "v128", []optir.Type{"u32", "u32", "u32"}}
	case "store_u8x16":
		sig = vecSig{11, "()", []optir.Type{"u32", "u32", "u32", "v128"}}
	case "tbl_u8x16":
		sig = vecSig{14, "v128", []optir.Type{"v128", "v128"}}
	case "splat_u8x16":
		sig = vecSig{15, "v128", []optir.Type{"u8"}}
	case "and_u8x16":
		sig = vecSig{78, "v128", []optir.Type{"v128", "v128"}}
	case "or_u8x16":
		sig = vecSig{80, "v128", []optir.Type{"v128", "v128"}}
	case "any_u8x16":
		sig = vecSig{83, "Bool", []optir.Type{"v128"}}
	case "shr_u8x16":
		sig = vecSig{109, "v128", []optir.Type{"v128", "u32"}}
	default:
		return fmt.Errorf("unsupported vector operation %s", name)
	}
	if !f.signature(op, sig.result, sig.args...) {
		return fmt.Errorf("invalid operands for %s (%v)", name, op.Operands)
	}
	if sig.code == 0 || sig.code == 11 {
		if err := f.indexAddr(b, op, 1, 16); err != nil {
			return err
		}
		if sig.code == 11 {
			f.get(b, op.Operands[3])
		}
		b.op(0xfd, sig.code, 0, 0)
		if sig.code == 11 {
			b.i32(0)
		}
		return nil
	}
	if sig.code == 109 {
		f.get(b, op.Operands[1])
		b.i32(8)
		b.op(0x4f)
		trapIf(b)
	}
	for _, id := range op.Operands {
		if err := f.emitValue(b, id, functions); err != nil {
			return err
		}
	}
	b.op(0xfd, sig.code)
	return nil
}

// These SIMD instructions are total and consume each operand exactly once.
func pureVectorOp(op optir.Operation) bool {
	if op.Code != optir.OpLinearSIMD || len(op.Attributes) != 1 || len(op.Effects) != 0 {
		return false
	}
	switch op.Attributes[0].Value {
	case "and_u8x16", "or_u8x16", "tbl_u8x16", "splat_u8x16", "any_u8x16":
		return true
	}
	return false
}

// External callers provide offsets into the public part of memory. Internal
// calls may borrow a compiler-owned slot or a read-only pattern table.
func (f *function) storageEntry(heapBase int) binary {
	if heapBase == 0 {
		return nil
	}
	var guards binary
	for i, p := range f.entry.Parameters {
		if p.Type != "u32" {
			continue
		}
		if prefix, ok := strings.CutSuffix(p.Name, "#base"); ok && i+1 < len(f.entry.Parameters) && f.entry.Parameters[i+1].Name == prefix+"#length" {
			guards.local(0x20, uint32(i+1))
			guards.op(0x04, 0x40) // Empty ranges cannot access private bytes.
			guards.local(0x20, uint32(i))
			guards.i32(int32(heapBase))
			guards.op(0x49)
			trapIf(&guards)
			guards.op(0x0b)
		} else if strings.HasSuffix(p.Name, "#address") {
			guards.local(0x20, uint32(i))
			guards.i32(int32(heapBase))
			guards.op(0x49)
			trapIf(&guards)
		}
	}
	if len(guards) == 0 {
		return nil
	}
	body := append(binary{0}, guards...)
	for i := range f.entry.Parameters {
		body.local(0x20, uint32(i))
	}
	body.op(0x10)
	body.u(uint64(f.index))
	body.op(0x0b)
	return body
}
