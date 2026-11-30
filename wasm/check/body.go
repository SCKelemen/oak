package check

import "slices"

type frame struct {
	kind        byte
	height      int
	results     []ValueType // blocks have zero or one; the function frame may have more
	unreachable bool
}

type bodyValidator struct {
	r       *reader
	values  []ValueType
	control []frame
}

func (v *bodyValidator) pop(want ValueType) {
	if v.r.err != nil {
		return
	}
	f := v.control[len(v.control)-1]
	if len(v.values) == f.height {
		if !f.unreachable {
			v.r.fail("operand stack underflow")
		}
		return // polymorphic bottom, only at the unreachable frame's height
	}
	got := v.values[len(v.values)-1]
	v.values = v.values[:len(v.values)-1]
	if want != "" && got != want {
		v.r.fail("operand type %s, expected %s", got, want)
	}
}

func (v *bodyValidator) push(t ValueType) {
	if t == "" || v.r.err != nil {
		return
	}
	if len(v.values) >= maxStack {
		v.r.fail("operand stack limit exceeded")
		return
	}
	v.values = append(v.values, t)
}

func (v *bodyValidator) unreachable() {
	f := &v.control[len(v.control)-1]
	v.values = v.values[:f.height]
	f.unreachable = true
}

func (v *bodyValidator) popAll(types []ValueType) {
	for i := len(types) - 1; i >= 0; i-- {
		v.pop(types[i])
	}
}

func (v *bodyValidator) finishFrame() frame {
	f := v.control[len(v.control)-1]
	v.popAll(f.results)
	if len(v.values) != f.height {
		v.r.fail("extra operands at end of control frame")
	}
	v.control = v.control[:len(v.control)-1]
	return f
}

func validateBody(r *reader, sig signature, functions []signature, totalLocals, instructions *int, tailCalls, memory bool) error {
	if len(sig.parameters) > maxTotalLocals-*totalLocals {
		r.fail("module local count limit exceeded")
		return r.err
	}
	locals := append([]ValueType(nil), sig.parameters...)
	for i, groups := 0, r.count(maxLocals); i < groups && r.err == nil; i++ {
		n := r.count(maxLocals)
		t := r.valueType()
		if n > maxLocals-len(locals) {
			r.fail("local count limit exceeded")
			break
		}
		if n > maxTotalLocals-*totalLocals-len(locals) {
			r.fail("module local count limit exceeded")
			break
		}
		for j := 0; j < n && r.err == nil; j++ {
			locals = append(locals, t)
		}
	}
	*totalLocals += len(locals)
	if *totalLocals > maxTotalLocals {
		r.fail("module local count limit exceeded")
	}
	v := bodyValidator{r: r, control: []frame{{kind: 0xff, results: sig.results}}}
	for r.err == nil && len(v.control) != 0 {
		*instructions++
		if *instructions > MaxInstructions {
			r.fail("instruction limit exceeded")
			break
		}
		ins := r.instruction(tailCalls, memory)
		if r.err != nil {
			break
		}
		op := ins.Opcode
		switch op {
		case 0x00: // unreachable
			v.unreachable()
		case 0x01: // nop
		case 0x02, 0x03, 0x04: // block, loop, if; no block parameters/type indices
			if op == 0x04 {
				v.pop(I32)
			}
			var end []ValueType
			switch byte(ins.Immediate) {
			case 0x40:
			case 0x7f:
				end = []ValueType{I32}
			case 0x7b:
				end = []ValueType{V128}
			case 0x7e:
				end = []ValueType{I64}
			default:
				r.fail("unsupported block type")
			}
			if len(v.control) >= maxControlDepth {
				r.fail("control depth limit exceeded")
				break
			}
			v.control = append(v.control, frame{kind: op, height: len(v.values), results: end})
		case 0x05: // else validates the then arm, then starts a fresh arm
			f := v.finishFrame()
			if f.kind != 0x04 {
				r.fail("else without matching if")
				break
			}
			v.control = append(v.control, frame{kind: 0x05, height: f.height, results: f.results})
		case 0x0b: // end
			f := v.finishFrame()
			if f.kind == 0x04 && len(f.results) != 0 {
				r.fail("result-producing if requires else")
			}
			if len(v.control) != 0 {
				for _, t := range f.results {
					v.push(t)
				}
			}
		case 0x0c, 0x0d: // br / br_if
			depth := uint32(ins.Immediate)
			if uint64(depth) >= uint64(len(v.control)) {
				r.fail("unknown branch depth %d", depth)
				break
			}
			if op == 0x0d {
				v.pop(I32)
			}
			label := v.control[len(v.control)-1-int(depth)]
			if label.kind != 0x03 {
				v.popAll(label.results)
			}
			if op == 0x0c {
				v.unreachable()
			} else if label.kind != 0x03 {
				for _, t := range label.results {
					v.push(t)
				}
			}
		case 0x0f: // return
			v.popAll(sig.results)
			v.unreachable()
		case 0x10, 0x12: // call and return_call, including forward and recursive references
			idx := uint32(ins.Immediate)
			if uint64(idx) >= uint64(len(functions)) {
				r.fail("unknown call index %d", idx)
				break
			}
			callee := functions[idx]
			v.popAll(callee.parameters)
			if op == 0x12 {
				if !slices.Equal(callee.results, sig.results) {
					r.fail("return_call results disagree with caller")
				}
				v.unreachable()
			} else {
				for _, t := range callee.results {
					v.push(t)
				}
			}
		case 0x1a:
			v.pop("") // drop
		case 0x20, 0x21, 0x22: // local.get / set / tee
			idx := uint32(ins.Immediate)
			if uint64(idx) >= uint64(len(locals)) {
				r.fail("unknown local index %d", idx)
				break
			}
			if op != 0x20 {
				v.pop(locals[idx])
			}
			if op != 0x21 {
				v.push(locals[idx])
			}
		case 0x3f:
			v.push(I32)
		case 0x29:
			v.pop(I32)
			v.push(I64)
		case 0x36, 0x3a, 0x3b:
			v.pop(I32)
			v.pop(I32)
		case 0x37:
			v.pop(I64)
			v.pop(I32)
		case 0xfc:
			v.pop(I32)
			v.pop(I32)
			v.pop(I32)
		case 0xfd:
			switch ins.Immediate {
			case 0, 15:
				v.pop(I32)
				v.push(V128)
			case 11:
				v.pop(V128)
				v.pop(I32)
			case 12:
				v.push(V128)
			case 13, 14, 35, 78, 80, 81, 113, 115:
				v.pop(V128)
				v.pop(V128)
				v.push(V128)
			case 83, 100:
				v.pop(V128)
				v.push(I32)
			case 109:
				v.pop(I32)
				v.pop(V128)
				v.push(V128)
			}
		case 0x28, 0x2c, 0x2d, 0x2e, 0x2f:
			v.pop(I32)
			v.push(I32)
		case 0x41:
			v.push(I32)
		case 0x42:
			v.push(I64)
		case 0x45, 0x68, 0x69: // i32.eqz, i32.ctz, i32.popcnt
			v.pop(I32)
			v.push(I32)
		case 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b, 0x4c, 0x4d, 0x4e, 0x4f:
			v.pop(I32)
			v.pop(I32)
			v.push(I32)
		case 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a:
			v.pop(I64)
			v.pop(I64)
			v.push(I32)
		case 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73:
			v.pop(I32)
			v.pop(I32)
			v.push(I32)
		case 0x7c, 0x7d, 0x7e, 0x7f, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85:
			v.pop(I64)
			v.pop(I64)
			v.push(I64)
		// Scalar v2 additions. Shift counts are operands of the shifted width;
		// type validation cannot establish Oak's count < width guard.
		case 0x74, 0x76: // i32.shl, i32.shr_u
			v.pop(I32)
			v.pop(I32)
			v.push(I32)
		case 0x86, 0x88: // i64.shl, i64.shr_u
			v.pop(I64)
			v.pop(I64)
			v.push(I64)
		case 0xa7: // i32.wrap_i64
			v.pop(I64)
			v.push(I32)
		case 0xac, 0xad: // i64.extend_i32_s, i64.extend_i32_u
			v.pop(I32)
			v.push(I64)
		default:
			r.fail("unsupported opcode 0x%02x", op)
		}
	}
	return r.done()
}
