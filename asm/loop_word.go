package asm

// A W-only loop counter can start in an argument register with unspecified
// upper bits. Couple its low word when the entire function observes only that
// word. An X use even after the loop matters: a zero-trip loop never wrote Wn.
func (x *pathExecutor) loopWordOnly(reg int) bool {
	if !x.wordOnlyChecked {
		x.wordOnlyRegs = x.arm64WordOnlyRegisters()
		x.wordOnlyChecked = true
	}
	return x.wordOnlyRegs&(uint32(1)<<reg) != 0
}

func (x *pathExecutor) arm64WordOnlyRegisters() uint32 {
	if (x.arch != "" && x.arch != ArchArm64) || x.resultArea != nil {
		return 0
	}
	// Only argument and scratch registers can be forgotten. A preserved
	// register's upper half is observable by the caller after a return.
	mask := uint32((1 << 18) - 1)
	if x.hasResult && x.resultReg.Class == ClassX {
		mask &^= 1 << x.resultReg.Num
	}
	for _, item := range x.items {
		ins, ok := item.(Instruction)
		if !ok {
			continue
		}
		switch ins.Mnemonic {
		case "ret":
			if len(ins.Operands) != 0 {
				return 0
			}
		case "b", "b.", "cbz", "cbnz", "tbz", "tbnz":
			target := ins.Operands[len(ins.Operands)-1].(Symbol)
			if _, local := x.labels[target.Name]; !local {
				return 0
			}
		default:
			// Calls can observe argument registers implicitly. Restrict the
			// shortcut to scalar instructions with explicit register uses.
			if !arm64RegisterArithmetic(ins.Mnemonic) {
				return 0
			}
		}
		for _, op := range ins.Operands {
			if r, ok := operandRegister(op); ok && r.Class == ClassX {
				mask &^= 1 << r.Num
			}
		}
	}
	return mask
}

func arm64RegisterArithmetic(mnemonic string) bool {
	switch mnemonic {
	case "mov", "movz", "movn", "movk", "add", "sub", "mul", "and", "orr", "eor", "cmp", "cset", "csel":
		return true
	}
	return false
}
