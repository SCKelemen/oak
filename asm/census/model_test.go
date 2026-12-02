package census

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// TestValidatorStages holds the reading of the validator's sources: each
// stage names the mnemonics it is known to take, and an instruction is
// routed as pathExecutor.run routes it.
func TestValidatorStages(t *testing.T) {
	validator, err := ReadValidator(validatorDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, stage := range Stages {
		t.Logf("%s (%d): %s", stage, len(validator.Mnemonics(stage)), strings.Join(validator.Mnemonics(stage), " "))
	}
	for stage, mnemonics := range map[string][]string{
		StageSystem:  {"dmb", "msr", "isb"},
		StageControl: {"ret", "brk", "bl", "b", "b.", "cbz", "tbnz", "adrl"},
		StageMemory:  {"ldr", "ldrb", "ldrsw", "str", "strh", "stp", "ldp", "ldar", "stlr", "ldxr", "stxr", "stlxr"},
		StageVector:  {"fadd", "fmov", "scvtf", "fcvtzs", "cnt", "addv", "movi", "tbl", "umov"},
		StageInteger: {"add", "sub", "mov", "movz", "movk", "cmp", "csel", "madd", "udiv", "clz", "rbit", "ror", "umulh", "adrp", "lsl"},
	} {
		for _, mnemonic := range mnemonics {
			if validator.ModelAt(stage, mnemonic) != Modeled {
				t.Errorf("the %s stage does not name %s: the census no longer reads that stage's functions as they are written", stage, mnemonic)
			}
		}
	}
	// What no stage models.
	for stage, mnemonic := range map[string]string{StageInteger: "svc", StageVector: "sha256h", StageMemory: "prfm"} {
		if validator.ModelAt(stage, mnemonic) != EmittedOnly {
			t.Errorf("the %s stage is read as naming %s, which the validator has no case for", stage, mnemonic)
		}
	}
	x := func(n int) asm.Register { return asm.Register{Text: "x", Class: asm.ClassX, Num: n} }
	d := asm.Register{Text: "d0", Class: asm.ClassV, Num: 0, Vec: "d", Lane: -1}
	sp := asm.Register{Text: "sp", Class: asm.ClassSP, Num: -1}
	for _, c := range []struct {
		instruction asm.Instruction
		stage       string
	}{
		{asm.Instruction{Mnemonic: "dmb", Operands: []asm.Operand{asm.Option{Name: "ish"}}}, StageSystem},
		{asm.Instruction{Mnemonic: "ret"}, StageControl},
		{asm.Instruction{Mnemonic: "b.", Cond: "eq", Operands: []asm.Operand{asm.Symbol{Name: "l"}}}, StageControl},
		{asm.Instruction{Mnemonic: "ldp", Operands: []asm.Operand{x(29), x(30), asm.Memory{Base: sp, Offset: 16, Mode: asm.MemPostIndex}}}, StageMemory},
		{asm.Instruction{Mnemonic: "str", Operands: []asm.Operand{d, asm.Memory{Base: sp, Offset: 8}}}, StageMemory},
		{asm.Instruction{Mnemonic: "fmov", Operands: []asm.Operand{d, x(1)}}, StageVector},
		{asm.Instruction{Mnemonic: "add", Operands: []asm.Operand{x(0), x(1), asm.Immediate{Value: 1}}}, StageInteger},
		{asm.Instruction{Mnemonic: "svc", Operands: []asm.Operand{asm.Immediate{Value: 0}}}, StageInteger},
	} {
		if got := validator.Stage(c.instruction); got != c.stage {
			t.Errorf("%s is taken by the %s stage, want %s", c.instruction.String(), got, c.stage)
		}
	}
}
