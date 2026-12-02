package census

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// TestForms holds the definition of a form: what the shape of each kind of
// operand is, and that it names no register and no value.
func TestForms(t *testing.T) {
	x := func(n int) asm.Register { return asm.Register{Class: asm.ClassX, Num: n} }
	w := func(n int) asm.Register { return asm.Register{Class: asm.ClassW, Num: n} }
	sp := asm.Register{Class: asm.ClassSP, Num: -1}
	view := func(n int, vec string) asm.Register {
		return asm.Register{Class: asm.ClassV, Num: n, Vec: vec, Lane: -1}
	}
	lane := func(n int, vec string, index int) asm.Register {
		return asm.Register{Class: asm.ClassV, Num: n, Vec: vec, Lane: index}
	}
	index := w(3)
	labels := map[string]bool{"loop": true}
	for _, c := range []struct {
		mnemonic string
		cond     string
		operands []asm.Operand
		want     string
	}{
		{"ret", "", nil, "ret"},
		{"add", "", []asm.Operand{x(0), x(1), asm.Immediate{Value: 8}}, "add x, x, #imm"},
		{"add", "", []asm.Operand{x(9), x(10), asm.Immediate{Value: 4095}}, "add x, x, #imm"},
		{"add", "", []asm.Operand{x(0), x(1), asm.Immediate{Value: 1, Shift: 12}}, "add x, x, #imm lsl #s"},
		{"add", "", []asm.Operand{w(0), w(1), w(2)}, "add w, w, w"},
		{"add", "", []asm.Operand{x(0), sp, asm.Immediate{Value: 16}}, "add x, sp, #imm"},
		{"sub", "", []asm.Operand{sp, sp, asm.Immediate{Value: 32}}, "sub sp, sp, #imm"},
		{"add", "", []asm.Operand{x(0), x(1), asm.Shifted{Reg: x(2), Kind: "lsl", Amount: 3}}, "add x, x, x lsl #s"},
		{"add", "", []asm.Operand{x(0), x(1), asm.Extended{Reg: w(2), Kind: "uxtw", Amount: 2}}, "add x, x, w uxtw #s"},
		{"add", "", []asm.Operand{x(0), x(1), asm.Extended{Reg: w(2), Kind: "uxtw"}}, "add x, x, w uxtw"},
		{"add", "", []asm.Operand{x(0), x(0), asm.Symbol{Name: "table", Lo12: true}}, "add x, x, :lo12:sym"},
		{"mov", "", []asm.Operand{w(0), w(31)}, "mov w, wzr"},
		{"mov", "", []asm.Operand{x(0), x(31)}, "mov x, xzr"},
		{"movz", "", []asm.Operand{w(8), asm.Immediate{Value: 93}}, "movz w, #imm"},
		{"movk", "", []asm.Operand{x(8), asm.Immediate{Value: 2, Shift: 16}}, "movk x, #imm lsl #s"},
		{"fmov", "", []asm.Operand{view(0, "d"), asm.FloatImmediate{Value: 1.5}}, "fmov d, #fimm"},
		{"fmov", "", []asm.Operand{view(0, "s"), w(1)}, "fmov s, w"},
		{"fadd", "", []asm.Operand{view(0, "d"), view(1, "d"), view(2, "d")}, "fadd d, d, d"},
		{"cnt", "", []asm.Operand{view(0, "8b"), view(0, "8b")}, "cnt v.8b, v.8b"},
		{"umov", "", []asm.Operand{w(0), lane(0, "b", 0)}, "umov w, v.b[i]"},
		{"umov", "", []asm.Operand{w(0), lane(3, "b", 7)}, "umov w, v.b[i]"},
		{"tbl", "", []asm.Operand{view(0, "16b"), asm.RegisterList{Regs: []asm.Register{view(1, "16b")}}, view(2, "16b")}, "tbl v.16b, {v.16b}, v.16b"},
		{"ldr", "", []asm.Operand{x(0), asm.Memory{Base: x(1)}}, "ldr x, [x]"},
		{"ldr", "", []asm.Operand{w(0), asm.Memory{Base: sp, Offset: 24}}, "ldr w, [sp, #imm]"},
		{"ldr", "", []asm.Operand{view(0, "q"), asm.Memory{Base: x(1), Offset: 16}}, "ldr q, [x, #imm]"},
		{"stp", "", []asm.Operand{x(29), x(30), asm.Memory{Base: sp, Offset: -16, Mode: asm.MemPreIndex}}, "stp x, x, [sp, #imm]!"},
		{"ldp", "", []asm.Operand{x(29), x(30), asm.Memory{Base: sp, Offset: 16, Mode: asm.MemPostIndex}}, "ldp x, x, [sp], #imm"},
		{"ldrb", "", []asm.Operand{w(0), asm.Memory{Base: x(1), Index: &index, Extend: "uxtw"}}, "ldrb w, [x, w, uxtw]"},
		{"ldr", "", []asm.Operand{w(0), asm.Memory{Base: x(1), Index: &index, Extend: "uxtw", Shift: 2}}, "ldr w, [x, w, uxtw #s]"},
		{"b", "", []asm.Operand{asm.Symbol{Name: "loop"}}, "b label"},
		{"b", "", []asm.Operand{asm.Symbol{Name: "other_function"}}, "b sym"},
		{"bl", "", []asm.Operand{asm.Symbol{Name: "callee"}}, "bl sym"},
		{"b.", "hs", []asm.Operand{asm.Symbol{Name: "loop"}}, "b.cond label"},
		{"b.", "eq", []asm.Operand{asm.Symbol{Name: "loop"}}, "b.cond label"},
		{"cbz", "", []asm.Operand{w(0), asm.Symbol{Name: "loop"}}, "cbz w, label"},
		{"csel", "", []asm.Operand{w(0), w(1), w(2), asm.Condition{Code: "lo"}}, "csel w, w, w, cond"},
		{"dmb", "", []asm.Operand{asm.Option{Name: "ish"}}, "dmb ish"},
		{"svc", "", []asm.Operand{asm.Immediate{Value: 0}}, "svc #imm"},
	} {
		got := FormOf(asm.Instruction{Mnemonic: c.mnemonic, Cond: c.cond, Operands: c.operands}, labels).String()
		if got != c.want {
			t.Errorf("the form is %q, want %q", got, c.want)
		}
	}

	// A function's forms take its own labels.
	fn := &asm.Function{Items: []asm.Item{
		asm.Label{Name: "again"},
		asm.Instruction{Mnemonic: "b", Operands: []asm.Operand{asm.Symbol{Name: "again"}}},
		asm.Instruction{Mnemonic: "b", Operands: []asm.Operand{asm.Symbol{Name: "elsewhere"}}},
	}}
	if forms := FormsOf(fn); len(forms) != 2 || forms[0].String() != "b label" || forms[1].String() != "b sym" {
		t.Errorf("the forms of a function are %v", forms)
	}
}

// TestLists holds the format of a list: it reads back as it was written,
// sorted, and a line that is not one is refused.
func TestLists(t *testing.T) {
	lines := []Line{
		{Form: Form{Mnemonic: "ret"}, Stage: StageControl, Model: Modeled, Count: 7},
		{Form: Form{Mnemonic: "add", Operands: "x, x, #imm"}, Stage: StageInteger, Model: Modeled, Count: 3},
		{Form: Form{Mnemonic: "add", Operands: "w, w, w"}, Stage: StageInteger, Model: Modeled, Count: 1},
		{Form: Form{Mnemonic: "svc", Operands: "#imm"}, Stage: StageInteger, Model: EmittedOnly, Count: 1},
	}
	text := Format("linux/arm64", lines)
	read, err := Parse("list", text)
	if err != nil {
		t.Fatal(err)
	}
	if len(read) != 4 || read[0].Form.String() != "add w, w, w" || read[1].Form.String() != "add x, x, #imm" || read[2].Form.String() != "ret" || read[2].Form.Operands != "" || read[3].Model != EmittedOnly || read[1].Count != 3 {
		t.Errorf("the list reads back as %+v", read)
	}
	if again := Format("linux/arm64", read); string(again) != string(text) {
		t.Errorf("the list is not written again as it was:\n%s", again)
	}
	if !strings.Contains(string(text), "ret\t-\tcontrol\tmodeled\t7\n") {
		t.Errorf("a form without operands is not spelled with a dash:\n%s", text)
	}
	for _, bad := range []string{
		"add\tx, x, x\tinteger\tmodeled\n",                                            // four fields
		"add\tx, x, x\tinteger\tsometimes\t1\n",                                       // not a model
		"add\tx, x, x\tinteger\tmodeled\tmany\n",                                      // not a count
		"add\tx, x, x\tinteger\tmodeled\t0\n",                                         // nothing seen
		"\tx, x, x\tinteger\tmodeled\t1\n",                                            // no mnemonic
		"sub\tx, x, x\tinteger\tmodeled\t1\nadd\tx, x, x\tinteger\tmodeled\t1\n",      // not sorted
		"add\tx, x, x\tinteger\tmodeled\t1\nadd\tx, x, x\tinteger\temitted-only\t1\n", // twice
	} {
		if _, err := Parse("list", []byte(bad)); err == nil {
			t.Errorf("this list is accepted:\n%s", bad)
		}
	}
	// What only the counts tell apart is one list.
	more := append([]Line(nil), lines...)
	more[0].Count = 99
	if string(withoutCounts(Format("linux/arm64", more))) != string(withoutCounts(text)) {
		t.Error("two lists that differ in their counts are told apart")
	}
	if compareLists(lines, more) != "" {
		t.Errorf("two lists that differ in their counts differ: %s", compareLists(lines, more))
	}
	fewer := lines[1:]
	difference := compareLists(lines, append(fewer[:len(fewer):len(fewer)], Line{Form: Form{Mnemonic: "umulh", Operands: "x, x, x"}, Stage: StageInteger, Model: Modeled, Count: 1}))
	if !strings.Contains(difference, "emitted and not in the list (1)") || !strings.Contains(difference, "umulh x, x, x") || !strings.Contains(difference, "in the list and no longer emitted (1)") || !strings.Contains(difference, "ret") {
		t.Errorf("an added and a removed form are reported as:\n%s", difference)
	}
}
