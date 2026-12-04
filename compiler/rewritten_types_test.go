package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/typechecker"
)

// identitiesOf returns each identity of the two passes in a function, in
// the order of a walk, with the operand it would keep.
func identitiesOf(tc *typechecker.TypeChecker, function *ast.FunctionStatement) (wholes, operands []ast.Expression) {
	walkLoweredNodes(function, func(node ast.Node) {
		expression, isExpression := node.(ast.Expression)
		if !isExpression {
			return
		}
		for _, pass := range []canonicalPass{booleanIdentities, integerIdentities} {
			if operand, _ := pass.identity(tc, expression); operand != nil {
				wholes, operands = append(wholes, expression), append(operands, operand)
			}
		}
	})
	return wholes, operands
}

// A rewrite leaves a part in the place of the whole only where the checker
// gave both one type and the part has that type whatever stands around it
// (compiler/rewritten_types.go). Each line is one identity in a function
// of the same parameters, and whether its operand may stand for it.
func TestTheRuleOfWhatARewriteLeaves(t *testing.T) {
	const prelude = `Small: type = u16 where value < 4
P: type = struct { v: u32 }
id: (v: u32): u32 = v
same[U]: (v: U): U = v
`
	const params = "c: Bool, b: Bool, d: Bool, x: u32, y: u32, n: u8, m: u8, w: u64, s: Small, k: u16, i: int, j: i32, t: [2]u32, p: P"
	for _, tc := range []struct {
		name, result, identity string
		keeps                  bool
	}{
		// What has the operator's type by itself.
		{"a name", "u32", "x + 0", true},
		{"a name beside a typed zero", "u32", "u32(0) + x", true},
		{"a name beside a narrower zero", "u32", "x + u8(0)", true},
		{"a sum of a name and a literal", "u32", "(x + 1) * 1", true},
		{"a sum of a literal and a name", "u32", "u32(1) * (1 + x)", true},
		{"a sum of a name and a conditional of literals", "u32", "(x + (c ? 1 | 2)) + 0", true},
		{"a negated name", "u32", "-x - 0", true},
		{"a call", "u32", "id(x) / 1", true},
		{"a generic call", "u32", "same(x) | 0", true},
		{"an element", "u32", "t[0] ^ 0", true},
		{"a field", "u32", "p.v << 0", true},
		{"a constructor over a literal", "u32", "u32(7) + 0", true},
		{"an int beside a literal zero", "int", "i + 0", true},
		{"a Bool name", "Bool", "b && true", true},
		{"a comparison of literals", "Bool", "(1 < 2) || false", true},
		{"a comparison of a literal past int", "Bool", "(4294967295 > w) == true", true},
		{"a negation", "Bool", "true && !b", true},
		{"a double negation", "Bool", "!!b", true},
		{"a conjunction", "Bool", "false != (b && d)", true},
		// What has another type than the operator's.
		{"a narrower name beside a wider zero", "u32", "n + u32(0)", false},
		{"a refined name", "u16", "s + 0", false},
		{"a refined name beside a typed zero", "u16", "u16(0) + s", false},
		{"a refined name times one", "u16", "s * 1", false},
		{"a refined name shifted by zero", "u16", "s << 0", false},
		{"an int beside an i32 zero", "i32", "i32(0) + i", false},
		{"an int with an i32 zero on its right", "i32", "i + i32(0)", false},
		// What has the operator's type from its position.
		{"a literal", "u32", "u32(0) + 7", false},
		{"a negated literal", "i32", "i32(0) + -7", false},
		{"a sum of literals", "u32", "u32(1) * (7 + 8)", false},
		{"a complement of a literal", "u32", "u32(0) | ^7", false},
		{"a conditional of literals", "u32", "u32(0) + (c ? 7 | 8)", false},
		{"a conditional of literals plus a name", "u32", "((c ? 7 | 8) + x) + 0", false},
		{"a negated conditional of literals", "u32", "u32(0) + -(c ? 7 | 8)", false},
		{"a conditional of names", "u32", "(c ? x | y) + 0", false},
		{"a conditional of narrower names", "u32", "u32(0) + (c ? n | m)", false},
		{"a conditional of a narrower name and a name", "u32", "u32(0) + (c ? n | x)", false},
		// A conditional of Bools: no position expects another type of it.
		{"a conditional of Bool names", "Bool", "(c ? b | d) && true", true},
		{"a conditional of comparisons", "Bool", "(c ? x > 1 | 1 < 2) == true", true},
	} {
		t.Run(strings.ReplaceAll(tc.name, " ", "_"), func(t *testing.T) {
			source := prelude + "f: (" + params + "): " + tc.result + " = " + tc.identity + "\nmain: (): i32 = 0\n"
			model, err := New().WithSource("rule.oak", source).Check().Get()
			if err != nil {
				t.Fatalf("the check: %v", err)
			}
			wholes, operands := identitiesOf(model.TypeChecker, functionNamed(t, model.Tree.Root, "f"))
			if len(wholes) == 0 {
				t.Fatalf("`%s` holds no identity of a pass", tc.identity)
			}
			// The outermost identity is the first a walk meets.
			if got := keepsItsType(model.TypeChecker, wholes[0], operands[0]); got != tc.keeps {
				t.Errorf("`%s` in `%s`: keepsItsType = %v, want %v", operands[0], tc.identity, got, tc.keeps)
			}
		})
	}
}

// The programs the rule is for. In each, `oak vet` accepted the program
// and a build either refused it, under `optimizer failed`, or built a
// program that the check of the rewritten tree typed otherwise than the
// first check (docs/notes/library-language-requests-2026-11.md, D57). The
// identity is left as the program wrote it, and the program gives 42 in
// the interpreter, on the C lane and natively. Without the rule the check
// of the rewritten program finds each of them, and stops the compilation
// as the compiler's own failure.
func TestARewriteLeavesOnlyWhatKeepsItsType(t *testing.T) {
	const refined = "Small: type = u16 where value < 4\n"
	for _, tc := range []struct {
		name, source string
		keeps        []string
		// unheld is what the check of the rewritten program says without
		// the rule.
		unheld string
	}{
		// The operand is refined, and the operator reads it at its base
		// (docs/spec/20-types.md section 12).
		{"a_refined_operand_then_assigned", refined + "f: (s: Small): u16 {\n  q := s + 0\n  q = 9\n  q + 33\n}\nmain: (): i32 = f(3) == u16(42) ? 42 | 7\n",
			[]string{" + 0"}, "refuses"},
		{"a_refined_operand_times_one_then_summed", refined + "f: (s: Small): u16 {\n  q := s * 1\n  q = q + 39\n  q\n}\nmain: (): i32 = f(3) == u16(42) ? 42 | 7\n",
			[]string{" * "}, "refuses"},
		{"a_refined_operand_shifted_by_zero", refined + "f: (s: Small): u16 {\n  q := s << 0\n  q = 42\n  q\n}\nmain: (): i32 = f(3) == u16(42) ? 42 | 7\n",
			[]string{" << "}, "refuses"},
		{"a_refined_operand_inferred", refined + "f: (s: Small): u16 {\n  q := u16(0) + s\n  q + 39\n}\nmain: (): i32 = f(3) == u16(42) ? 42 | 7\n",
			[]string{" + s"}, "types otherwise"},
		// The operand is machine-sized, and the operator has the type of
		// the zero (docs/spec/20-types.md section 11).
		{"an_int_beside_an_i32_zero", "take: (v: i32): i32 = v\nf: (n: int): i32 {\n  q := i32(0) + n\n  take(q)\n}\nmain: (): i32 = f(42) == i32(42) ? 42 | 7\n",
			[]string{" + "}, "refuses"},
		{"a_uint_beside_a_u32_zero", "take: (v: u32): u32 = v\nf: (n: uint): u32 {\n  q := u32(0) + n\n  take(q)\n}\nmain: (): i32 = f(42) == u32(42) ? 42 | 7\n",
			[]string{" + "}, "refuses"},
		{"a_uptr_beside_a_u64_one", "f: (n: uptr): u64 = u64(1) * n\nmain: (): i32 = f(42) == u64(42) ? 42 | 7\n",
			[]string{" * "}, "refuses"},
		{"an_int_beside_an_i32_zero_as_a_generic_argument", "same[U]: (a: U, b: U): U = b\nf: (n: int): i32 = same(i32(0) + n, i32(42))\nmain: (): i32 = f(3) == i32(42) ? 42 | 7\n",
			[]string{" + "}, "refuses"},
		// The operand is a conditional, which has the type its position
		// expects (docs/spec/20-types.md section 3.1).
		{"a_conditional_of_two_widths", "f: (c: Bool, a: u8, b: u32): u32 {\n  q := u32(0) + (c ? a | b)\n  q + 200\n}\nmain: (): i32 = f(true, 100, 1) == u32(300) ? 42 | 7\n",
			[]string{" + c ?"}, "refuses"},
		{"a_conditional_of_two_widths_compared", "f: (c: Bool, a: u8, b: u32): Bool = (u32(0) + (c ? a | b)) + 200 == u32(300)\nmain: (): i32 = f(true, 100, 1) ? 42 | 7\n",
			[]string{" + c ?"}, "refuses"},
		{"a_conditional_of_a_refined_and_a_base_name", refined + "f: (c: Bool, s: Small, b: u16): u16 {\n  q := u16(0) + (c ? s | b)\n  q = 42\n  q\n}\nmain: (): i32 = f(true, 3, 1) == u16(42) ? 42 | 7\n",
			[]string{" + c ?"}, "refuses"},
		{"a_conditional_of_narrower_names", "f: (c: Bool, a: u8, b: u8): u32 {\n  q := u32(0) + (c ? a | b)\n  q + 200\n}\nmain: (): i32 = f(true, 100, 1) == u32(300) ? 42 | 7\n",
			[]string{" + c ?"}, "types otherwise"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			compilation := func() Compilation {
				comp := New().WithSource("kept.oak", tc.source)
				comp.options.InlineHelpers = true
				return comp
			}
			model, err := compilation().Check().Get()
			if err != nil {
				t.Fatalf("the check with the rewrites: %v", err)
			}
			body := functionNamed(t, model.Tree.Root, "f").Body.String()
			for _, operator := range tc.keeps {
				if !strings.Contains(body, operator) {
					t.Errorf("the body of f lost %q: %s", operator, body)
				}
			}
			for _, remark := range model.Optimizations.Remarks {
				if (remark.Transform == OptimizationCanonicalInteger || remark.Transform == OptimizationCanonicalBool) && remark.Function == "f" {
					t.Errorf("an identity of f was rewritten: %+v", remark)
				}
			}

			before := ice.Current()
			unheld := compilation()
			unheld.rewritesUnheld = true
			message := panicOf(func() { _, _ = unheld.Check().Get() })
			phase := ice.Current()
			ice.Resume(before)
			if !strings.Contains(message, "the optimizer rewrote the program into one that the type checker "+tc.unheld) || !strings.Contains(message, " in f, ") {
				t.Errorf("without the rule the check of the rewritten program says %q, want it to say that the type checker %s it, in f", message, tc.unheld)
			} else if phase != ice.Optimize {
				t.Errorf("the failure is reported under %v, want %v", phase, ice.Optimize)
			}

			checkOnEveryLane(t, "kept_"+tc.name, func() Compilation { return New().WithSource("kept.oak", tc.source) }, 42, false)
		})
	}
}

// When the check of the rewritten program does not agree with the first
// check, the compilation stops as the compiler's own failure, in the
// optimization phase (docs/spec/15-diagnostics.md section 13.2). It was
// printed as the program's: `optimizer failed`, with a type error about
// text the program did not write. The report names the rewrites, the
// declaration and the place, and the code of what the checker refused; it
// does not print the checker's words.
func TestTheCheckOfARewrittenProgramIsTheCompilersOwn(t *testing.T) {
	directory := t.TempDir()
	for _, tc := range []struct {
		name, source string
		// file says that the source is a file given alone, which names
		// its file in a diagnostic.
		file bool
		want string
		// unsaid are spellings of the rewritten program, which the report
		// must not hold.
		unsaid []string
	}{
		{"a minus over a sum that became a literal", "f: (): u8 = -(0 + 1)\nmain: (): i32 = f() == u8(255) ? 42 | 7\n", false,
			"the optimizer rewrote the program into one that the type checker refuses, and the program as written is accepted: source.canonical.integer.v1 (add-zero) in f, refused at 1:13 with OAK-T1501",
			[]string{"-1", "literal", "does not fit"}},
		{"a complement that lost its type", "f: (): Bool = (u32(0) | ^4294967294) == u32(1)\nmain: (): i32 = f() ? 42 | 7\n", false,
			"source.canonical.integer.v1 (or-zero) in f, refused at 1:25 with OAK-T1103 (and 2 more)",
			[]string{"complement", "got int"}},
		{"two rules in one function", "Small: type = u16 where value < 4\nf: (s: Small, b: Bool): u16 {\n  q := s + 0\n  q = 9\n  b && true ? q | q * 1\n}\nmain: (): i32 = f(3, true) == u16(9) ? 42 | 7\n", false,
			"source.canonical.bool.v1 (and-identity) and source.canonical.integer.v1 (add-zero, mul-one) in f, refused at 4:7 with OAK-T0603",
			[]string{"literal 9", "refinement"}},
		{"a type that moved", "f: (c: Bool, a: u8, b: u8): u32 {\n  q := u32(0) + (c ? a | b)\n  q + 200\n}\nmain: (): i32 = f(true, 100, 1) == u32(300) ? 42 | 7\n", false,
			"the optimizer rewrote the program into one that the type checker types otherwise, and the program as written is accepted: source.canonical.integer.v1 (add-zero) in f, the expression at 2:20 was checked as u32 and is u8 in the rewritten program (and 4 more)",
			nil},
		{"in a file", "f: (): u8 = -(0 + 1)\nmain: (): i32 = f() == u8(255) ? 42 | 7\n", true,
			"source.canonical.integer.v1 (add-zero) in f, refused at " + filepath.Join(directory, "main.oak") + ":1:13 with OAK-T1501",
			[]string{"-1", "literal"}},
	} {
		t.Run(strings.ReplaceAll(tc.name, " ", "_"), func(t *testing.T) {
			comp := New().WithSource("rewritten.oak", tc.source)
			if tc.file {
				path := filepath.Join(directory, "main.oak")
				if err := os.WriteFile(path, []byte(tc.source), 0o644); err != nil {
					t.Fatal(err)
				}
				comp = New().WithFile(path, tc.source)
			}
			// The program as written is accepted, and so is the program
			// with the rewrites the rule allows.
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("the check of the program as written: %v", err)
			}
			comp.options.InlineHelpers = true
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("the check with the rewrites: %v", err)
			}
			before := ice.Current()
			comp.rewritesUnheld = true
			message := panicOf(func() { _, _ = comp.Check().Get() })
			phase := ice.Current()
			ice.Resume(before)
			if !strings.Contains(message, tc.want) {
				t.Errorf("the failure is\n  %s\nwant it to say\n  %s", message, tc.want)
			}
			if phase != ice.Optimize {
				t.Errorf("the failure is reported under %v, want %v", phase, ice.Optimize)
			}
			for _, unsaid := range tc.unsaid {
				if strings.Contains(message, unsaid) {
					t.Errorf("the failure holds %q, which is the checker's word for the rewritten text:\n  %s", unsaid, message)
				}
			}
		})
	}
}

// What typedAlone says has a type of its own is held to the checker by
// experiment: such an operand is put where a position gives it no type,
// where one gives it its own, where one gives it a wider one, beside a
// name, and as an argument, and in each program the checker accepts, it
// and every part of it have the types they have in the others. The same
// experiment finds the operands that typedAlone refuses to be typed by
// their position, so it would see the function grow too generous, and a
// change of the order the checker reads operands in.
func TestWhatIsTypedAloneKeepsItsTypeInEveryPosition(t *testing.T) {
	const prelude = `Small: type = u16 where value < 4
P: type = struct { v: u32 }
id: (v: u32): u32 = v
same[U]: (v: U): U = v
`
	const params = "c: Bool, b: Bool, d: Bool, x: u32, y: u32, n: u8, m: u8, s: Small, t: [2]u32, p: P"
	// Each position holds the operand as the value of its first
	// statement, or as an operand of that value.
	positions := []struct {
		name string
		body func(operand string) string
		find func(value ast.Expression) ast.Expression
	}{
		{"an inferred binding", func(k string) string { return "  q := " + k + "\n  0\n" }, func(v ast.Expression) ast.Expression { return v }},
		{"a binding of its type", func(k string) string { return "  q: TYPE = " + k + "\n  0\n" }, func(v ast.Expression) ast.Expression { return v }},
		{"a wider binding", func(k string) string { return "  q: WIDE = " + k + "\n  0\n" }, func(v ast.Expression) ast.Expression { return v }},
		{"beside a name on its right", func(k string) string { return "  q := " + k + " OPERATOR PEER\n  0\n" }, func(v ast.Expression) ast.Expression {
			return v.(*ast.InfixExpression).Left
		}},
		{"beside a name on its left", func(k string) string { return "  q := PEER OPERATOR " + k + "\n  0\n" }, func(v ast.Expression) ast.Expression {
			return v.(*ast.InfixExpression).Right
		}},
		{"a generic argument", func(k string) string { return "  q := same(" + k + ")\n  0\n" }, func(v ast.Expression) ast.Expression {
			return v.(*ast.InvocationExpression).Arguments[0]
		}},
	}
	for _, tc := range []struct {
		operand, typ, wide string
		alone              bool
	}{
		{"x", "u32", "u64", true},
		{"(x + 1)", "u32", "u64", true},
		{"(1 + x)", "u32", "u64", true},
		{"(x + (c ? 1 | 2))", "u32", "u64", true},
		{"(x << 1)", "u32", "u64", true},
		{"-x", "u32", "u64", true},
		{"^x", "u32", "u64", true},
		{"id(x)", "u32", "u64", true},
		{"same(x)", "u32", "u64", true},
		{"t[1]", "u32", "u64", true},
		{"p.v", "u32", "u64", true},
		{"u32(7)", "u32", "u64", true},
		{"(n + m)", "u8", "u32", true},
		{"s", "Small", "u32", true},
		{"b", "Bool", "Bool", true},
		{"!b", "Bool", "Bool", true},
		{"(b && d)", "Bool", "Bool", true},
		{"(x > 1)", "Bool", "Bool", true},
		{"(1 < 2)", "Bool", "Bool", true},
		{"7", "u32", "u64", false},
		{"-7", "i32", "i64", false},
		{"(7 + 8)", "u32", "u64", false},
		{"(c ? 7 | 8)", "u32", "u64", false},
		{"((c ? 7 | 8) + x)", "u32", "u64", false},
		{"(c ? x | y)", "u32", "u64", false},
		{"(c ? n | m)", "u8", "u32", false},
		{"(c ? b | d)", "Bool", "Bool", true},
		{"(c ? x > 1 | b)", "Bool", "Bool", true},
	} {
		t.Run(tc.operand, func(t *testing.T) {
			peer, operator := "y", "+"
			switch tc.typ {
			case "Bool":
				peer, operator = "d", "&&"
			case "u8":
				peer = "m"
			case "Small":
				peer = "s"
			case "i32":
				peer = "i32(1)"
			}
			// For each accepted position: the types of the operand and of
			// its parts, in the order of a walk.
			types := map[string][]string{}
			var accepted []string
			for _, position := range positions {
				body := strings.NewReplacer("TYPE", tc.typ, "WIDE", tc.wide, "OPERATOR", operator, "PEER", peer).Replace(position.body(tc.operand))
				source := prelude + "f: (" + params + "): i32 {\n" + body + "}\nmain: (): i32 = 0\n"
				model, err := New().WithSource("alone.oak", source).Check().Get()
				if err != nil {
					continue
				}
				block := functionNamed(t, model.Tree.Root, "f").Body.(*ast.BlockExpression)
				operand := position.find(block.Block.Statements[0].(*ast.VariableDeclaration).Value)
				checked, known := checkedType(model.TypeChecker, operand)
				if !known {
					t.Fatalf("%s: the checker recorded no type for `%s`", position.name, operand)
				}
				if _, alone := typedAlone(model.TypeChecker, operand, checked); alone != tc.alone {
					t.Errorf("%s: typedAlone(`%s`) = %v, want %v", position.name, operand, alone, tc.alone)
				}
				var parts []string
				walkLoweredNodes(&ast.ExpressionStatement{Expression: operand}, func(node ast.Node) {
					if part, isExpression := node.(ast.Expression); isExpression {
						if typ, known := checkedType(model.TypeChecker, part); known {
							parts = append(parts, fmt.Sprintf("`%s`: %s", part, typ))
						}
					}
				})
				types[position.name] = parts
				accepted = append(accepted, position.name)
			}
			if len(accepted) < 2 {
				t.Fatalf("`%s` is accepted in %d positions (%v); the experiment needs two", tc.operand, len(accepted), accepted)
			}
			sort.Strings(accepted)
			same := true
			for _, name := range accepted[1:] {
				if strings.Join(types[name], "; ") != strings.Join(types[accepted[0]], "; ") {
					same = false
				}
			}
			switch {
			case tc.alone && !same:
				t.Errorf("`%s` has a type of its own by typedAlone, and the checker types it by its position:", tc.operand)
				for _, name := range accepted {
					t.Errorf("  %s: %s", name, strings.Join(types[name], "; "))
				}
			case !tc.alone && same:
				t.Errorf("`%s` has no type of its own by typedAlone, and the checker types it the same in %v: %s", tc.operand, accepted, strings.Join(types[accepted[0]], "; "))
			}
		})
	}
}

// An identity removes a zero or a one: a literal, or the builtin
// conversion of one. What is spelled like such a conversion and is none
// stays where the program wrote it. A program may name a refinement like
// a builtin type, and `u8(0)` is then the checked construction of the
// refinement, which traps outside its predicate (docs/spec/20-types.md
// section 12). The pass knew the conversion by the callee's spelling and
// removed the operand with its trap: every built lane gave the value of
// the other operand, where the program stops
// (docs/notes/library-language-requests-2026-11.md, D57). The program
// stops in the interpreter, through C and natively, at every name the
// pass knows a machine integer by.
func TestAnIdentityRemovesOnlyAConstant(t *testing.T) {
	for _, tc := range []struct {
		name, refinement, base, identity string
	}{
		{"a_sum_with_a_zero", "u8", "u16", "x + u8(0)"},
		{"a_sum_with_a_zero_on_the_left", "u16", "u32", "u16(0) + x"},
		{"a_difference", "u32", "u64", "x - u32(0)"},
		{"a_product_with_a_one", "i8", "i16", "x * i8(1)"},
		{"a_product_with_a_one_on_the_left", "i16", "i32", "i16(1) * x"},
		{"a_quotient", "i32", "i64", "x / i32(1)"},
		{"a_disjunction", "u8", "u64", "x | u8(0)"},
		{"an_exclusive_disjunction", "u16", "u64", "u16(0) ^ x"},
		{"a_shift", "u32", "u64", "x << u32(0)"},
		{"a_machine_sized_name", "uint", "u32", "x + uint(0)"},
		{"a_signed_machine_sized_name", "int", "i32", "x * int(1)"},
		{"a_pointer_sized_name", "uptr", "u64", "x - uptr(0)"},
		{"the_widest_name", "u128", "u64", "x | u128(0)"},
		{"an_alias", "byte", "u8", "x + byte(0)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			program := func(predicate string) string {
				return tc.refinement + ": type = " + tc.base + " where value " + predicate + "\n" +
					"f: (x: " + tc.base + "): " + tc.base + " = " + tc.identity + "\n" +
					"main: (): i32 = f(42) == " + tc.base + "(42) ? 42 | 7\n"
			}
			// Outside the predicate the construction stops the program,
			// with the rewrites as without them.
			outside := func() Compilation { return New().WithSource("constant.oak", program("> 5")) }
			build := outside()
			build.options.InlineHelpers = true
			model, err := build.Check().Get()
			if err != nil {
				t.Fatalf("the check with the rewrites: %v", err)
			}
			if body := functionNamed(t, model.Tree.Root, "f").Body.String(); !strings.Contains(body, tc.refinement+"(") {
				t.Errorf("the body of f lost the construction of %s: %s", tc.refinement, body)
			}
			t.Run("interpreter", func(t *testing.T) {
				if said := interpreterStops(t, outside()); !strings.Contains(said, "assertion failed") {
					t.Errorf("the interpreter says %q, want it to stop on the predicate", said)
				}
			})
			t.Run("c", func(t *testing.T) {
				if _, code, abnormal := buildAndRunFrom(t, "constant_"+tc.name, outside()); !abnormal {
					t.Errorf("compiled exit=%d, want a trap", code)
				}
			})
			t.Run("native", func(t *testing.T) {
				if code, abnormal := buildNativeAndRun(t, "constant_"+tc.name+"_native", outside()); !abnormal {
					t.Errorf("native exit=%d, want a trap", code)
				}
			})
			// Inside it the construction is the zero or the one, and the
			// program has the value of the other operand.
			t.Run("inside", func(t *testing.T) {
				checkOnEveryLane(t, "constant_inside_"+tc.name, func() Compilation { return New().WithSource("constant.oak", program("< 4")) }, 42, false)
			})
		})
	}
}

// The builtin conversion of a zero or a one is removed as it was: the
// checker says which call is one (ast.CallIntrinsic), and a local that is
// spelled like a type does not change what the checker resolved.
func TestAnIdentityStillRemovesTheConversionOfAConstant(t *testing.T) {
	const source = `f: (x: u32, u8: u32): u32 {
  a: u32 = x + u32(0)
  b: u32 = u32(1) * a
  c: u32 = b - u8(0)
  c | u32(0)
}
main: (): i32 = f(42, 9) == u32(42) ? 42 | 7
`
	comp := New().WithSource("conversion.oak", source)
	comp.options.InlineHelpers = true
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, remark := range model.Optimizations.Remarks {
		if remark.Transform == OptimizationCanonicalInteger && remark.Function == "f" {
			if !strings.Contains(remark.Message, "canonicalized 4 fixed-width integer expression(s): add-zero=1, mul-one=1, or-zero=1, sub-zero=1;") {
				t.Fatalf("the rewrite of f: %s", remark.Message)
			}
			checkOnEveryLane(t, "conversion_of_a_constant", func() Compilation { return New().WithSource("conversion.oak", source) }, 42, false)
			return
		}
	}
	t.Fatalf("no identity of f was rewritten: %+v", model.Optimizations.Remarks)
}

// The inliner writes a literal argument inside the conversion of its
// parameter's type, so that the body reads a constant
// (compiler/inline.go, literalArgument). Where the program names a
// refinement like that type the conversion is the refinement's
// construction, and no value of the parameter's type: in a type position
// `u8` is the builtin, and `u8(3)` constructs the refinement. The
// expansion wrote the construction, and the check of its boundaries
// stopped every build of a program `oak vet` accepts with an internal
// error. Such a literal is copied into a typed temporary.
func TestALiteralArgumentIsNotWrittenAsARefinementsConstruction(t *testing.T) {
	for _, tc := range []struct {
		name, source string
	}{
		{"a_literal", "u8: type = u16 where value > 5\nh: (k: u8): u16 = u16(k) + 39\nf: (): u16 = h(3)\nmain: (): i32 = f() == u16(42) ? 42 | 7\n"},
		{"a_literal_read_twice", "i16: type = i32 where value > 5\nh: (k: i16): i32 = i32(k) + i32(k) + 36\nf: (): i32 = h(3)\nmain: (): i32 = f() == i32(42) ? 42 | 7\n"},
		{"a_literal_in_operand_position", "u32: type = u64 where value > 5\nh: (k: u32): u64 = u64(k) + 30\nf: (x: u64): u64 = x + h(3)\nmain: (): i32 = f(9) == u64(42) ? 42 | 7\n"},
		{"a_conversion_as_written", "u8: type = u16 where value < 300\nh: (k: u16): u16 = k + 39\nf: (): u16 = h(u8(3))\nmain: (): i32 = f() == u16(42) ? 42 | 7\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("literal.oak", tc.source)
			report, err := comp.Optimizations().Get()
			if err != nil {
				t.Fatalf("the build's check: %v", err)
			}
			if _, expanded := decision(report, OptimizationInlineLeaf, opt.Passed, "f", "inlined h "); !expanded {
				t.Errorf("h is not expanded into f, so the program shows nothing: %v", report.Remarks)
			}
			checkOnEveryLane(t, "literal_argument_"+tc.name, func() Compilation { return New().WithSource("literal.oak", tc.source) }, 42, false)
		})
	}
}

// A call converts the value of its body to the declared result
// (docs/spec/20-types.md section 3.1), and the expansion of a helper puts
// the helper's tail where the call stood. Where nothing reads the value
// no place types it, so a tail that takes its type from the declared
// result stood there without one: the literal of `one: (): u64 =
// 4294967295` in `_ = one()` is an int that int does not hold, `^3` the
// complement of an int, `1 << 40` a shift of an int. The check of the
// expanded program refused each, and every build of a program `oak vet`
// accepts ended on an internal error of the inlining phase. Such a tail
// initializes a typed result temporary, and a tail that has its type by
// itself stands as it did.
func TestAnUnreadTailKeepsTheTypeOfItsResult(t *testing.T) {
	for _, tc := range []struct {
		name, helper, call string
		// temporary says that the tail goes through a typed temporary.
		temporary bool
	}{
		{"a_literal_past_int", "h: (): u64 = 4294967295", "h()", true},
		{"a_complement_of_a_literal", "h: (): u8 = ^3", "h()", true},
		{"a_sum_of_literals", "h: (): u32 = 4294967290 + 10", "h()", true},
		{"a_shift_past_the_width_of_int", "h: (): u64 = 1 << 40", "h()", true},
		{"a_conditional_of_literals", "h: (c: Bool): u32 = c ? 4294967290 | 3", "h(c)", true},
		{"a_negated_literal_past_int", "h: (): i64 = -5000000000", "h()", true},
		{"a_name", "h: (v: u64): u64 = v", "h(x)", false},
		{"a_sum_of_a_name_and_a_literal", "h: (v: u64): u64 = v + 4294967295", "h(x)", false},
		{"a_conditional_of_bools", "h: (c: Bool): Bool = c ? true | false", "h(c)", false},
		{"a_comparison_of_literals", "h: (): Bool = 4294967295 > u64(1)", "h()", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			source := tc.helper + "\nf: (c: Bool, x: u64): i32 {\n  _ = " + tc.call + "\n  42\n}\nmain: (): i32 = f(true, 7)\n"
			comp := New().WithSource("unread.oak", source)
			comp.options.InlineHelpers = true
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatalf("the check with the rewrites: %v", err)
			}
			if _, expanded := decision(model.Optimizations, OptimizationInlineLeaf, opt.Passed, "f", "inlined h "); !expanded {
				t.Fatalf("h is not expanded into f, so the program shows nothing: %v", model.Optimizations.Remarks)
			}
			body := functionNamed(t, model.Tree.Root, "f").Body.String()
			if held := strings.Contains(body, inlinePrefix) && strings.Contains(body, "_r"); held != tc.temporary {
				t.Errorf("a typed temporary holds the tail: %v, want %v: %s", held, tc.temporary, body)
			}
			checkOnEveryLane(t, "unread_"+tc.name, func() Compilation { return New().WithSource("unread.oak", source) }, 42, false)
		})
	}
	// A call that is a statement of its own is unread as a discarded one
	// is, and a tail that is no scalar has no temporary to go through:
	// its call stays. Each of these ended every build on an internal
	// error of the inlining phase.
	for _, tc := range []struct{ name, helper, statement string }{
		{"a_statement_of_its_own", "h: (): u64 = 18446744073709551610", "h()"},
		{"an_array_of_literals", "h: (): [3]u64 = [18446744073709551610, 2, 3]", "_ = h()"},
		{"a_difference_at_the_edge_of_i64", "h: (): i64 = -(9223372036854775807) - 1", "_ = h()"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			source := tc.helper + "\nf: (): i32 {\n  " + tc.statement + "\n  42\n}\nmain: (): i32 = f()\n"
			checkOnEveryLane(t, "unread_"+tc.name, func() Compilation { return New().WithSource("unread.oak", source) }, 42, false)
		})
	}
	// A tail that stops the program stops it where nothing reads it.
	t.Run("a_quotient_by_zero", func(t *testing.T) {
		const source = "h: (v: u32, w: u32): u32 = v / w\nf: (x: u32): i32 {\n  _ = h(x, 0)\n  42\n}\nmain: (): i32 = f(7)\n"
		comp := func() Compilation { return New().WithSource("unread.oak", source) }
		if said := interpreterStops(t, comp()); !strings.Contains(said, "division by zero") {
			t.Errorf("the interpreter says %q, want a division by zero", said)
		}
		if _, code, abnormal := buildAndRunFrom(t, "unread_quotient", comp()); !abnormal {
			t.Errorf("compiled exit=%d, want a trap", code)
		}
		if code, abnormal := buildNativeAndRun(t, "unread_quotient_native", comp()); !abnormal {
			t.Errorf("native exit=%d, want a trap", code)
		}
	})
}
