package prove

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/typechecker"
)

// The compiled witness (docs/spec/125-verification.md section 4). An
// exhaustively decided theorem was evaluated by the interpreter; `oak
// prove --witness` evaluates it in the compiled program as well, so a law
// about the backend's own lowering (a protocol's table, an intrinsic's
// portable form) is checked where it runs. The witness is a syntax
// rewrite that preserves the original `main`. A fresh process entry loops over
// the same domains through the width-conversion rows, calls each theorem, and exits with
// the 1-based index of the first theorem that fails, zero when all hold.
// Parameters the driver can enumerate are u8, u16, i8, i16, Bool, and
// payload-free sum types (declared, or a protocol's state type); a theorem
// with any other parameter is left to the interpreter's verdict.

// WitnessBatchSize is the number of one-based failure indices an ordinary
// program exit status can transmit. Zero means every row in the batch passed.
const WitnessBatchSize = 255

// WitnessPlan is what the rewrite covered, in the order the driver checks.
type WitnessPlan struct {
	Covered []string
	Skipped map[string]string
}

// WitnessRewrite builds the rewrite that installs the driver for the
// decided theorems among results whose domains it enumerates within
// DefaultCases, reporting into plan.
func WitnessRewrite(results []Result, plan *WitnessPlan) func(*compiler.SyntaxTree) error {
	return WitnessRewriteWithin(results, DefaultCases, plan)
}

// WitnessRewriteWithin is WitnessRewrite with the case bound given: a
// decided theorem is witnessed whichever decider settled it (the compiled
// program is checked against the statement, not against the interpreter),
// as long as the product of its parameter domains is within cases.
func WitnessRewriteWithin(results []Result, cases int, plan *WitnessPlan) func(*compiler.SyntaxTree) error {
	if cases <= 0 {
		cases = DefaultCases
	}
	// Every decided theorem is a candidate; one the interpreter enumerated
	// is expected to be enumerable by the driver too, so its skip is
	// reported, while a bit-level theorem over wide or aggregate parameters
	// is passed over quietly.
	decided := map[string]bool{}
	exhaustive := map[string]bool{}
	for _, r := range results {
		if r.Status == Decided && !r.Invariant {
			decided[r.Name] = true
			exhaustive[r.Name] = strings.HasPrefix(r.Detail, "all ")
		}
	}
	return func(tree *compiler.SyntaxTree) error {
		plan.Covered = nil
		plan.Skipped = map[string]string{}
		enums := enumDomains(tree)
		var driver strings.Builder
		entry := witnessEntryName(tree.Root)
		fmt.Fprintf(&driver, "%s: (): i32 {\n", entry)
		index := 0
		for _, stmt := range tree.Root.Statements {
			fn, isFn := stmt.(*ast.FunctionStatement)
			if !isFn || !fn.Theorem || fn.Name == nil || !decided[fn.Name.Value] {
				continue
			}
			body, reason := theoremDriver(fn, enums, index+1, cases)
			if reason != "" {
				if exhaustive[fn.Name.Value] {
					plan.Skipped[fn.Name.Value] = reason
				}
				continue
			}
			if index == WitnessBatchSize {
				return fmt.Errorf("prove: more than %d enumerable theorems in one compiled witness batch", WitnessBatchSize)
			}
			index++
			plan.Covered = append(plan.Covered, fn.Name.Value)
			driver.WriteString(body)
		}
		driver.WriteString("  0\n}\n")
		program, errs := parseGenerated(driver.String())
		if len(errs) != 0 {
			return fmt.Errorf("prove: witness driver: %s", strings.Join(errs, "; "))
		}
		tree.AppendEntry(entry, program)
		return nil
	}
}

// witnessEntryName chooses an unused identifier in the already elaborated tree.
func witnessEntryName(root *ast.Program) string {
	const prefix = "wit_entry"
	used := map[string]bool{}
	walkAST(root, func(n ast.Node) {
		if id, ok := n.(*ast.Identifier); ok && strings.HasPrefix(id.Value, prefix) {
			used[id.Value] = true
		}
	})
	for suffix := 0; ; suffix++ {
		name := fmt.Sprintf("%s%d", prefix, suffix)
		if !used[name] {
			return name
		}
	}
}

// enumDomains lists the payload-free sum types the driver can enumerate:
// declared ADTs and each protocol's state type, variants in order.
func enumDomains(tree *compiler.SyntaxTree) map[string][]string {
	domains := map[string][]string{}
	for _, stmt := range tree.Root.Statements {
		switch decl := stmt.(type) {
		case *ast.ADTType:
			if decl.Name == nil || len(decl.TypeParams) != 0 || decl.Refinement != nil {
				continue
			}
			var variants []string
			plain := len(decl.Variants) > 0
			for _, v := range decl.Variants {
				if v.Name == nil || v.Payload != nil || v.Literal != nil {
					plain = false
					break
				}
				variants = append(variants, v.Name.Value)
			}
			if plain {
				domains[decl.Name.Value] = variants
			}
		case *ast.ProtocolDeclaration:
			if decl.Name == nil || decl.Initial == nil {
				continue
			}
			seen := map[string]bool{}
			var states []string
			add := func(id *ast.Identifier) {
				if id != nil && !seen[id.Value] {
					seen[id.Value] = true
					states = append(states, id.Value)
				}
			}
			add(decl.Initial)
			for _, t := range decl.Transitions {
				add(t.From)
				add(t.To)
			}
			domains[decl.Name.Value+"State"] = states
		}
	}
	return domains
}

// theoremDriver writes the nested loops that call one theorem on every
// element of its parameter domains.
func theoremDriver(fn *ast.FunctionStatement, enums map[string][]string, index int, cases int) (string, string) {
	var out strings.Builder
	indent := "  "
	var args []string
	total := 1
	if len(fn.Parameters) > 0 {
		// A single-iteration loop gives these counters their own lexical
		// scope and propagates an early return from any inner loop.
		out.WriteString(indent + "while true {\n")
		indent += "  "
	}
	for _, param := range fn.Parameters {
		typeName, isIdent := param.Type.(*ast.Identifier)
		if !isIdent || param.Variadic {
			return "", fmt.Sprintf("parameter %s: %s is not enumerable by the driver", shownName(param.Name.Value), param.Type.String())
		}
		counter := driverCounter(param)
		var count int
		var value string
		switch typeName.Value {
		case "u8":
			count, value = 256, "u8_trunc_u32("+counter+")"
		case "u16":
			count, value = 65536, "u16_trunc_u32("+counter+")"
		case "i8":
			count, value = 256, "i8_bits_u8(u8_trunc_u32("+counter+"))"
		case "i16":
			count, value = 65536, "i16_bits_u16(u16_trunc_u32("+counter+"))"
		case "Bool":
			count, value = 2, counter+" == u32(1)"
		default:
			variants, isEnum := enums[typeName.Value]
			if !isEnum {
				return "", fmt.Sprintf("parameter %s: %s is not enumerable by the driver", shownName(param.Name.Value), typeName.Value)
			}
			count = len(variants)
			var chain strings.Builder
			for k, variant := range variants {
				if k < count-1 {
					fmt.Fprintf(&chain, "%s == u32(%d) ? ", counter, k)
				}
				fmt.Fprintf(&chain, "%s.%s", typeName.Value, variant)
				if k < count-1 {
					chain.WriteString(" | ")
				}
			}
			value = chain.String()
		}
		if count == 0 || total > cases/count {
			return "", fmt.Sprintf("the domain exceeds %d cases", cases)
		}
		total *= count
		fmt.Fprintf(&out, "%s%s: u32 = 0\n%swhile %s < u32(%d) {\n", indent, counter, indent, counter, count)
		indent += "  "
		args = append(args, value)
	}
	fmt.Fprintf(&out, "%s%s(%s) ? { } | { return i32(%d) }\n", indent, fn.Name.Value, strings.Join(args, ", "), index)
	for i := len(fn.Parameters) - 1; i >= 0; i-- {
		counter := driverCounter(fn.Parameters[i])
		fmt.Fprintf(&out, "%s%s = %s + u32(1)\n", indent, counter, counter)
		indent = indent[:len(indent)-2]
		out.WriteString(indent + "}\n")
	}
	if len(fn.Parameters) > 0 {
		out.WriteString(indent + "break\n  }\n")
	}
	return out.String(), ""
}

// driverCounter is the rank counter the driver loops over for a
// parameter. A theorem's parameters already coexist with every visible
// global, so the driver counts under their names and converts at the
// call, and needs no binding or counter name of its own. A binder of
// generated text (binders.go) is written as the generator writes it, under
// its placeholder, and the driver is read as generated text.
func driverCounter(param *ast.FunctionParameter) string {
	if declared, isBinder := ast.CompilerBinderNamed(param.Name.Value); isBinder {
		return binder(declared)
	}
	return param.Name.Value
}

// ApplyWitness folds the compiled run into the results: exit is the
// driver's status (the 1-based index of the first failing theorem, zero
// when all hold).
func ApplyWitness(results []Result, plan WitnessPlan, exit int) []Result {
	if exit < 0 || exit > len(plan.Covered) || len(plan.Covered) > WitnessBatchSize {
		return results
	}
	ranks := make(map[string]int, len(plan.Covered))
	for i, name := range plan.Covered {
		ranks[name] = i + 1
	}
	for i, r := range results {
		rank := ranks[r.Name]
		switch {
		case rank == 0:
		case exit == 0 || rank < exit:
			results[i].Detail += "; witnessed in the compiled program"
		case rank == exit:
			results[i] = Result{Name: r.Name, Status: Refuted, Detail: "the compiled program disagrees with the interpreter (" + r.Detail + ")"}
		}
	}
	return results
}

// WitnessSkips renders the theorems the driver left to the interpreter.
func WitnessSkips(plan WitnessPlan) string {
	if len(plan.Skipped) == 0 {
		return ""
	}
	names := make([]string, 0, len(plan.Skipped))
	for name := range plan.Skipped {
		names = append(names, name)
	}
	sort.Strings(names)
	parts := make([]string, len(names))
	for i, name := range names {
		parts[i] = name + " (" + plan.Skipped[name] + ")"
	}
	return strings.Join(parts, ", ")
}

var _ = typechecker.Theorems
