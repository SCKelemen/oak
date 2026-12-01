package compiler

import (
	"fmt"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// everyBuiltinName lists the names the checker gives a meaning of its own in a
// call, by family: the builtins with a fixed name, the atomic operations,
// the checked arithmetic and the conversions over the scalar types, the
// layout queries, the float intrinsics, and the primitive types, whose
// name is a constructor.
func everyBuiltinName() map[string][]string {
	scalars := []string{"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64"}
	var arithmetic, conversions []string
	for _, target := range scalars {
		for _, operation := range []string{"checked", "saturating", "trapping", "wrapping", "trunc", "bits", "widen", "zext", "sext"} {
			for _, last := range append([]string{"add", "sub", "mul", "div"}, scalars...) {
				name := target + "_" + operation + "_" + last
				if !typechecker.CallBuiltinName(name) {
					continue
				}
				if _, _, _, isArithmetic := typechecker.ArithmeticParts(name); isArithmetic {
					arithmetic = append(arithmetic, name)
				} else {
					conversions = append(conversions, name)
				}
			}
		}
	}
	var constructors []string
	for _, name := range []string{"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "int", "uint", "ptr", "uptr", "byte", "rune", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2", "string"} {
		if typechecker.ConstructorTypeName(name) {
			constructors = append(constructors, name)
		}
	}
	return map[string][]string{
		"fixed name":      typechecker.NamedCallBuiltinNames(),
		"atomic":          semir.AtomicBuiltinNames(),
		"arithmetic":      arithmetic,
		"conversion":      conversions,
		"layout query":    {"size_of", "align_of", "offset_of"},
		"float intrinsic": typechecker.FloatIntrinsicNames(),
		"primitive type":  constructors,
	}
}

var declaredNameCode = regexp.MustCompile(`OAK-[A-Z]\d{4}`)

// declaredNameOutcome says which function a call of name reaches when the
// program declares one of that name, at package level or in the body that
// calls it: "declared" (the function, which returns 99), "refused OAK-..."
// (the declaration, or the call where a builtin's rule types it), or
// "builtin" (the program runs and the declared function is not the one
// called).
func declaredNameOutcome(t *testing.T, name string, inBody, built bool) string {
	t.Helper()
	// The program names no builtin of its own, so that every name can be
	// the declared one.
	declaration := name + ": (x: Bool): i32 = 99"
	source := declaration + "\n\nmain: (): i32 = " + name + "(true)\n"
	if inBody {
		source = "main: (): i32 {\n  " + declaration + "\n  " + name + "(true)\n}\n"
	}
	comp := New().WithSource("builtin_name.oak", source)
	model, err := comp.Check().Get()
	if err != nil {
		return "refused " + declaredNameCode.FindString(err.Error())
	}
	_ = model
	if !built {
		if got := interpretCheckedCompilation(t, comp); got != 99 {
			return fmt.Sprintf("builtin (%d)", got)
		}
		return "declared"
	}
	if _, err := comp.EmitC().Get(); err != nil {
		return "refused " + declaredNameCode.FindString(err.Error())
	}
	if _, code, abnormal := buildAndRunFrom(t, "builtin_name_"+name, comp); abnormal || code != 99 {
		return fmt.Sprintf("builtin (%d)", code)
	}
	return "declared"
}

// A function declared under the name of a builtin is the one its name
// calls wherever it is in scope, at package level and in a body alike
// (docs/spec/83-modules.md section 3.4), or its declaration is refused, as
// a function under the name of a primitive type is (OAK-T1003). It is never
// declared and silently not called: `len` declared in a body was, on every
// lane, while `len` at package level was the function.
func TestDeclaredNameOfABuiltinIsCalledOrRefused(t *testing.T) {
	families := everyBuiltinName()
	order := make([]string, 0, len(families))
	for family := range families {
		order = append(order, family)
	}
	sort.Strings(order)
	total := 0
	for _, family := range order {
		names := families[family]
		total += len(names)
		t.Run(family, func(t *testing.T) {
			t.Parallel()
			counts := map[string]int{}
			for _, name := range names {
				// One build for each family's first name holds the
				// build to the interpreter; every name is interpreted.
				lanes := []bool{false}
				if name == names[0] {
					lanes = append(lanes, true)
				}
				for _, built := range lanes {
					atPackage := declaredNameOutcome(t, name, false, built)
					inBody := declaredNameOutcome(t, name, true, built)
					counts[fmt.Sprintf("package level: %s; body: %s", atPackage, inBody)]++
					for where, outcome := range map[string]string{"at package level": atPackage, "in a body": inBody} {
						if strings.HasPrefix(outcome, "builtin") {
							t.Errorf("%s declared %s (built: %v) is not the one called: %s", name, where, built, outcome)
						}
					}
					if atPackage != inBody {
						t.Errorf("%s (built: %v): %s at package level and %s in a body", name, built, atPackage, inBody)
					}
				}
			}
			for outcome, n := range counts {
				t.Logf("%s: %d of %d names and lanes: %s", family, n, len(names), outcome)
			}
		})
	}
	if total < 100 {
		t.Errorf("%d names, want the families of the checker's builtins", total)
	}
}

// The name is the declared function's where the function is in scope, from
// its declaration to the end of its block (docs/spec/10-syntax.md section
// 3), and the builtin's before the declaration and after the block.
func TestBuiltinNameBeforeAndAfterADeclarationInABody(t *testing.T) {
	for name, source := range map[string]string{
		"before the declaration": `main: (): i32 {
  a: [3]u8 = [1, 2, 3]
  n: u32 = len(a)
  len: (x: [3]u8): u32 = u32(39)
  i32_bits_u32(n + len(a))
}
`,
		"after the block": `main: (): i32 {
  a: [3]u8 = [1, 2, 3]
  r: u32 = 0
  true ? {
    len: (x: [3]u8): u32 = u32(36)
    r = len(a)
  } | {
    r = u32(0)
  }
  i32_bits_u32(r + len(a) + len(a))
}
`,
		"declared again in a block inside": `main: (): i32 {
  a: [3]u8 = [1, 2, 3]
  len: (x: [3]u8): u32 = u32(30)
  r: u32 = 0
  true ? {
    len: (x: [3]u8): u32 = u32(12)
    r = len(a)
  } | {
    r = u32(0)
  }
  i32_bits_u32(r + len(a))
}
`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			label := "builtin_scope_" + strings.NewReplacer(" ", "_").Replace(name)
			checkOnEveryLane(t, label, func() Compilation { return New().WithSource(label+".oak", source) }, 42, false)
		})
	}
}
