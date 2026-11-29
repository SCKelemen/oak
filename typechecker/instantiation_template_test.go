package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// ADTInstantiationTemplate names the declaration behind an instantiation by
// the symbol the checker gave it (docs/spec/20-types.md section 11.2,
// docs/spec/30-adts-patterns.md section 1a). The cases are the ones a
// reading of the symbol's text gets wrong: Label[A, B] and Label_A[B] share
// the spelling `Label_A_B`, the source declares a `Wrap_u8` of its own
// beside Wrap[u8], and Wrap[Wrap[u8]] nests an allocated symbol in its own.
func TestADTInstantiationTemplateNamesTheDeclaration(t *testing.T) {
	source := `
A: type = First | Last
B: type = Early | Late
Label[P, Q]: type = Small: u8 | None
Label_A[T]: type = Large: u16 | Missing
Wrap[T]: type = Item: T | Empty
Wrap_u8: type = Local | Other
pick[T]: (x: T): T = x

one: (): Label[A, B] = .Small(u8(4))
two: (): Label_A[B] = .Large(u16(6))
sum: (): Wrap[u8] = .Item(u8(5))
nested: (): Wrap[Wrap[u8]] = .Item(sum())
local: (): Wrap_u8 = .Local
picked: (): u8 = pick[u8](u8(1))
`
	program := parseProgram(source)
	tc := setupTypeChecker(source)
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}
	// Each function's body is one constructor: the symbol the checker
	// resolved it to, and the declaration that symbol instantiates.
	templates := map[string]string{"one": "Label", "two": "Label_A", "sum": "Wrap", "nested": "Wrap"}
	symbols := map[string]string{}
	for _, stmt := range program.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || fn.Name == nil {
			continue
		}
		constructor, isConstructor := fn.Body.(*ast.VariantExpression)
		if !isConstructor {
			continue
		}
		symbol, resolved := tc.VariantResolution(constructor)
		if !resolved {
			t.Fatalf("%s: the checker recorded no resolution for .%s", fn.Name.Value, constructor.Variant.Value)
		}
		symbols[fn.Name.Value] = symbol
		template, isInstantiation := tc.ADTInstantiationTemplate(symbol)
		if want, generic := templates[fn.Name.Value]; generic {
			if !isInstantiation || template != want {
				t.Errorf("%s: ADTInstantiationTemplate(%q) = %q, %v; want %q", fn.Name.Value, symbol, template, isInstantiation, want)
			}
		} else if isInstantiation || symbol != "Wrap_u8" {
			// A constructor of a plain sum type resolves to its declaration.
			t.Errorf("%s: resolved to %q, an instantiation of %q (%v); want the declared Wrap_u8", fn.Name.Value, symbol, template, isInstantiation)
		}
	}
	if len(symbols) != len(templates)+1 {
		t.Fatalf("resolved %d constructors, want %d: %v", len(symbols), len(templates)+1, symbols)
	}
	// The fixture holds what it claims: the two tuples that share a
	// spelling have two symbols, and the declared Wrap_u8 kept its name.
	if symbols["one"] == symbols["two"] {
		t.Errorf("Label[A, B] and Label_A[B] share the symbol %q", symbols["one"])
	}
	if symbols["sum"] == "Wrap_u8" {
		t.Errorf("Wrap[u8] took the name of the declared type Wrap_u8")
	}
	// The record is the one the backends emit from: every instantiation
	// they are handed answers with its own template. There are four:
	// Label[A, B], Label_A[B], Wrap[u8] and Wrap[Wrap[u8]].
	instantiations := tc.ADTInstantiations()
	if len(instantiations) != 4 {
		t.Errorf("recorded %d instantiations, want 4: %v", len(instantiations), instantiations)
	}
	for _, inst := range instantiations {
		if template, ok := tc.ADTInstantiationTemplate(inst.MangledName()); !ok || template != inst.ADT {
			t.Errorf("ADTInstantiationTemplate(%q) = %q, %v; want %q", inst.MangledName(), template, ok, inst.ADT)
		}
	}
	// Nothing else is an instantiation of a type: not a declared type, a
	// template, or a name the program never used.
	for _, name := range []string{"Wrap_u8", "Wrap", "Label", "A", "pick", "Wrap_u16", ""} {
		if template, ok := tc.ADTInstantiationTemplate(name); ok {
			t.Errorf("ADTInstantiationTemplate(%q) = %q; want no instantiation", name, template)
		}
	}
	// A specialized function shares the symbol table with the types
	// (section 11.2) and is not one of them. The checker rewrote the call
	// in `picked` to the specialization's symbol.
	sawSpecialization := false
	for _, stmt := range program.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || fn.Name == nil || fn.Name.Value != "picked" {
			continue
		}
		sawSpecialization = true
		call, isCall := fn.Body.(*ast.InvocationExpression)
		if !isCall {
			t.Fatalf("picked: the body is %T, want a call", fn.Body)
		}
		callee, isName := call.Function.(*ast.Identifier)
		if !isName {
			t.Fatalf("picked: the callee is %T, want the specialization's name", call.Function)
		}
		if specialized, known := tc.specializationNames[callee.Value]; !known || specialized.ADT != "pick" {
			t.Fatalf("picked: the callee %q is not a recorded specialization of pick: %+v", callee.Value, specialized)
		}
		if template, ok := tc.ADTInstantiationTemplate(callee.Value); ok {
			t.Errorf("ADTInstantiationTemplate(%q) = %q; a specialized function is not a type", callee.Value, template)
		}
	}
	if !sawSpecialization {
		t.Fatal("the checked program has no function named picked")
	}
}
