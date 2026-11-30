package semir

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// The effects of the language are declared once, in effect_classes.go, and
// the compiler reads that table to decide which names an effect clause may
// write (docs/spec/60-effects-allocation.md section 2c). Found after the
// review: the compiler kept its own list, taken from the standard library's
// clauses, so `forbids { Memory.MMIOWrite }` was refused as an undeclared
// effect. These tests keep the table and the constructors from drifting
// apart again.

// effectConstructor is one function of this package that returns an Effect,
// named as the source spells it, with every effect it can build. A
// constructor over an open domain (an allocator, an argument index) gives a
// representative of each shape.
type effectConstructor struct {
	name string
	// resource marks a constructor of resource-authority facts
	// (resource_effects.go), which are not source syntax and which no
	// clause names.
	resource bool
	effects  func(t *testing.T) []Effect
}

var memoryOrders = []MemoryOrder{MemoryOrderRelaxed, MemoryOrderAcquire, MemoryOrderRelease, MemoryOrderAcqRel, MemoryOrderSeqCst}

// atomicBuiltinNames spells every atomic builtin the surface could have:
// each operation at each order, and compare-exchange at each pair.
// LookupAtomicBuiltin decides which of them exist.
func atomicBuiltinNames() []string {
	spelling := map[MemoryOrder]string{
		MemoryOrderRelaxed: "relaxed", MemoryOrderAcquire: "acquire", MemoryOrderRelease: "release",
		MemoryOrderAcqRel: "acq_rel", MemoryOrderSeqCst: "seq_cst",
	}
	var names []string
	for _, operation := range []string{"load", "store", "exchange", "fence", "fetch_add", "fetch_sub", "fetch_and", "fetch_or", "fetch_xor"} {
		for _, order := range memoryOrders {
			names = append(names, "atomic_"+operation+"_"+spelling[order])
		}
	}
	for _, success := range memoryOrders {
		for _, failure := range memoryOrders {
			names = append(names, "atomic_compare_exchange_"+spelling[success]+"_"+spelling[failure])
		}
	}
	return names
}

func effectConstructors() []effectConstructor {
	one := func(build func() Effect) func(*testing.T) []Effect {
		return func(*testing.T) []Effect { return []Effect{build()} }
	}
	must := func(t *testing.T, effect Effect, err error) Effect {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
		return effect
	}
	return []effectConstructor{
		{name: "EffectClass.Effect", effects: func(*testing.T) []Effect {
			var effects []Effect
			for _, class := range EffectClasses() {
				effects = append(effects, class.Effect())
			}
			return effects
		}},
		// The lookup the source checker uses returns what the catalog rows
		// below build (operation_effects_test.go holds it to them).
		{name: "LookupOperationEffect", effects: func(*testing.T) []Effect {
			var effects []Effect
			for _, operation := range OperationEffects() {
				effects = append(effects, operation.Effect)
			}
			return effects
		}},
		{name: "AllocationEffect", effects: func(*testing.T) []Effect {
			return []Effect{AllocationEffect(""), AllocationEffect("request")}
		}},
		{name: "AnyAllocationEffect", effects: one(AnyAllocationEffect)},
		{name: "BlockingEffect", effects: one(BlockingEffect)},
		{name: "SyscallEffect", effects: one(SyscallEffect)},
		{name: "AtomicEffect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, operation := range []AtomicOperation{AtomicLoad, AtomicStore, AtomicRMW, AtomicCompareExchange, AtomicFence} {
				for _, order := range memoryOrders {
					if LegalAtomicOrder(operation, order) {
						effect, err := AtomicEffect(operation, order)
						effects = append(effects, must(t, effect, err))
					}
				}
			}
			return effects
		}},
		{name: "AtomicCompareExchangeEffect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, success := range memoryOrders {
				for _, failure := range memoryOrders {
					if LegalCompareExchangeOrders(success, failure) {
						effect, err := AtomicCompareExchangeEffect(success, failure)
						effects = append(effects, must(t, effect, err))
					}
				}
			}
			return effects
		}},
		{name: "AtomicBuiltinSpec.Effect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, name := range atomicBuiltinNames() {
				if spec, ok := LookupAtomicBuiltin(name); ok {
					effect, err := spec.Effect()
					effects = append(effects, must(t, effect, err))
				}
			}
			return effects
		}},
		{name: "VolatileEffect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, operation := range []VolatileOperation{VolatileRead, VolatileWrite} {
				effect, err := VolatileEffect(operation)
				effects = append(effects, must(t, effect, err))
			}
			return effects
		}},
		{name: "Arm64BarrierSpec.Effect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, member := range Arm64BarrierMembers() {
				spec, ok := LookupArm64Barrier(member)
				if !ok {
					t.Fatalf("barrier %s is listed and not found", member)
				}
				effects = append(effects, spec.Effect())
			}
			return effects
		}},
		{name: "Arm64TLBISpec.Effect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, member := range Arm64TLBIMembers() {
				spec, ok := LookupArm64TLBI(member)
				if !ok {
					t.Fatalf("translation maintenance %s is listed and not found", member)
				}
				effects = append(effects, spec.Effect())
			}
			return effects
		}},
		{name: "MmioSpec.Effect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, spec := range Arm64MmioMembers() {
				effect, err := spec.Effect()
				effects = append(effects, must(t, effect, err))
			}
			return effects
		}},
		{name: "SysRegSpec.ReadEffect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, register := range Arm64SysRegs() {
				effect, err := register.ReadEffect()
				effects = append(effects, must(t, effect, err))
			}
			return effects
		}},
		{name: "SysRegSpec.WriteEffect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, register := range Arm64SysRegs() {
				if register.Access.CanWrite() {
					effect, err := register.WriteEffect()
					effects = append(effects, must(t, effect, err))
				}
			}
			return effects
		}},
		{name: "Arm64EventControlSpec.Effect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, member := range Arm64EventControlMembers() {
				spec, ok := LookupArm64EventControl(member)
				if !ok {
					t.Fatalf("event control %s is listed and not found", member)
				}
				effects = append(effects, spec.Effect())
			}
			return effects
		}},
		{name: "Arm64ControlTransferSpec.Effect", effects: func(t *testing.T) []Effect {
			var effects []Effect
			for _, member := range Arm64ControlTransferMembers() {
				spec, ok := LookupArm64ControlTransfer(member)
				if !ok {
					t.Fatalf("control transfer %s is listed and not found", member)
				}
				effects = append(effects, spec.Effect())
			}
			return effects
		}},

		{name: "ResourceReturnAlias", resource: true, effects: one(func() Effect { return ResourceReturnAlias(0) })},
		{name: "ResourceReturnBorrow", resource: true, effects: one(func() Effect { return ResourceReturnBorrow(0) })},
		{name: "ResourceReturnBorrowMut", resource: true, effects: one(func() Effect { return ResourceReturnBorrowMut(0) })},
		{name: "ResourceReturnTrusted", resource: true, effects: one(ResourceReturnTrusted)},
		{name: "ResourceReturnFresh", resource: true, effects: one(ResourceReturnFresh)},
		{name: "ResourceCallableEffect", resource: true, effects: func(*testing.T) []Effect {
			var effects []Effect
			for _, mode := range []string{ResourceEffectBorrow, ResourceEffectBorrowMut, ResourceEffectConsume} {
				effects = append(effects, ResourceCallableEffect(mode, 0, 1))
			}
			return effects
		}},
		{name: "ResourceCallableReturnFresh", resource: true, effects: one(func() Effect { return ResourceCallableReturnFresh(0) })},
		{name: "ResourceBorrowReceiver", resource: true, effects: one(ResourceBorrowReceiver)},
		{name: "ResourceBorrowMutReceiver", resource: true, effects: one(ResourceBorrowMutReceiver)},
		{name: "ResourceConsumeReceiver", resource: true, effects: one(ResourceConsumeReceiver)},
		{name: "resourceReceiverEffect", resource: true, effects: one(func() Effect { return resourceReceiverEffect(ResourceEffectBorrow) })},
		{name: "ResourceBorrowArgument", resource: true, effects: one(func() Effect { return ResourceBorrowArgument(0) })},
		{name: "ResourceBorrowMutArgument", resource: true, effects: one(func() Effect { return ResourceBorrowMutArgument(0) })},
		{name: "ResourceConsumeArgument", resource: true, effects: one(func() Effect { return ResourceConsumeArgument(0) })},
		{name: "resourceArgumentEffect", resource: true, effects: one(func() Effect { return resourceArgumentEffect(ResourceEffectConsume, 0) })},
	}
}

// effectSource is what the package's source says about effects: the
// functions that return one, and the places that build an Effect or an
// EffectClass from a literal.
type effectSource struct {
	// returning lists the functions whose results include an Effect, as
	// Name or Receiver.Name.
	returning []string
	// literals lists, as "file: function", each non-empty Effect literal
	// that neither EffectClass.Effect nor a resource-authority fact
	// accounts for, and each EffectClass literal outside effectClass.
	literals []string
}

func readEffectSource(t *testing.T) effectSource {
	t.Helper()
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	var found effectSource
	files := 0
	fset := token.NewFileSet()
	isNamed := func(expr ast.Expr, name string) bool {
		ident, ok := expr.(*ast.Ident)
		return ok && ident.Name == name
	}
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		files++
		// checkLiteral judges one composite literal of type named, written
		// in function owner.
		checkLiteral := func(owner, named string, literal *ast.CompositeLit) {
			if len(literal.Elts) == 0 {
				return // the zero value, returned beside an error
			}
			switch named {
			case "Effect":
				if owner == "EffectClass.Effect" {
					return
				}
				for _, element := range literal.Elts {
					if field, ok := element.(*ast.KeyValueExpr); ok && isNamed(field.Key, "Namespace") && isNamed(field.Value, "ResourceEffectNamespace") {
						return
					}
				}
			case "EffectClass":
				if owner == "effectClass" {
					return
				}
			default:
				return
			}
			found.literals = append(found.literals, name+": "+owner+" builds an "+named+" from a literal")
		}
		inspect := func(owner string, root ast.Node) {
			ast.Inspect(root, func(n ast.Node) bool {
				literal, ok := n.(*ast.CompositeLit)
				if !ok {
					return true
				}
				switch typ := literal.Type.(type) {
				case *ast.Ident:
					checkLiteral(owner, typ.Name, literal)
				case *ast.ArrayType:
					// `[]Effect{{...}}`: the elements omit their type.
					if element, ok := typ.Elt.(*ast.Ident); ok {
						for _, item := range literal.Elts {
							if inner, ok := item.(*ast.CompositeLit); ok && inner.Type == nil {
								checkLiteral(owner, element.Name, inner)
							}
						}
					}
				}
				return true
			})
		}
		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok {
				inspect("a package-level declaration", decl)
				continue
			}
			owner := fn.Name.Name
			if fn.Recv != nil && len(fn.Recv.List) == 1 {
				receiver := fn.Recv.List[0].Type
				if star, ok := receiver.(*ast.StarExpr); ok {
					receiver = star.X
				}
				if ident, ok := receiver.(*ast.Ident); ok {
					owner = ident.Name + "." + owner
				}
			}
			if fn.Type.Results != nil {
				for _, result := range fn.Type.Results.List {
					if isNamed(result.Type, "Effect") {
						found.returning = append(found.returning, owner)
						break
					}
				}
			}
			if fn.Body != nil {
				inspect(owner, fn.Body)
			}
		}
	}
	if files == 0 {
		t.Fatal("no source files of the package found")
	}
	sort.Strings(found.returning)
	return found
}

// instanceRange reports the least and the greatest number of parameters an
// instance of the class carries, read from its Parameters.
func instanceRange(class EffectClass) (least, most int) {
	for _, parameter := range class.Parameters {
		most++
		if !strings.HasSuffix(parameter, "?") {
			least = most
		}
	}
	return least, most
}

// Every function of the package that returns an Effect is walked over
// everything it can build, and each effect is an instance of a declared
// class, with the parameters the class says an instance carries. The one
// exception is the resource-authority facts. A new constructor fails the
// test until it is added to the walk, and it can only pass by building its
// effect from a class, which is what makes the name writable in a clause.
func TestEveryEffectConstructorUsesAClass(t *testing.T) {
	source := readEffectSource(t)
	for _, literal := range source.literals {
		t.Errorf("%s: declare the class in effect_classes.go and build the effect from it", literal)
	}

	constructors := effectConstructors()
	walked := map[string]bool{}
	for _, constructor := range constructors {
		if walked[constructor.name] {
			t.Errorf("%s is walked twice", constructor.name)
		}
		walked[constructor.name] = true
	}
	declared := map[string]bool{}
	for _, name := range source.returning {
		declared[name] = true
		if !walked[name] {
			t.Errorf("%s returns an Effect and is not walked: add it to effectConstructors", name)
		}
	}
	for name := range walked {
		if !declared[name] {
			t.Errorf("effectConstructors walks %s, which is not a function of the package that returns an Effect", name)
		}
	}

	classes := map[string]EffectClass{}
	for _, class := range EffectClasses() {
		classes[class.String()] = class
	}
	built := map[string]bool{}
	for _, constructor := range constructors {
		effects := constructor.effects(t)
		if len(effects) == 0 {
			t.Errorf("%s: the walk builds no effect", constructor.name)
		}
		for _, effect := range effects {
			key, err := effectKey(effect)
			if err != nil {
				t.Errorf("%s: %v", constructor.name, err)
				continue
			}
			if constructor.resource {
				if effect.Namespace != ResourceEffectNamespace {
					t.Errorf("%s builds %s, which is not a resource-authority fact", constructor.name, key)
				}
				continue
			}
			class, ok := classes[qualified(effect.Namespace, effect.Name)]
			if !ok {
				t.Errorf("%s builds %s, which is not a declared effect class", constructor.name, key)
				continue
			}
			if constructor.name != "EffectClass.Effect" && constructor.name != "LookupOperationEffect" {
				built[class.String()] = true
			}
			if len(effect.Parameters) == 0 {
				continue // the class itself
			}
			if least, most := instanceRange(class); len(effect.Parameters) < least || len(effect.Parameters) > most {
				t.Errorf("%s builds %s; an instance of %s carries %v", constructor.name, key, class, class.Parameters)
			}
		}
	}
	// A class that no constructor but its own Effect method builds is a
	// name without an operation behind it.
	for name := range classes {
		if !built[name] {
			t.Errorf("no constructor builds %s", name)
		}
	}
}

// A class is spelled the way a clause writes it, `Namespace.Name` with two
// identifiers, once, and names the chapter that defines it.
func TestEffectClassesAreWellFormed(t *testing.T) {
	classes := EffectClasses()
	if len(classes) == 0 {
		t.Fatal("no effect classes are declared")
	}
	identifier := regexp.MustCompile(`^[A-Z][A-Za-z0-9]*$`)
	parameter := regexp.MustCompile(`^[a-z][a-z0-9_]*\??$`)
	chapter := regexp.MustCompile(`^([0-9]+-[a-z0-9-]+\.md)(?: section [0-9]+(?:\.[0-9]+)?|, [A-Z][A-Za-z ]*)?$`)
	seen := map[string]bool{}
	for _, class := range classes {
		name := class.String()
		if !identifier.MatchString(class.Namespace) || !identifier.MatchString(class.Name) {
			t.Errorf("%s is not Namespace.Name with two capitalized identifiers", name)
		}
		if class.Namespace == ResourceEffectNamespace {
			t.Errorf("%s is in the namespace of the resource-authority facts", name)
		}
		if seen[name] {
			t.Errorf("%s is declared twice", name)
		}
		seen[name] = true
		for i, spelled := range class.Parameters {
			if !parameter.MatchString(spelled) {
				t.Errorf("%s: parameter %q is not a lower-case name", name, spelled)
			}
			if strings.HasSuffix(spelled, "?") && i != len(class.Parameters)-1 {
				t.Errorf("%s: only the last parameter may be optional, not %q", name, spelled)
			}
		}
		match := chapter.FindStringSubmatch(class.Defined)
		if match == nil {
			t.Errorf("%s: Defined %q is not `<chapter>.md section N` or `<chapter>.md, Heading`", name, class.Defined)
			continue
		}
		text, err := os.ReadFile(filepath.Join("..", "docs", "spec", match[1]))
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if !strings.Contains(string(text), name) {
			t.Errorf("%s: %s does not name the class", name, match[1])
		}
	}
}

// The compiler reads the table; nothing it does to the result reaches it.
func TestEffectClassesReturnsACopy(t *testing.T) {
	first := EffectClasses()
	for i := range first {
		first[i].Namespace, first[i].Name = "changed", "changed"
		for j := range first[i].Parameters {
			first[i].Parameters[j] = "changed"
		}
	}
	for _, class := range EffectClasses() {
		if class.Namespace == "changed" || class.Name == "changed" {
			t.Fatalf("the caller's copy changed the table: %+v", class)
		}
		for _, parameter := range class.Parameters {
			if parameter == "changed" {
				t.Fatalf("the caller's copy changed the parameters of %s", class)
			}
		}
	}
}
