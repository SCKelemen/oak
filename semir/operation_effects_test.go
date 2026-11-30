package semir

import (
	"go/ast"
	"go/parser"
	"go/token"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// The source checker charges a machine member or a builtin with the effect
// the semantic IR gives it (compiler/effects.go). The review found the two
// apart: `forbids { Memory.MMIOWrite }` held for a function that called
// arm64.mmio_write_rw_u64 (effects-discipline-memory F7). The checker now
// asks LookupOperationEffect, and these tests keep that lookup equal to the
// catalogs, so a member that has an effect in the IR has it in the check.

// catalogOperations enumerates, without LookupOperationEffect, each
// operation a catalog of this package defines and the effect the catalog
// row builds for it.
func catalogOperations(t *testing.T) []OperationEffect {
	t.Helper()
	var operations []OperationEffect
	add := func(library, name string, effect Effect, err error) {
		t.Helper()
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		operations = append(operations, OperationEffect{Library: library, Name: name, Effect: effect})
	}
	for _, name := range atomicBuiltinCases(t) {
		spec, ok := LookupAtomicBuiltin(name)
		if !ok {
			t.Fatalf("LookupAtomicBuiltin has a case for %s and does not find it", name)
		}
		effect, err := spec.Effect()
		add("", name, effect, err)
	}
	for _, spec := range Arm64MmioMembers() {
		effect, err := spec.Effect()
		add(MachineLibrary, spec.Member, effect, err)
	}
	for _, register := range Arm64SysRegs() {
		effect, err := register.ReadEffect()
		add(MachineLibrary, register.ReadMember(), effect, err)
		if register.Access.CanWrite() {
			effect, err := register.WriteEffect()
			add(MachineLibrary, register.WriteMember(), effect, err)
		}
	}
	for _, member := range Arm64BarrierMembers() {
		spec, ok := LookupArm64Barrier(member)
		if !ok {
			t.Fatalf("barrier %s is listed and not found", member)
		}
		add(MachineLibrary, member, spec.Effect(), nil)
	}
	for _, member := range Arm64TLBIMembers() {
		spec, ok := LookupArm64TLBI(member)
		if !ok {
			t.Fatalf("translation maintenance %s is listed and not found", member)
		}
		add(MachineLibrary, member, spec.Effect(), nil)
	}
	for _, member := range Arm64EventControlMembers() {
		spec, ok := LookupArm64EventControl(member)
		if !ok {
			t.Fatalf("event control %s is listed and not found", member)
		}
		add(MachineLibrary, member, spec.Effect(), nil)
	}
	for _, member := range Arm64ControlTransferMembers() {
		spec, ok := LookupArm64ControlTransfer(member)
		if !ok {
			t.Fatalf("control transfer %s is listed and not found", member)
		}
		add(MachineLibrary, member, spec.Effect(), nil)
	}
	return operations
}

// atomicBuiltinCases reads the names LookupAtomicBuiltin switches on from
// its source, so a builtin added there is seen whether or not its spelling
// follows the `atomic_<operation>_<order>` scheme of AtomicBuiltinNames.
func atomicBuiltinCases(t *testing.T) []string {
	t.Helper()
	file, err := parser.ParseFile(token.NewFileSet(), "memory.go", nil, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != "LookupAtomicBuiltin" || fn.Body == nil {
			continue
		}
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			clause, ok := n.(*ast.CaseClause)
			if !ok {
				return true
			}
			for _, expr := range clause.List {
				literal, ok := expr.(*ast.BasicLit)
				if !ok || literal.Kind != token.STRING {
					t.Errorf("LookupAtomicBuiltin has a case that is not a string literal")
					continue
				}
				name, err := strconv.Unquote(literal.Value)
				if err != nil {
					t.Fatal(err)
				}
				names = append(names, name)
			}
			return true
		})
	}
	if len(names) == 0 {
		t.Fatal("LookupAtomicBuiltin has no cases")
	}
	sort.Strings(names)
	return names
}

func operationKey(operation OperationEffect) string {
	return operation.Spelling()
}

// Every operation of every catalog has, in the lookup the source checker
// uses, exactly the effect its catalog row builds, and the list of
// operations is the catalogs' and nothing else.
func TestEveryCatalogOperationHasItsEffect(t *testing.T) {
	want := map[string]Effect{}
	for _, operation := range catalogOperations(t) {
		key := operationKey(operation)
		if _, twice := want[key]; twice {
			t.Errorf("%s is in two catalogs", key)
		}
		want[key] = operation.Effect
		got, ok := LookupOperationEffect(operation.Library, operation.Name)
		if !ok {
			t.Errorf("%s has the effect %v in its catalog and none in LookupOperationEffect", key, operation.Effect)
			continue
		}
		if !reflect.DeepEqual(got, operation.Effect) {
			t.Errorf("LookupOperationEffect gives %s the effect %v; its catalog row builds %v", key, got, operation.Effect)
		}
	}
	if len(want) == 0 {
		t.Fatal("the catalogs define no operation")
	}
	listed := map[string]bool{}
	for _, operation := range OperationEffects() {
		key := operationKey(operation)
		if listed[key] {
			t.Errorf("OperationEffects lists %s twice", key)
		}
		listed[key] = true
		effect, ok := want[key]
		if !ok {
			t.Errorf("OperationEffects lists %s, which no catalog defines", key)
			continue
		}
		if !reflect.DeepEqual(operation.Effect, effect) {
			t.Errorf("OperationEffects gives %s the effect %v; its catalog row builds %v", key, operation.Effect, effect)
		}
	}
	for key := range want {
		if !listed[key] {
			t.Errorf("OperationEffects does not list %s", key)
		}
	}
}

// The atomic builtins are spelled by a scheme; the scheme finds every name
// LookupAtomicBuiltin defines.
func TestAtomicBuiltinNamesAreTheLookupsCases(t *testing.T) {
	names := AtomicBuiltinNames()
	sorted := append([]string(nil), names...)
	sort.Strings(sorted)
	if cases := atomicBuiltinCases(t); !reflect.DeepEqual(sorted, cases) {
		t.Fatalf("AtomicBuiltinNames and the cases of LookupAtomicBuiltin differ:\n%v\n%v", sorted, cases)
	}
}

// A catalog row that builds an effect is an operation the source checker
// can look up. The walk of the effect constructors (effect_classes_test.go)
// already fails for a constructor it does not know, so a new catalog must
// come here too: each effect its Effect method builds belongs to a listed
// operation. The functions that are not catalog rows are the classes of
// bounded code, which enter a program through declared externs, the two
// building blocks of the atomic rows, and volatile access, which has no
// source operation.
func TestEveryCatalogEffectBelongsToAnOperation(t *testing.T) {
	performed := map[string]bool{}
	performedClass := map[string]bool{}
	for _, operation := range OperationEffects() {
		key, err := effectKey(operation.Effect)
		if err != nil {
			t.Fatalf("%s: %v", operation.Spelling(), err)
		}
		performed[key] = true
		performedClass[qualified(operation.Effect.Namespace, operation.Effect.Name)] = true
	}
	notRows := map[string]bool{
		"EffectClass.Effect": true, "LookupOperationEffect": true,
		"AllocationEffect": true, "AnyAllocationEffect": true, "BlockingEffect": true, "SyscallEffect": true,
		"AtomicEffect": true, "AtomicCompareExchangeEffect": true, "VolatileEffect": true,
	}
	for _, constructor := range effectConstructors() {
		if constructor.resource {
			continue
		}
		row := strings.Contains(constructor.name, ".") && !notRows[constructor.name]
		if !row {
			if !notRows[constructor.name] {
				t.Errorf("%s builds an effect and is neither a catalog row nor one of the functions known not to be: decide which, and give a row's operations to OperationEffects", constructor.name)
			}
			continue
		}
		for _, effect := range constructor.effects(t) {
			key, err := effectKey(effect)
			if err != nil {
				t.Errorf("%s: %v", constructor.name, err)
				continue
			}
			if !performed[key] {
				t.Errorf("%s builds %s, which no operation in OperationEffects performs: the source checker would not see it", constructor.name, key)
			}
		}
	}
	// The classes no operation of the language performs. They reach a
	// forbids clause only through the effects clause of a declaration.
	var unperformed []string
	for _, class := range EffectClasses() {
		if !performedClass[class.String()] {
			unperformed = append(unperformed, class.String())
		}
	}
	sort.Strings(unperformed)
	want := []string{"Memory.Allocate", "Memory.VolatileRead", "Memory.VolatileWrite", "Os.Syscall", "Thread.Block"}
	if !reflect.DeepEqual(unperformed, want) {
		t.Errorf("the classes no operation performs are %v, want %v; docs/spec/60-effects-allocation.md section 2c says which they are", unperformed, want)
	}
}

// An operation the semantic IR gives no effect has none in the lookup: a
// pure instruction function, a member of another library, an ordinary
// builtin, and a machine member's name used as a builtin.
func TestOperationsWithoutAnEffect(t *testing.T) {
	for _, operation := range [][2]string{
		{MachineLibrary, "rev32"}, {MachineLibrary, "clz64"}, {MachineLibrary, "cnt_u8x16"}, {MachineLibrary, "no_such_member"},
		{"simd", "splat_u8x16"}, {"c", "Int"}, {"c", "extern"},
		{"", "len"}, {"", "assert"}, {"", "volatile_zero"}, {"", "isb"}, {"", "mmio_write_rw_u64"},
		{"simd", "isb"}, {"c", "atomic_load_relaxed"}, {MachineLibrary, "atomic_load_relaxed"},
	} {
		if effect, ok := LookupOperationEffect(operation[0], operation[1]); ok {
			t.Errorf("LookupOperationEffect(%q, %q) = %v, want none", operation[0], operation[1], effect)
		}
	}
}
