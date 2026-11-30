package semir

// OperationEffect is one operation of the source surface that the semantic
// IR gives an effect: a member of the arm64 machine library
// (arm64.mmio_write_rw_u64) or a builtin (atomic_load_relaxed, whose Library
// is empty).
//
// The effect is the one the operation's catalog row builds
// (MmioSpec.Effect, SysRegSpec.ReadEffect, AtomicBuiltinSpec.Effect and the
// rest), so the source checker charges a call with what the semantic IR
// says it performs and keeps no table of its own
// (compiler/effects.go; docs/spec/60-effects-allocation.md section 2).
type OperationEffect struct {
	Library string
	Name    string
	Effect  Effect
}

// Spelling is the operation as source writes its callee.
func (o OperationEffect) Spelling() string {
	if o.Library == "" {
		return o.Name
	}
	return o.Library + "." + o.Name
}

// MachineLibrary is the library whose members are the AArch64 machine
// operations (docs/spec/95-aarch64-barriers.md to
// 100-aarch64-control-transfer.md).
const MachineLibrary = "arm64"

// LookupOperationEffect returns the effect the semantic IR gives a call of
// library.name, or of the builtin name when library is empty. It reports
// false for an operation that has none: a pure instruction function such as
// arm64.rev32, a member of another library, or an ordinary builtin.
func LookupOperationEffect(library, name string) (Effect, bool) {
	switch library {
	case "":
		if spec, ok := LookupAtomicBuiltin(name); ok {
			effect, err := spec.Effect()
			return effect, err == nil
		}
	case MachineLibrary:
		if spec, ok := LookupArm64Mmio(name); ok {
			effect, err := spec.Effect()
			return effect, err == nil
		}
		if spec, ok, write := LookupArm64SysRegMember(name); ok {
			effect, err := spec.ReadEffect()
			if write {
				effect, err = spec.WriteEffect()
			}
			return effect, err == nil
		}
		if spec, ok := LookupArm64Barrier(name); ok {
			return spec.Effect(), true
		}
		if spec, ok := LookupArm64TLBI(name); ok {
			return spec.Effect(), true
		}
		if spec, ok := LookupArm64EventControl(name); ok {
			return spec.Effect(), true
		}
		if spec, ok := LookupArm64ControlTransfer(name); ok {
			return spec.Effect(), true
		}
	}
	return Effect{}, false
}

// atomicBuiltinOperations and atomicBuiltinOrders spell the atomic builtin
// family, `atomic_<operation>_<order>`; compare-exchange takes two orders.
// LookupAtomicBuiltin decides which of the spellings exist.
var (
	atomicBuiltinOperations = [...]string{"load", "store", "exchange", "fence", "fetch_add", "fetch_sub", "fetch_and", "fetch_or", "fetch_xor"}
	atomicBuiltinOrders     = [...]string{"relaxed", "acquire", "release", "acq_rel", "seq_cst"}
)

// AtomicBuiltinNames lists the atomic builtins of the source surface in a
// fixed order.
func AtomicBuiltinNames() []string {
	var names []string
	keep := func(name string) {
		if _, ok := LookupAtomicBuiltin(name); ok {
			names = append(names, name)
		}
	}
	for _, operation := range atomicBuiltinOperations {
		for _, order := range atomicBuiltinOrders {
			keep("atomic_" + operation + "_" + order)
		}
	}
	for _, success := range atomicBuiltinOrders {
		for _, failure := range atomicBuiltinOrders {
			keep("atomic_compare_exchange_" + success + "_" + failure)
		}
	}
	return names
}

// OperationEffects lists every operation of the source surface that has an
// effect, catalog by catalog, each with the effect LookupOperationEffect
// returns for it.
func OperationEffects() []OperationEffect {
	var operations []OperationEffect
	add := func(library, name string) {
		if effect, ok := LookupOperationEffect(library, name); ok {
			operations = append(operations, OperationEffect{Library: library, Name: name, Effect: effect})
		}
	}
	for _, name := range AtomicBuiltinNames() {
		add("", name)
	}
	for _, spec := range Arm64MmioMembers() {
		add(MachineLibrary, spec.Member)
	}
	for _, register := range Arm64SysRegs() {
		add(MachineLibrary, register.ReadMember())
		if register.Access.CanWrite() {
			add(MachineLibrary, register.WriteMember())
		}
	}
	for _, member := range Arm64BarrierMembers() {
		add(MachineLibrary, member)
	}
	for _, member := range Arm64TLBIMembers() {
		add(MachineLibrary, member)
	}
	for _, member := range Arm64EventControlMembers() {
		add(MachineLibrary, member)
	}
	for _, member := range Arm64ControlTransferMembers() {
		add(MachineLibrary, member)
	}
	return operations
}
