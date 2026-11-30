package semir

// EffectClass is one operation class of the language: the Namespace.Name
// that the semantic IR attributes to an operation and that an effect clause
// writes (docs/spec/60-effects-allocation.md sections 1 and 2c).
//
// The declarations below are the one place a class is spelled. Every effect
// constructor of this package builds its Effect from one of them, and the
// compiler reads them to decide which names a forbids clause or an effect
// row may use in every build (compiler/effect_names.go). A class declared
// here is therefore nameable without further work, and
// TestEveryEffectConstructorUsesAClass fails for an effect that is built any
// other way. The resource-authority facts of resource_effects.go are the
// exception: they describe how a callable uses its arguments, are not
// source syntax, and no clause names them.
type EffectClass struct {
	Namespace string
	Name      string
	// Parameters names what an instance of the class carries, in order, as
	// the chapter that defines the class writes them: carrier for
	// Memory.MMIOWrite[carrier]. A name that ends in "?" may be absent from
	// an instance. A class without parameters has no instances.
	//
	// An effect clause writes the class and never an instance: per
	// docs/spec/60-effects-allocation.md section 1 the name without
	// parameters denotes the whole class and overlaps each of its instances,
	// so `forbids { Memory.MMIOWrite }` forbids a write of every carrier.
	Parameters []string
	// Defined is the chapter and section of docs/spec that defines the class.
	Defined string
}

// String is the name an effect clause writes for the class.
func (c EffectClass) String() string { return qualified(c.Namespace, c.Name) }

// Effect returns the class itself when no parameters are given, and the
// instance that carries them otherwise.
func (c EffectClass) Effect(parameters ...string) Effect {
	return Effect{Namespace: c.Namespace, Name: c.Name, Parameters: parameters}
}

// effectClasses holds every class in the order it is declared below.
var effectClasses []EffectClass

// effectClass declares one class. It is the only function that makes an
// EffectClass, so a class cannot exist without being listed.
func effectClass(namespace, name, defined string, parameters ...string) EffectClass {
	class := EffectClass{Namespace: namespace, Name: name, Parameters: parameters, Defined: defined}
	effectClasses = append(effectClasses, class)
	return class
}

// The effects of the language. Each line names the chapter that defines the
// class and, after it, the parameters of an instance.
var (
	// Bounded code (docs/spec/60-effects-allocation.md sections 1 and 12).
	effectMemoryAllocate = effectClass("Memory", "Allocate", "60-effects-allocation.md section 1", "allocator")
	effectThreadBlock    = effectClass("Thread", "Block", "60-effects-allocation.md section 1")
	effectOsSyscall      = effectClass("Os", "Syscall", "60-effects-allocation.md section 1")

	// Atomic cells and volatile access (docs/spec/65-machine-memory.md).
	effectMemoryAtomicLoad            = effectClass("Memory", "AtomicLoad", "65-machine-memory.md section 5", "order")
	effectMemoryAtomicStore           = effectClass("Memory", "AtomicStore", "65-machine-memory.md section 5", "order")
	effectMemoryAtomicRMW             = effectClass("Memory", "AtomicRMW", "65-machine-memory.md section 5", "order")
	effectMemoryAtomicCompareExchange = effectClass("Memory", "AtomicCompareExchange", "65-machine-memory.md section 5", "success_order", "failure_order")
	effectMemoryAtomicFence           = effectClass("Memory", "AtomicFence", "65-machine-memory.md section 5", "order")
	effectMemoryVolatileRead          = effectClass("Memory", "VolatileRead", "65-machine-memory.md section 9")
	effectMemoryVolatileWrite         = effectClass("Memory", "VolatileWrite", "65-machine-memory.md section 9")

	// AArch64 machine operations (docs/spec/95 to 100).
	effectMachineBarrier                = effectClass("Machine", "Barrier", "95-aarch64-barriers.md section 2", "operation", "scope?")
	effectMachineTranslationMaintenance = effectClass("Machine", "TranslationMaintenance", "95-aarch64-barriers.md section 3.4", "family", "operation", "shareability")
	effectMachineAssumeMmioRegister     = effectClass("Machine", "AssumeMmioRegister", "96-aarch64-mmio.md section 4", "carrier", "access")
	effectMemoryMMIORead                = effectClass("Memory", "MMIORead", "96-aarch64-mmio.md section 4", "carrier")
	effectMemoryMMIOWrite               = effectClass("Memory", "MMIOWrite", "96-aarch64-mmio.md section 4", "carrier")
	effectMachineSysRegRead             = effectClass("Machine", "SysRegRead", "97-aarch64-system-registers.md section 2", "register")
	effectMachineSysRegWrite            = effectClass("Machine", "SysRegWrite", "97-aarch64-system-registers.md section 2", "register")
	effectMachineEventControl           = effectClass("Machine", "EventControl", "98-aarch64-event-control.md section 2", "operation", "instruction")
	effectMachineControlTransfer        = effectClass("Machine", "ControlTransfer", "100-aarch64-control-transfer.md, Effects", "member")
)

// EffectClasses returns the effects of the language in the order they are
// declared. The result is a copy: callers cannot change the vocabulary.
func EffectClasses() []EffectClass {
	classes := make([]EffectClass, len(effectClasses))
	for i, class := range effectClasses {
		class.Parameters = append([]string(nil), class.Parameters...)
		classes[i] = class
	}
	return classes
}
