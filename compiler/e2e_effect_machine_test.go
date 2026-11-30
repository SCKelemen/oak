package compiler

import (
	"errors"
	"fmt"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/semir"
)

// A machine member or a builtin performs the effect the semantic IR gives
// it (docs/spec/60-effects-allocation.md section 2). The review found the
// source check charging them with none: `forbids { Memory.MMIOWrite }` held
// for a function that called arm64.mmio_write_rw_u64
// (effects-discipline-memory F7).

// The reviewer's program, with its register made in an unsafe block
// (docs/spec/96-aarch64-mmio.md section 2): the clause names the write and
// the function performs it.
func TestForbidsSeesAMachineWrite(t *testing.T) {
	src := `poke: (addr: u64, value: u64): () forbids { Memory.Allocate, Os.Syscall, Memory.MMIOWrite } {
  unsafe {
    reg := arm64.mmio_unsafe_rw_u64(addr)
    arm64.mmio_write_rw_u64(reg, value)
  }
}
main: (): i32 {
  poke(u64(4096), u64(42))
  i32(0)
}
`
	found := effectDiagnostics(t, "poke", src)
	if len(found) != 1 || found[0].Code != CodeEffectForbidden {
		t.Fatalf("want one %s, got %v", CodeEffectForbidden, found)
	}
	d := found[0]
	if want := "poke forbids Memory.MMIOWrite, which poke performs: poke -> arm64.mmio_write_rw_u64"; d.Message != want {
		t.Errorf("message = %q, want %q", d.Message, want)
	}
	// `Memory.MMIOWrite` is the third name of the clause on line 1.
	if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != 1 || column != 74 {
		t.Errorf("reported at %d:%d, want 1:74 (the name): %s", line, column, d.PlainText())
	}

	// The effect is reached through callees like any other, and the path
	// ends at the operation.
	reached := `write: (addr: u64, value: u64): () {
  unsafe { arm64.mmio_write_rw_u64(arm64.mmio_unsafe_rw_u64(addr), value) }
}
relay: (addr: u64): () = write(addr, u64(1))
hot: (addr: u64): () forbids { Memory.MMIOWrite } = relay(addr)
main: (): i32 = 0
`
	found = effectDiagnostics(t, "reached", reached)
	if len(found) != 1 || found[0].Message != "hot forbids Memory.MMIOWrite, which write performs: hot -> relay -> write -> arm64.mmio_write_rw_u64" {
		t.Fatalf("want the write reached through relay and write, got %v", found)
	}
}

// machineOperationCall writes one statement that calls the operation. The
// arguments follow the catalog row: an atomic builtin takes the cell and
// its values, an MMIO read or write takes a register of its own authority
// and width, a system register write and a carried control transfer take
// u64 values, and the rest take nothing.
func machineOperationCall(t *testing.T, operation semir.OperationEffect) string {
	t.Helper()
	name := operation.Name
	if operation.Library == "" {
		spec, ok := semir.LookupAtomicBuiltin(name)
		if !ok {
			t.Fatalf("%s is not an atomic builtin: say how to call it", name)
		}
		switch {
		case spec.Arity == 0:
			return name + "()"
		case spec.Arity == 1:
			return "_ = " + name + "(cell)"
		case spec.Arity == 2 && spec.Kind == semir.AtomicBuiltinStore:
			return name + "(cell, u32(1))"
		case spec.Arity == 2:
			return "_ = " + name + "(cell, u32(1))"
		default:
			return "_ = " + name + "(cell, u32(0), u32(1))"
		}
	}
	member := operation.Library + "." + name
	if spec, ok := semir.LookupArm64Mmio(name); ok {
		access := map[semir.MmioAccess]string{semir.MmioReadOnly: "ro", semir.MmioWriteOnly: "wo", semir.MmioReadWrite: "rw"}[spec.Access]
		carrier := spec.Width.Carrier()
		register := "arm64.mmio_unsafe_" + access + "_" + carrier + "(addr)"
		switch spec.Operation {
		case semir.MmioConstruct:
			return "unsafe { _ = " + member + "(addr) }"
		case semir.MmioRead:
			return "unsafe { _ = " + member + "(" + register + ") }"
		default:
			return "unsafe { " + member + "(" + register + ", " + carrier + "(1)) }"
		}
	}
	if _, ok, write := semir.LookupArm64SysRegMember(name); ok {
		if write {
			return member + "(u64(0))"
		}
		return "_ = " + member + "()"
	}
	if spec, ok := semir.LookupArm64ControlTransfer(name); ok {
		arguments := make([]string, spec.Arity())
		for i := range arguments {
			arguments[i] = "u64(0)"
		}
		return member + "(" + strings.Join(arguments, ", ") + ")"
	}
	return member + "()"
}

// Every operation the semantic IR gives an effect is charged with that
// effect's class by the source check: a function that forbids the class
// and calls the operation is rejected, and the diagnostic names the
// operation. The program has one function for each operation of every
// catalog, so an operation that has an effect in the IR and none in the
// check is one diagnostic short.
func TestEveryMachineOperationIsChargedInTheSourceCheck(t *testing.T) {
	operations := semir.OperationEffects()
	if len(operations) == 0 {
		t.Fatal("the semantic IR gives no operation an effect")
	}
	var src strings.Builder
	src.WriteString("cell: Atomic[u32]\n\n")
	want := map[string]bool{}
	classes := map[string]bool{}
	for i, operation := range operations {
		class := operation.Effect.Namespace + "." + operation.Effect.Name
		classes[class] = true
		name := fmt.Sprintf("op%d", i)
		parameters := "()"
		call := machineOperationCall(t, operation)
		if strings.Contains(call, "addr") {
			parameters = "(addr: u64)"
		}
		fmt.Fprintf(&src, "%s: %s: () forbids { %s } { %s }\n", name, parameters, class, call)
		want[fmt.Sprintf("%s forbids %s, which %s performs: %s -> %s", name, class, name, name, operation.Spelling())] = true
	}
	src.WriteString("main: (): i32 = 0\n")
	found := effectDiagnostics(t, "operations", src.String())
	for _, d := range found {
		if d.Code != CodeEffectForbidden {
			t.Errorf("unexpected diagnostic: %s", d.PlainText())
			continue
		}
		if !want[d.Message] {
			t.Errorf("unexpected rejection: %s", d.Message)
		}
		delete(want, d.Message)
	}
	missing := make([]string, 0, len(want))
	for message := range want {
		missing = append(missing, message)
	}
	sort.Strings(missing)
	for _, message := range missing {
		t.Errorf("the source check does not charge the operation: want %q", message)
	}
	// The catalogs cover the atomic, MMIO, system register, barrier,
	// translation maintenance, event control and control transfer classes.
	if len(classes) != 14 {
		t.Errorf("the operations perform %d classes, want 14: %v", len(classes), classes)
	}
}

// An effect row and the effects clause of a function with a body see a
// machine effect as they see a declared one.
func TestMachineEffectsReachRowsAndBodyClauses(t *testing.T) {
	const prelude = "cell: Atomic[u32]\n\n"
	for _, tt := range []struct {
		name, src string
		code      string
		want      string
	}{
		{
			name: "a function that performs one enters an empty row",
			src: prelude + `bump: (n: u32): u32 = atomic_fetch_add_relaxed(cell, n)
run: (step: (u32) -> u32 effects { }, n: u32): u32 = step(n)
main: (): i32 = i32_bits_u32(run(bump, u32(1)))
`,
			code: CodeEffectRow,
			want: "main: the value for parameter step of run, whose type allows effects {  }, performs Memory.AtomicRMW: bump -> atomic_fetch_add_relaxed",
		},
		{
			name: "a function literal that performs one enters an empty row",
			src: `run: (step: (u32) -> u32 effects { }, n: u32): u32 = step(n)
main: (): i32 = i32_bits_u32(run(fn(n: u32): u32 {
  arm64.isb()
  n
}, u32(1)))
`,
			code: CodeEffectRow,
			want: "main: the value for parameter step of run, whose type allows effects {  }, performs Machine.Barrier: the function literal -> arm64.isb",
		},
		{
			name: "a barrier reached through a callee enters a row that names another class",
			src: `settle: (): () = arm64.isb()
advance: (n: u32): u32 = {
  settle()
  n
}
run: (step: (u32) -> u32 effects { Memory.AtomicRMW }, n: u32): u32 = step(n)
main: (): i32 = i32_bits_u32(run(advance, u32(1)))
`,
			code: CodeEffectRow,
			want: "main: the value for parameter step of run, whose type allows effects { Memory.AtomicRMW }, performs Machine.Barrier: advance -> settle -> arm64.isb",
		},
		{
			name: "a body performs what its effects clause omits",
			src: prelude + `bump: (n: u32): u32 effects { } = atomic_fetch_add_relaxed(cell, n)
main: (): i32 = i32_bits_u32(bump(u32(1)))
`,
			code: CodeEffectBody,
			want: "bump declares effects { }, but reaches Memory.AtomicRMW, which bump performs: bump -> atomic_fetch_add_relaxed",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			found := effectDiagnostics(t, "machine", tt.src)
			if len(found) != 1 || found[0].Code != tt.code || found[0].Message != tt.want {
				t.Fatalf("want one %s %q, got %v", tt.code, tt.want, found)
			}
		})
	}
	for name, src := range map[string]string{
		"a row that names the class": prelude + `bump: (n: u32): u32 = atomic_fetch_add_relaxed(cell, n)
run: (step: (u32) -> u32 effects { Memory.AtomicRMW }, n: u32): u32 = step(n)
main: (): i32 = i32_bits_u32(run(bump, u32(1)))
`,
		"an effects clause that names the class": prelude + `bump: (n: u32): u32 effects { Memory.AtomicRMW } = atomic_fetch_add_relaxed(cell, n)
main: (): i32 = i32_bits_u32(bump(u32(1)))
`,
		"a forbids that reaches the class through a rowed value": prelude + `bump: (n: u32): u32 = atomic_fetch_add_relaxed(cell, n)
run: (step: (u32) -> u32 effects { Memory.AtomicRMW }, n: u32): u32 forbids { Memory.AtomicLoad, Machine.Barrier } = step(n)
main: (): i32 = i32_bits_u32(run(bump, u32(1)))
`,
	} {
		t.Run(name, func(t *testing.T) {
			if _, err := New().WithSource("machine.oak", src).Check().Get(); err != nil {
				t.Fatalf("the class is named where it is performed: %v", err)
			}
		})
	}
}

// What performs nothing is charged with nothing: a pure instruction
// function, a simd operation, a conversion of the c library, an ordinary
// builtin, and an operation of a class other than the one forbidden. A
// foreign function still performs what its declaration states and nothing
// the compiler infers.
func TestForbidsHoldsWhereNoMachineOperationPerforms(t *testing.T) {
	everything := make([]string, 0, len(wellKnownEffects))
	everything = append(everything, wellKnownEffects...)
	clause := "forbids { " + strings.Join(everything, ", ") + " }"
	for name, src := range map[string]string{
		"pure instruction functions": "mix: (x: u32): u32 " + clause + " = arm64.rev32(x) + arm64.clz32(x) + arm64.cnt32(x)\n" +
			"main: (): i32 = i32_bits_u32(mix(u32(1)))\n",
		"a simd operation": "any: (x: u8): Bool " + clause + " = simd.any_u8x16(simd.splat_u8x16(x))\n" +
			"main: (): i32 = any(u8(1)) ? 0 | 1\n",
		"a c conversion and ordinary builtins": "size: (xs: [4]u32): u32 " + clause + " = {\n  assert(len(xs) == u32(4))\n  u32(c.UInt32(len(xs)))\n}\n" +
			"main: (): i32 = i32_bits_u32(size([4]u32{1, 2, 3, 4}))\n",
		"a read under a clause that forbids the write": "peek: (addr: u64): u32 forbids { Memory.MMIOWrite, Memory.AtomicLoad } {\n  value: u32 = 0\n  unsafe { value = arm64.mmio_read_ro_u32(arm64.mmio_unsafe_ro_u32(addr)) }\n  value\n}\n" +
			"main: (): i32 = 0\n",
		"a foreign function that declares no effect": "quiet: (x: c.Int): c.Int effects { } = c.extern(\"abs\")\n" +
			"hot: (x: c.Int): c.Int " + clause + " = quiet(x)\n" +
			"main: (): i32 = i32(hot(c.Int(1)))\n",
	} {
		t.Run(name, func(t *testing.T) {
			if _, err := New().WithSource("quiet.oak", src).Check().Get(); err != nil {
				t.Fatalf("nothing here performs a forbidden effect: %v", err)
			}
		})
	}
}

// A function a package declares under an atomic builtin's name is what a
// call of that name means in the package, and the builtin is not reachable
// there (docs/spec/83-modules.md section 3.4). The effect check follows the
// call: it charges what the function does, not the operation it is spelled
// like, and it charges the operation where no function takes the name.
func TestAFunctionNamedLikeAnAtomicBuiltinIsNotTheOperation(t *testing.T) {
	function := `atomic_load_relaxed: (n: u32): u32 = n + u32(1)

read: (): u32 forbids { Memory.AtomicLoad } = atomic_load_relaxed(u32(41))

main: (): i32 = i32_bits_u32(read()) - i32(42)
`
	if _, err := New().WithSource("function.oak", function).Check().Get(); err != nil {
		t.Fatalf("the call is the function's, which performs no atomic load: %v", err)
	}
	// The function takes the call even where the argument is a cell: that
	// is a wrong call of the function, not the operation.
	wrong := `cell: Atomic[u32]

atomic_load_relaxed: (n: u32): u32 = n + u32(1)

read: (): u32 forbids { Memory.AtomicLoad } = atomic_load_relaxed(cell)

main: (): i32 = i32_bits_u32(read())
`
	_, err := New().WithSource("wrong.oak", wrong).Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "typecheck" || len(rejected.Diagnostics) != 1 || rejected.Diagnostics[0].Code != "OAK-T1101" {
		t.Fatalf("want the one OAK-T1101 of a wrong call of the function, got %v", err)
	}
	builtin := `cell: Atomic[u32]

read: (): u32 forbids { Memory.AtomicLoad } = atomic_load_relaxed(cell)

main: (): i32 = i32_bits_u32(read())
`
	found := effectDiagnostics(t, "builtin", builtin)
	if len(found) != 1 || found[0].Message != "read forbids Memory.AtomicLoad, which read performs: read -> atomic_load_relaxed" {
		t.Fatalf("the call is the builtin's, got %v", found)
	}
}

// An exported function's snapshot lists what it performs, a machine effect
// included, so a body that starts to use an atomic operation shows in the
// interface of its package.
func TestAPISnapshotListsMachineEffects(t *testing.T) {
	snapshot := mustPackageSnapshot(t, `
cell: Atomic[u32]

pub bump: (n: u32): u32 = atomic_fetch_add_relaxed(cell, n)
pub settle: (): () = arm64.isb()
pub twice: (n: u32): u32 = n + n
`)
	for name, want := range map[string]string{"bump": "effects{Memory.AtomicRMW}", "settle": "effects{Machine.Barrier}", "twice": ""} {
		if got := snapshot.Exports[name].Effects; got != want {
			t.Errorf("%s effects = %q, want %q", name, got, want)
		}
	}
}
