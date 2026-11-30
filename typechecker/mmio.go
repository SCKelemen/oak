package typechecker

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
)

// MmioRegisterType is a nominal machine register-address capability. Width and
// access authority are part of static identity; there are no implicit
// conversions between RO/WO/RW handles or between access widths.
type MmioRegisterType struct {
	Width  semir.MmioWidth
	Access semir.MmioAccess
}

func (t *MmioRegisterType) String() string {
	if t == nil {
		return "arm64.MMIO<?>"
	}
	return "arm64.MMIO[" + t.Width.Carrier() + "," + string(t.Access) + "]"
}

func (t *MmioRegisterType) Equals(other Type) bool {
	o, ok := other.(*MmioRegisterType)
	return ok && t != nil && o != nil && t.Width == o.Width && t.Access == o.Access
}

// Register the SemIR-owned MMIO catalog into the existing arm64 machine
// library. The backend and evaluator resolve the same member names through
// semir.LookupArm64Mmio; the typechecker contributes only exact source types.
func init() {
	for _, spec := range semir.Arm64MmioMembers() {
		reg := &MmioRegisterType{Width: spec.Width, Access: spec.Access}
		carrier := &PrimitiveType{Name: spec.Width.Carrier()}
		switch spec.Operation {
		case semir.MmioConstruct:
			arm64Intrinsics[spec.Member] = &FunctionType{
				Parameters: []Type{&PrimitiveType{Name: "u64"}},
				ReturnType: reg,
			}
		case semir.MmioRead:
			arm64Intrinsics[spec.Member] = &FunctionType{
				Parameters: []Type{reg},
				ReturnType: carrier,
			}
		case semir.MmioWrite:
			arm64Intrinsics[spec.Member] = &FunctionType{
				Parameters: []Type{reg, carrier},
				ReturnType: &UnitType{},
			}
		}
	}
}

// CodeMmioConstructionPlacement rejects a register constructor,
// arm64.mmio_unsafe_*, outside an unsafe block
// (docs/spec/96-aarch64-mmio.md section 2). It pairs with OAK-B0123, the
// assumption the borrow checker records for the same call inside a block:
// the construction is refused outside and recorded inside.
const CodeMmioConstructionPlacement = "OAK-B0124"

// MmioConstructionCall recognizes a call of an assumption-bearing register
// constructor, `arm64.mmio_unsafe_<access>_<carrier>(address)`
// (docs/spec/96-aarch64-mmio.md section 2), for the borrow checker, which
// records the assumption the call makes.
func MmioConstructionCall(call *ast.InvocationExpression) (semir.MmioSpec, bool) {
	// A method of a receiver that is named like the library is not the
	// library's member; the checker records which it resolved.
	if call == nil || call.ResolvedMethod != "" {
		return semir.MmioSpec{}, false
	}
	library, member, isLibrary := libraryAccess(call.Function)
	if !isLibrary || library != semir.MachineLibrary {
		return semir.MmioSpec{}, false
	}
	spec, known := semir.LookupArm64Mmio(member)
	return spec, known && spec.Operation == semir.MmioConstruct
}

// checkMmioConstruction admits a register constructor only inside an unsafe
// block (docs/spec/96-aarch64-mmio.md section 2): outside one the call is
// OAK-B0124. Construction asserts what Oak cannot derive from the address:
// the checker types the call as before, and the borrow checker records the
// assumption (OAK-B0123) where every other unsafe assumption is recorded.
func (tc *TypeChecker) checkMmioConstruction(expr *ast.InvocationExpression) {
	spec, constructs := MmioConstructionCall(expr)
	if !constructs || tc.unsafeDepth != 0 {
		return
	}
	d := tc.addTypeDiagnostic(expr, CodeMmioConstructionPlacement,
		fmt.Sprintf("arm64.%s makes a register from an address on trust and is admitted only inside an unsafe block", spec.Member))
	d.AddNote("the program asserts that the address is the intended device register, that the translation regime maps it as device memory, that the caller has authority over the device, and that the register has the declared access direction (docs/spec/96-aarch64-mmio.md section 2)")
	d.AddHelp("wrap the construction and the accesses through the register in unsafe { ... }")
}
