package compiler

// Atomics on a RISC-V processor without the A extension
// (docs/spec/69-riscv-memory-refinement.md §3,
// docs/spec/65-machine-memory.md §6). Every RISC-V atomic the refinement
// chapter admits is an LR/SC pair or an AMO, or a load or store between
// fences; without A a C compiler has no lock-free read-modify-write and
// reports every carrier as not lock-free, so the generated C's admission
// assertion fails as "'oak_atomic_lock_free_u32' declared as an array with
// a negative size" after a page of warnings. The freestanding RISC-V
// defaults (`generic_rv64+m`, `generic_rv32+m`) are such processors. The C
// stage reports it against the cells instead, naming the extension.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// CodeAtomicExtension reports an atomic cell in a build for a RISC-V
// processor that does not have the A extension.
const CodeAtomicExtension = "OAK-R0402"

// atomicExtensionReportLimit bounds the diagnostics of one build: a program
// that imports `sync` and `rings` declares dozens of cells, and the fix is
// one flag.
const atomicExtensionReportLimit = 8

// checkAtomicExtension rejects a build whose program declares atomic cells
// for a RISC-V processor known to lack the A extension. cells are the
// Atomic[T] type expressions the C generator declared storage for.
// acceptLocked is the default profile's audited opt-out
// (OAK_ATOMIC_ACCEPT_LOCKED): such a build takes the C library's locked
// fallback knowingly and is outside the refinement chapter. sourcePath is
// the file of a single-file program.
func checkAtomicExtension(cells []ast.Expression, sourcePath string, t target.Target, cpu string, acceptLocked bool) error {
	if len(cells) == 0 || acceptLocked {
		return nil
	}
	processor, lacks := t.LacksAtomicExtension(cpu)
	if !lacks {
		return nil
	}
	described := "processor " + processor
	if strings.TrimSpace(cpu) == "" {
		described += " (the default for " + t.String() + ")"
	}
	fix := "generic_rv64+m+a"
	if t.Arch == target.ArchRiscv32 {
		fix = "generic_rv32+m+a"
	}
	if base, _, _ := strings.Cut(processor, "+"); strings.HasPrefix(base, "generic") {
		fix = processor + "+a"
	}
	// The program's own cells before the standard library's: they are the
	// ones its author can see.
	ordered := make([]ast.Expression, 0, len(cells))
	for _, library := range []bool{false, true} {
		for _, cell := range cells {
			if strings.HasPrefix(diagnostic.NodeFile(cell), "<stdlib>") == library {
				ordered = append(ordered, cell)
			}
		}
	}
	cells = ordered
	var diags []*diagnostic.Diagnostic
	for i, cell := range cells {
		if i == atomicExtensionReportLimit {
			break
		}
		carrier := "T"
		var at ast.Node = cell
		if index, ok := cell.(*ast.IndexExpression); ok {
			if id, ok := index.Index.(*ast.Identifier); ok {
				carrier = id.Value
			}
			if name, ok := index.Left.(*ast.Identifier); ok {
				at = name // the word `Atomic`
			}
		}
		message := fmt.Sprintf(
			"Atomic[%s] cannot be built for %s: RISC-V atomics need the A extension (lr/sc and the amo instructions), which the %s does not have; build with --cpu %s (docs/spec/69-riscv-memory-refinement.md section 3)",
			carrier, t, described, fix)
		if i == 0 && len(cells) > atomicExtensionReportLimit {
			message += fmt.Sprintf("; the program declares %d atomic cells, the first %d are reported", len(cells), atomicExtensionReportLimit)
		}
		d := diagnostic.NewDiagnosticFromNodeWithCode(at, "compiler", CodeAtomicExtension, message)
		if d.File == "" {
			d.File = sourcePath // a single-file program's nodes carry no file
		}
		diags = append(diags, d)
	}
	return &DiagnosticError{Phase: "atomics", Diagnostics: diags}
}
