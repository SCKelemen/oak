package codegen

import (
	"crypto/sha256"
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
)

// The loop's snapshot semantics are proved in Oak.Stdlib.SlicesMoveLaws.
// A change to its embedded source or lowered body selects the Oak loops.
func (cg *CodeGenerator) emitSliceMove(fn *ast.FunctionStatement) {
	const prefix = "slices" + modules.Separator + "move_uelements_"
	element, ok := strings.CutPrefix(fn.Name.Value, prefix)
	if !ok || len(fn.Parameters) != 4 || fn.Parameters[0].Type.String() != "[*]"+element ||
		fn.Token.SemanticContext != "slices#<stdlib>/slices.oak|"+fn.Name.Value ||
		cg.typeChecker == nil || cg.typeChecker.ElisionAuditEnabled() {
		return
	}
	switch element {
	case "Bool", "byte", "rune", "int", "uint", "ptr", "uptr",
		"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64",
		"f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2":
	default:
		return
	}
	source, ok := stdlibDeclarationText(stdlib.Packages["slices"], fn, "move_elements[T]")
	if !ok {
		return
	}
	digest := sha256.Sum256([]byte(source + "\x00" + fn.Body.String()))
	if fmt.Sprintf("%x", digest) != "34e9456b51c3865285a5055b48e9f1c41239c148b0c8b2bdb709ffa9ecbe28a3" {
		return
	}
	// The size and bounds checks also cover direct callers of this helper.
	// Zero-length spans may have a null base. Form pointers only for a
	// nonempty, valid transfer whose byte count fits size_t.
	cg.writeRaw(`#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING) && !defined(OAK_PORTABLE_INTRINSICS) && (defined(__GNUC__) || defined(__clang__))
  if (count && dst != src && dst <= storage.len && count <= storage.len - dst &&
      src <= storage.len && count <= storage.len - src &&
      sizeof *storage.base <= SIZE_MAX / count) {
    __builtin_memmove(storage.base + dst, storage.base + src, count * sizeof *storage.base);
    return;
  }
#endif
`)
}
