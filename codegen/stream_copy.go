package codegen

import (
	"crypto/sha256"
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
)

// See shortCopy_refines_prefix in Oak.Stdlib.StreamLaws.
const streamCopyPrefixPin = "830f0d22a399d8dfb2466e8fa5a1a7a4c9fa712d04e8eb4e973ed9c1279c67e0"

// This leaf has no user-defined callees. As for bits, bind the alternate
// realization to both the embedded declaration and its lowered syntax tree.
func (cg *CodeGenerator) emitShortStreamCopy(fn *ast.FunctionStatement) {
	if fn.Token.SemanticContext != "stream#<stdlib>/stream.oak" || fn.Receiver != nil ||
		fn.Name.Value != "stream"+modules.Separator+modules.Escape("copy_prefix") ||
		cg.typeChecker == nil || cg.typeChecker.ElisionAuditEnabled() {
		return
	}
	source, ok := stdlibDeclarationText(stdlib.Packages["stream"], fn, "copy_prefix")
	if !ok {
		return
	}
	digest := sha256.Sum256([]byte(source + "\x00" + fn.String()))
	if fmt.Sprintf("%x", digest) != streamCopyPrefixPin {
		return
	}
	// The text below names the function's two parameters as its signature
	// spells them (cVariable), where it once wrote `dst` and `src` by
	// hand: the two are one spelling for those names today, and another
	// the day a variable of that name is escaped.
	if len(fn.Parameters) != 2 || fn.Parameters[0] == nil || fn.Parameters[0].Name == nil || fn.Parameters[1] == nil || fn.Parameters[1].Name == nil {
		return
	}
	dst, src := cg.cVariable(fn.Parameters[0].Name.Value), cg.cVariable(fn.Parameters[1].Name.Value)
	// Constant lengths already specialize well. For a variable length use
	// two constant-width copies only if both intervals are disjoint. The
	// Oak loop below still defines all overlapping transfers and large copies.
	cg.writeRaw(fmt.Sprintf(`#if !defined(OAK_PORTABLE_INTRINSICS) && defined(__has_builtin)
#if __has_builtin(__builtin_memcpy_inline) && __has_builtin(__builtin_constant_p)
  {
    const u32 n = %[1]s.len < %[2]s.len ? %[1]s.len : %[2]s.len;
    if (!__builtin_constant_p(n) && n > 0 && n <= 64 &&
        (uintptr_t)%[1]s.base - (uintptr_t)%[2]s.base >= n &&
        (uintptr_t)%[2]s.base - (uintptr_t)%[1]s.base >= n) {
`, dst, src))
	for _, width := range []int{32, 16, 8, 4} {
		cg.writeRaw(fmt.Sprintf(`      if (n >= %[3]d) {
        __builtin_memcpy_inline(%[1]s.base, %[2]s.base, %[3]d);
        __builtin_memcpy_inline(%[1]s.base + (n - %[3]d), %[2]s.base + (n - %[3]d), %[3]d);
        return n;
      }
`, dst, src, width))
	}
	cg.writeRaw(fmt.Sprintf(`      %[1]s.base[0] = %[2]s.base[0];
      %[1]s.base[n / 2] = %[2]s.base[n / 2];
      %[1]s.base[n - 1] = %[2]s.base[n - 1];
      return n;
    }
  }
#endif
#endif
`, dst, src))
}
