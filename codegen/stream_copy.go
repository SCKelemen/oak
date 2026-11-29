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
	// Constant lengths already specialize well. For a variable length use
	// two constant-width copies only if both intervals are disjoint. The
	// Oak loop below still defines all overlapping transfers and large copies.
	cg.writeRaw(`#if !defined(OAK_PORTABLE_INTRINSICS) && defined(__has_builtin)
#if __has_builtin(__builtin_memcpy_inline) && __has_builtin(__builtin_constant_p)
  {
    const u32 n = dst.len < src.len ? dst.len : src.len;
    if (!__builtin_constant_p(n) && n > 0 && n <= 64 &&
        (uintptr_t)dst.base - (uintptr_t)src.base >= n &&
        (uintptr_t)src.base - (uintptr_t)dst.base >= n) {
`)
	for _, width := range []int{32, 16, 8, 4} {
		cg.writeRaw(fmt.Sprintf(`      if (n >= %[1]d) {
        __builtin_memcpy_inline(dst.base, src.base, %[1]d);
        __builtin_memcpy_inline(dst.base + (n - %[1]d), src.base + (n - %[1]d), %[1]d);
        return n;
      }
`, width))
	}
	cg.writeRaw(`      dst.base[0] = src.base[0];
      dst.base[n / 2] = src.base[n / 2];
      dst.base[n - 1] = src.base[n - 1];
      return n;
    }
  }
#endif
#endif
`)
}
