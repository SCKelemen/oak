package prove

import (
	"slices"
	"strings"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/modules"
)

// SourceName spells the internal name of a theorem, or of a type a row's
// reason names, as the source does (docs/spec/125-verification.md section
// 4). The loader gives every
// declaration of a package other than the root, a nested module's included,
// a package-qualified internal name (modules.Mangle, docs/spec/83-modules.md
// section 3.5): `example_dcom_sm_sinner__holds` for `holds` in `module inner`
// of the package example.com/m. A theorem of a nested module of the root
// package is named through its modules, `inner.holds`, as `oak test --list`
// names it and as the root package's code writes it. A theorem of any other
// loaded package, or of a nested module of one, is named by that package's
// import path, `example.com/m/sub.holds`, as diagnostics spell it
// (modules.DemangleText). Any other name is the source's own and is returned
// as it is: a theorem of the root package, and a protocol's generated
// obligation (`capacity__base`), whose spelling demangles but names no
// package.
func SourceName(info *compiler.ModuleInfo, name string) string {
	path, declared, ok := modules.Demangle(name)
	if !ok || info == nil {
		return name
	}
	// A nested module's path is its enclosing package's path, a slash, and
	// its name; the loader refuses a directory that claims the same path.
	enclosing := path
	var through []string
	for slices.Contains(info.NestedModules, enclosing) {
		slash := strings.LastIndex(enclosing, "/")
		if slash < 0 {
			break
		}
		through = append([]string{enclosing[slash+1:]}, through...)
		enclosing = enclosing[:slash]
	}
	switch {
	case len(through) > 0 && enclosing == info.RootPackage:
		return strings.Join(through, ".") + "." + declared
	case len(through) > 0 || slices.Contains(info.Packages, path):
		return path + "." + declared
	}
	return name
}
