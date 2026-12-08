package stdlib

import (
	"regexp"
	"sync"
)

// FlatAlias relates one legacy unqualified spelling of import(std) to the
// declaration of the qualified package that owns it. When that package is
// loaded, the compiler removes the flat declaration and resolves the flat
// spelling to the package's internal name, so the two views share one
// nominal identity.
type FlatAlias struct {
	Flat   string
	Member string
}

// flatDeclaration matches a top-level declaration's name in a library file:
// an optional pub, the name, optional type parameters, and the colon.
var flatDeclaration = regexp.MustCompile(`(?m)^(?:pub )?([A-Za-z_][A-Za-z0-9_]*)(?:\[[^\]\n]*\])?: `)

func flatDeclarationNames(text string) []string {
	matches := flatDeclaration.FindAllStringSubmatch(text, -1)
	names := make([]string, 0, len(matches))
	for _, match := range matches {
		names = append(names, match[1])
	}
	return names
}

var (
	flatAliasesMu sync.Mutex
	flatAliases   = map[string][]FlatAlias{}
	flatPkgsOnce  sync.Once
	flatPackages  map[string]bool
	flatNamesOnce sync.Once
	flatNames     map[string]bool
)

// HasFlatPackage reports whether a standard library package contributes
// declarations to the flat import(std) prelude. Library-only packages
// (math, host, ...) have no flat spelling.
func HasFlatPackage(path string) bool {
	flatPkgsOnce.Do(func() {
		flatPackages = map[string]bool{}
		for _, spec := range flatPartSpecs() {
			if pkg := flatPackageOf(spec.file); pkg != "" {
				flatPackages[pkg] = true
			}
		}
	})
	return flatPackages[path]
}

// FlatAliasCompatible reports whether a package's flat declarations can be
// replaced by aliases to its canonical declarations without changing a
// user-visible signature. array_list is the exception: its flat view
// retags the package's narrow Error as the legacy CollectionError, so an
// alias would change the result type of every operation. It keeps the
// flat compatibility declarations until a wrapper or conversion is
// designed (docs/notes/stdlib-identity-2026-12.md).
func FlatAliasCompatible(path string) bool { return path != "array_list" }

// FlatAliases returns the legacy flat spellings a package contributes to
// import(std), each paired with the declaration it aliases. A package with
// no flat declarations (a library-only package such as math or host) has
// none. Only the requested package's files are flattened, so a program
// that imports one package does not pay for the rest of the library.
func FlatAliases(path string) []FlatAlias {
	flatAliasesMu.Lock()
	defer flatAliasesMu.Unlock()
	if aliases, ok := flatAliases[path]; ok {
		return aliases
	}
	aliases := buildFlatAliases(path)
	flatAliases[path] = aliases
	return aliases
}

// FlatNames returns every unqualified declaration name import(std) reserves,
// whether it comes from the legacy prelude or from a flattened package.
func FlatNames() map[string]bool {
	flatNamesOnce.Do(func() {
		flatNames = map[string]bool{}
		for _, part := range flatParts() {
			for _, name := range flatDeclarationNames(part.flat) {
				flatNames[name] = true
			}
		}
	})
	return flatNames
}

// buildFlatAliases pairs each flattened declaration with the source
// declaration it was derived from. Flatteners rename declarations and drop
// at most one (array_list's Error, which has no flat spelling); they never
// reorder or duplicate them, so the two name lists align. A flattener that
// changed shape returns no aliases for the package, which keeps its old
// flat declarations rather than silently dropping a name.
func buildFlatAliases(path string) []FlatAlias {
	var aliases []FlatAlias
	for _, spec := range flatPartSpecs() {
		if flatPackageOf(spec.file) != path || spec.derive == nil {
			continue
		}
		part := derivedPart(spec.file, spec.text, spec.derive)
		original := flatDeclarationNames(part.original)
		flat := flatDeclarationNames(part.flat)
		if len(original) != len(flat) && path == "array_list" {
			kept := original[:0]
			for _, name := range original {
				if name != "Error" {
					kept = append(kept, name)
				}
			}
			original = kept
		}
		if len(original) != len(flat) {
			return nil
		}
		for i, name := range flat {
			aliases = append(aliases, FlatAlias{Flat: name, Member: original[i]})
		}
	}
	return aliases
}
