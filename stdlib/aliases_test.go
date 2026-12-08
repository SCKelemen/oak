package stdlib

import (
	"reflect"
	"sort"
	"strings"
	"testing"
)

// The flat import(std) surface is derived from the qualified packages, so
// every flat declaration must have a compatibility alias to the canonical
// declaration. A flattener that changes shape without the alias map
// following it would silently bring back a second nominal identity.
func TestFlatAliasesCoverEveryFlatDeclaration(t *testing.T) {
	want := map[string]map[string]bool{}
	for _, part := range flatParts() {
		if part.pkg == "" {
			continue
		}
		if want[part.pkg] == nil {
			want[part.pkg] = map[string]bool{}
		}
		for _, name := range flatDeclarationNames(part.flat) {
			want[part.pkg][name] = true
		}
	}
	for _, pkg := range sortedFlatPackages(want) {
		got := map[string]bool{}
		for _, alias := range FlatAliases(pkg) {
			got[alias.Flat] = true
		}
		if !reflect.DeepEqual(got, want[pkg]) {
			t.Errorf("%s: aliases cover %v, flat declarations are %v", pkg, sortedFlatNames(got), sortedFlatNames(want[pkg]))
		}
	}
}

// array_list keeps its flat compatibility declarations: its flat view
// retags the package's narrow Error as the legacy CollectionError, so an
// alias would change user-visible result types.
func TestIncompatibleFlatPackageKeepsItsDeclarations(t *testing.T) {
	if FlatAliasCompatible("array_list") {
		t.Fatal("array_list must keep its flat compatibility declarations")
	}
	splice := SplicedPackages(SpliceFull, false, map[string]bool{"array_list": true})
	if !strings.Contains(splice.Text(), "array_list_push") {
		t.Fatal("the flat array_list declarations were removed")
	}
	if !FlatAliasCompatible("strings") {
		t.Fatal("strings must alias its canonical declarations")
	}
	loaded := SplicedPackages(SpliceFull, false, map[string]bool{"strings": true})
	if strings.Contains(loaded.Text(), "TextBuilder: type = struct") {
		t.Fatal("the flat strings declarations were not removed")
	}
}

func TestCorePreludeHoldsOnlyCanonicalTypes(t *testing.T) {
	want := []string{"Option", "Optional", "Result", "Ordering", "Overflow"}
	if got := flatDeclarationNames(coreSource); !reflect.DeepEqual(got, want) {
		t.Fatalf("core prelude declares %v, want %v", got, want)
	}
	if imports := packageImports(t, "std", Prelude); len(imports) != 0 {
		t.Fatalf("the core prelude imports %v", imports)
	}
}

func sortedFlatPackages(set map[string]map[string]bool) []string {
	names := make([]string, 0, len(set))
	for name := range set {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

func sortedFlatNames(set map[string]bool) []string {
	names := make([]string, 0, len(set))
	for name := range set {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}
