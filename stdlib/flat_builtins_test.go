package stdlib

import (
	"regexp"
	"testing"
)

// floatIntrinsicDeclaration matches a top-level declaration of min, max or
// abs, generic or not.
var floatIntrinsicDeclaration = regexp.MustCompile(`(?m)^(?:pub )?(min|max|abs)(?:\[[^\]]*\])?\s*:`)

// cmp exports min and max, the names of the float intrinsics of
// docs/spec/20-types.md section 11.3.5. Behind the qualifier they capture
// nothing (docs/spec/83-modules.md section 3.4); spliced into the flat
// import(std) view they would replace the intrinsics in every program that
// names the prelude. So the package stays out of that view, and neither the
// core prelude nor the flat prelude declares one of the three names.
func TestFlatPreludeDeclaresNoFloatIntrinsicName(t *testing.T) {
	exported := floatIntrinsicDeclaration.FindAllStringSubmatch(Packages["cmp"], -1)
	if len(exported) != 2 || exported[0][1] != "min" || exported[1][1] != "max" {
		t.Fatalf("cmp is expected to export exactly min and max of the intrinsic names, found %v", exported)
	}
	for _, view := range []struct{ name, text string }{
		{"the core prelude", Prelude},
		{"the flat import(std) prelude", FlatSource()},
	} {
		if found := floatIntrinsicDeclaration.FindAllString(view.text, -1); len(found) != 0 {
			t.Errorf("%s declares %q: a flat min, max or abs replaces the float intrinsic for every program that imports it; keep cmp a qualified package or give the flat spelling a prefix", view.name, found)
		}
	}
}
