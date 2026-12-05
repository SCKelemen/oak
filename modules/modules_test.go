package modules

import (
	"fmt"
	"math/rand"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/packageapi"
)

// Mangling laws (docs/spec/83-modules.md section 7, Oak.Modules.Mangle).

func TestEscapeNeverProducesAdjacentUnderscores(t *testing.T) {
	inputs := []string{"", "_", "__", "a__b", "___", "x_", "_x", "a/b.c-d_e", "ünïcödé", "😀", "a b"}
	for _, input := range inputs {
		escaped := Escape(input)
		if strings.Contains(escaped, "__") {
			t.Fatalf("Escape(%q) = %q contains %q", input, escaped, "__")
		}
		for _, r := range escaped {
			if !isASCIIAlnum(r) && r != '_' {
				t.Fatalf("Escape(%q) = %q leaves the identifier alphabet", input, escaped)
			}
		}
	}
}

func TestUnescapeEscapeRoundTrip(t *testing.T) {
	inputs := []string{"", "_", "__", "a__b", "ring_pop", "example.com/net/http", "a-b", "ünïcödé", "😀_x", "_x000041"}
	for _, input := range inputs {
		got, ok := Unescape(Escape(input))
		if !ok || got != input {
			t.Fatalf("Unescape(Escape(%q)) = (%q, %v)", input, got, ok)
		}
	}
}

func TestUnescapeRejectsNonImages(t *testing.T) {
	for _, bad := range []string{"_", "a_", "_q", "_x12", "_x12345g", "a.b", "a b", "__"} {
		if got, ok := Unescape(bad); ok {
			t.Fatalf("Unescape(%q) accepted as %q", bad, got)
		}
	}
}

func TestMangleDemangleRoundTrip(t *testing.T) {
	cases := [][2]string{
		{"example.com/net", "listen"},
		{"strings", "trim_left"},
		{"a_b", "c"}, {"a", "b_c"}, // the classic ambiguity, resolved by escaping
		{"x", "_leading"}, {"x_", "y"},
	}
	seen := map[string][2]string{}
	for _, c := range cases {
		internal := Mangle(c[0], c[1])
		if prev, dup := seen[internal]; dup {
			t.Fatalf("Mangle collision: %v and %v both map to %q", prev, c, internal)
		}
		seen[internal] = c
		path, name, ok := Demangle(internal)
		if !ok || path != c[0] || name != c[1] {
			t.Fatalf("Demangle(Mangle(%q, %q)) = (%q, %q, %v)", c[0], c[1], path, name, ok)
		}
		if !Reserved(internal) {
			t.Fatalf("mangled name %q must be reserved for user code", internal)
		}
	}
}

// Differential witness: random paths/names never collide and always
// round-trip, so the reserved-sequence rule makes capture impossible.
func TestMangleRandomizedInjective(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	alphabet := []rune("abcXYZ019_/.-é")
	random := func() string {
		n := rng.Intn(6)
		var b strings.Builder
		for i := 0; i < n; i++ {
			b.WriteRune(alphabet[rng.Intn(len(alphabet))])
		}
		return b.String()
	}
	seen := map[string][2]string{}
	for i := 0; i < 20000; i++ {
		path, name := random(), random()
		internal := Mangle(path, name)
		if prev, dup := seen[internal]; dup && (prev[0] != path || prev[1] != name) {
			t.Fatalf("collision: %v vs %v -> %q", prev, [2]string{path, name}, internal)
		}
		seen[internal] = [2]string{path, name}
		p, n, ok := Demangle(internal)
		if !ok || p != path || n != name {
			t.Fatalf("round trip failed for (%q, %q): (%q, %q, %v)", path, name, p, n, ok)
		}
	}
}

func TestDemangleText(t *testing.T) {
	text := "undefined variable: example_dcom_snet__listen (in oak_x__y__z)"
	got := DemangleText(text)
	want := "undefined variable: example.com/net.listen (in oak_x__y__z)"
	if got != want {
		t.Fatalf("DemangleText = %q, want %q", got, want)
	}
}

// The symbol of an instance whose customary symbol is taken is no name a
// program can write, so no message may print it. DemangleText rewrites it
// to the application the source writes. The re-run of the review found
// "argument 1: expected __oak_spec__Idx__Thread__, got Idx_Thread".
func TestDemangleTextSpellsInstances(t *testing.T) {
	for _, tt := range []struct{ text, want string }{
		{"argument 1: expected __oak_spec__Idx__Thread__, got Idx_Thread", "argument 1: expected Idx[Thread], got Idx_Thread"},
		{"argument 2: expected __oak_spec__IrqId__4__, got IrqId_4", "argument 2: expected IrqId[4], got IrqId_4"},
		// Several arguments, and underscores inside a name.
		{"[2]__oak_spec__Pair__u8__Box_uu8__ here", "[2]Pair[u8, Box_u8] here"},
		// An argument that is itself such a symbol.
		{"__oak_spec__Box___u_uoak_uspec_u_uBox_u_uu8_u_u__", "Box[Box[u8]]"},
		// A declaration and an argument of an imported package.
		{"__oak_spec__example_udcom_usgeo_u_uIdx__example_udcom_usgeo_u_uThread__", "example.com/geo.Idx[example.com/geo.Thread]"},
		// Text that only resembles one is left as it is.
		{"__oak_spec__", "__oak_spec__"},
		{"__oak_spec__Idx", "__oak_spec__Idx"},
		{"__oak_spec__Idx__Thread", "__oak_spec__Idx__Thread"},
		{"oak___oak_spec__add__u8__", "oak___oak_spec__add__u8__"},
	} {
		if got := DemangleText(tt.text); got != tt.want {
			t.Errorf("DemangleText(%q) = %q, want %q", tt.text, got, tt.want)
		}
	}
}

// A member of an instance of a generic package carries the instance's path,
// and the path the atoms of its arguments (docs/spec/83-modules.md sections
// 6.7 and 7). An atom is a name of the elaborated program: the internal
// name of a package's type, the encoding of an application or of an array
// type. A message prints each as the source spells it; an instance at a
// type of a package printed that type's internal name.
func TestDemangleTextSpellsTheArgumentsOfAnInstance(t *testing.T) {
	member := func(path, name string) string { return Mangle(path, name) }
	own := Mangle("example.com/m", "Ow")
	for _, tt := range []struct{ text, want string }{
		// A builtin and an integer are spelled as they are.
		{member(InstancePath("example.com/pair", []string{"u8", "3"}), "make"), "example.com/pair@u8,3.make"},
		// A type of a package.
		{member(InstancePath("example.com/g", []string{own}), "probe"), "example.com/g@example.com/m.Ow.probe"},
		// An application of a generic type, of the root and of a package.
		{member(InstancePath("example.com/g", []string{ApplicationAtom("Box", []string{"u8"})}), "probe"), "example.com/g@Box[u8].probe"},
		{member(InstancePath("example.com/g", []string{ApplicationAtom(Mangle("example.com/m", "Box"), []string{own})}), "probe"), "example.com/g@example.com/m.Box[example.com/m.Ow].probe"},
		// An array type.
		{member(InstancePath("example.com/g", []string{ArrayAtom("2", "u8")}), "probe"), "example.com/g@[2]u8.probe"},
		// A member of an instance of an instance's type.
		{member(InstancePath("example.com/g", []string{member(InstancePath("example.com/pair", []string{"u8", "3"}), "Pair")}), "probe"), "example.com/g@example.com/pair@u8,3.Pair.probe"},
		// A nested module of an instance.
		{member(InstancePath("example.com/g", []string{own})+"/inner", "probe"), "example.com/g@example.com/m.Ow/inner.probe"},
		// The path of an instance in a message, as a word of its own.
		{"import \"" + InstancePath("example.com/g", []string{own}) + "\" is unused", "import \"example.com/g@example.com/m.Ow\" is unused"},
	} {
		if got := DemangleText(tt.text); got != tt.want {
			t.Errorf("DemangleText(%q) = %q, want %q", tt.text, got, tt.want)
		}
	}
}

// The atoms of two arguments are one only where the arguments are one
// (section 7): an application and a type whose name is the application's
// customary symbol were one atom, `Box_u8`, and so were an array and a
// type named for it.
func TestAtomsOfAnApplicationAndOfAnArrayAreTheirOwn(t *testing.T) {
	atoms := map[string]string{}
	for spelled, atom := range map[string]string{
		"Box[u8]":       ApplicationAtom("Box", []string{"u8"}),
		"Box_u8":        "Box_u8",
		"Box[u8][u8]":   ApplicationAtom(ApplicationAtom("Box", []string{"u8"}), []string{"u8"}),
		"Box[u8, u8]":   ApplicationAtom("Box", []string{"u8", "u8"}),
		"Box_u8[u8]":    ApplicationAtom("Box_u8", []string{"u8"}),
		"Box[u8_u8]":    ApplicationAtom("Box", []string{"u8_u8"}),
		"[2]u8":         ArrayAtom("2", "u8"),
		"u8_2":          "u8_2",
		"u8[2]":         ApplicationAtom("u8", []string{"2"}),
		"[2][3]u8":      ArrayAtom("2", ArrayAtom("3", "u8")),
		"[3][2]u8":      ArrayAtom("3", ArrayAtom("2", "u8")),
		"m.Box[u8]":     ApplicationAtom(Mangle("example.com/m", "Box"), []string{"u8"}),
		"m.Box_8":       Mangle("example.com/m", "Box_8"),
		"m.Box_u8":      Mangle("example.com/m", "Box_u8"),
		"m.Box[m.Ow]":   ApplicationAtom(Mangle("example.com/m", "Box"), []string{Mangle("example.com/m", "Ow")}),
		"m.Box_m.Ow...": Mangle("example.com/m", "Box") + "_" + Mangle("example.com/m", "Ow"),
	} {
		if other, taken := atoms[atom]; taken {
			t.Errorf("%s and %s have one atom, %q", spelled, other, atom)
		}
		atoms[atom] = spelled
		if strings.Contains(atom, InstanceMark) || strings.Contains(atom, AtomSeparator) || strings.Contains(atom, "/") {
			t.Errorf("the atom of %s, %q, holds a mark of the path", spelled, atom)
		}
	}
}

// A package has a path and a member has a name. A word with nothing on
// one side of the separator is no internal name, and a message that holds
// one says what it says: the diagnostic of the reservation named "the
// reserved sequence .", and a C symbol `__error` was printed `.error`.
func TestDemangleTextLeavesAWordWithoutAPathOrAName(t *testing.T) {
	for _, tt := range []struct{ text, want string }{
		{`identifier "a_b" contains the reserved sequence __`, `identifier "a_b" contains the reserved sequence __`},
		{"extern symbol __error", "extern symbol __error"},
		{"section __DATA,__const", "section __DATA,__const"},
		{"trailing__ and __ and ____", "trailing__ and __ and ____"},
		// A name with both is still spelled as the source spells it.
		{"expected geo__Vec, got u32", "expected geo.Vec, got u32"},
	} {
		if got := DemangleText(tt.text); got != tt.want {
			t.Errorf("DemangleText(%q) = %q, want %q", tt.text, got, tt.want)
		}
	}
}

// Dependency order (section 5, Oak.Modules.Order).

func TestOrderPlacesImportsFirst(t *testing.T) {
	imports := map[string][]string{
		"main":            {"example.com/m/b", "example.com/m/a"},
		"example.com/m/b": {"example.com/m/a", "example.com/m/c"},
		"example.com/m/a": {"example.com/m/c"},
		"example.com/m/c": nil,
	}
	nodes := []string{"main", "example.com/m/a", "example.com/m/b", "example.com/m/c"}
	order, stuck := Order(nodes, imports)
	if stuck != nil {
		t.Fatalf("unexpected stuck set %v", stuck)
	}
	position := map[string]int{}
	for i, node := range order {
		position[node] = i
	}
	if len(position) != len(nodes) {
		t.Fatalf("order %v is not a permutation of %v", order, nodes)
	}
	for node, deps := range imports {
		for _, dep := range deps {
			if position[dep] >= position[node] {
				t.Fatalf("%s placed at %d before its import %s at %d", node, position[node], dep, position[dep])
			}
		}
	}
	// Determinism: same input, same order.
	again, _ := Order(nodes, imports)
	if !reflect.DeepEqual(order, again) {
		t.Fatalf("order is not deterministic: %v vs %v", order, again)
	}
}

func TestOrderReportsCycle(t *testing.T) {
	imports := map[string][]string{
		"main":               {"example.com/m/a"},
		"example.com/m/a":    {"example.com/m/b"},
		"example.com/m/b":    {"example.com/m/a"},
		"example.com/m/leaf": nil,
	}
	nodes := []string{"main", "example.com/m/a", "example.com/m/b", "example.com/m/leaf"}
	order, stuck := Order(nodes, imports)
	if !reflect.DeepEqual(order, []string{"example.com/m/leaf"}) {
		t.Fatalf("order = %v", order)
	}
	if !reflect.DeepEqual(stuck, []string{"example.com/m/a", "example.com/m/b", "main"}) {
		t.Fatalf("stuck = %v", stuck)
	}
	// Every stuck package imports a stuck package.
	inStuck := map[string]bool{}
	for _, s := range stuck {
		inStuck[s] = true
	}
	for _, s := range stuck {
		found := false
		for _, imported := range imports[s] {
			found = found || inStuck[imported]
		}
		if !found {
			t.Fatalf("stuck package %s has no stuck import", s)
		}
	}
	cycle := ImportCycle(stuck, imports)
	if !reflect.DeepEqual(cycle, []string{"example.com/m/a", "example.com/m/b"}) {
		t.Fatalf("cycle = %v", cycle)
	}
}

// Import paths (section 3).

func TestValidateImportPath(t *testing.T) {
	good := []string{"std", "testing", "example.com/net", "example.com/net/http2", "a-b.c/d_e", "x/y/z"}
	for _, p := range good {
		if err := ValidateImportPath(p); err != nil {
			t.Fatalf("ValidateImportPath(%q) = %v", p, err)
		}
	}
	bad := []string{"", "/a", "a/", "a//b", "a/../b", "./a", "..", "A", "a b", "a/_b", "a/-b", "a/b__c", "ä", "a\\b", strings.Repeat("a", 257)}
	for _, p := range bad {
		if err := ValidateImportPath(p); err == nil {
			t.Fatalf("ValidateImportPath(%q) accepted", p)
		}
	}
	if !IsStandardLibraryPath("std") || !IsStandardLibraryPath("encoding/utf8") || IsStandardLibraryPath("example.com/x") {
		t.Fatal("standard library path rule broken")
	}
	if LastSegment("example.com/net/http") != "http" || LastSegment("std") != "std" {
		t.Fatal("LastSegment broken")
	}
	if !ValidPackageName("http2") || !ValidPackageName("my_pkg") || ValidPackageName("Http") || ValidPackageName("a__b") || ValidPackageName("_x") || ValidPackageName("") {
		t.Fatal("ValidPackageName broken")
	}
	if !HasPathPrefix("a/b/c", "a/b") || HasPathPrefix("a/bc", "a/b") || !HasPathPrefix("a", "a") {
		t.Fatal("HasPathPrefix broken")
	}
}

// Manifests (section 4).

func TestParseManifest(t *testing.T) {
	manifest, err := ParseManifest(`
// module manifest
module example.com/hello
oak 0.1.0

require example.com/dep 1.2.0
require example.com/other 0.3.1 // trailing comment
replace example.com/dep => ../dep
profile strict
steady example.com/hello serve
steady example.com/hello/net poll
`)
	if err != nil {
		t.Fatal(err)
	}
	if manifest.Path != "example.com/hello" || manifest.Oak != "0.1.0" || manifest.Profile != "strict" {
		t.Fatalf("manifest = %+v", manifest)
	}
	if plain, err := ParseManifest("module example.com/x\n"); err != nil || plain.Profile != "" {
		t.Fatalf("manifest without profile = %+v, %v", plain, err)
	}
	if len(manifest.Requires) != 2 || manifest.Requires[0].Path != "example.com/dep" || manifest.Requires[0].Version != (packageapi.Version{Major: 1, Minor: 2}) {
		t.Fatalf("requires = %+v", manifest.Requires)
	}
	if manifest.Replaces["example.com/dep"] != "../dep" {
		t.Fatalf("replaces = %v", manifest.Replaces)
	}
	if len(manifest.Steady) != 2 || manifest.Steady[0] != (SteadyEntry{Path: "example.com/hello", Name: "serve"}) || manifest.Steady[1].Name != "poll" {
		t.Fatalf("steady = %+v", manifest.Steady)
	}
	bad := map[string]string{
		"missing module":     "oak 0.1.0\n",
		"unknown directive":  "module example.com/x\nfetch y\n",
		"stdlib module path": "module strings\n",
		"bad version":        "module example.com/x\nrequire example.com/y 1.2\n",
		"duplicate module":   "module example.com/x\nmodule example.com/y\n",
		"duplicate require":  "module example.com/x\nrequire example.com/y 1.0.0\nrequire example.com/y 1.0.1\n",
		"replace unrequired": "module example.com/x\nreplace example.com/y => ../y\n",
		"replace shape":      "module example.com/x\nrequire example.com/y 1.0.0\nreplace example.com/y ../y\n",
		"require stdlib":     "module example.com/x\nrequire strings 1.0.0\n",
		"unknown profile":    "module example.com/x\nprofile lenient\n",
		"profile arity":      "module example.com/x\nprofile\n",
		"duplicate profile":  "module example.com/x\nprofile strict\nprofile default\n",
		"steady arity":       "module example.com/x\nsteady example.com/x\n",
		"steady bad path":    "module example.com/x\nsteady strings serve\n",
		"steady bad name":    "module example.com/x\nsteady example.com/x 9serve\n",
		"duplicate steady":   "module example.com/x\nsteady example.com/x serve\nsteady example.com/x serve\n",
		"admit arity":        "module example.com/x\nadmit\n",
		"admit unknown code": "module example.com/x\nadmit OAK-Z9999\n",
		"admit an error":     "module example.com/x\nadmit OAK-B0101\n",
		"admit a warning that is not an assumption": "module example.com/x\nadmit OAK-T0202\n",
		"duplicate admit": "module example.com/x\nadmit OAK-B0110\nadmit OAK-B0110\n",
	}
	for name, text := range bad {
		if _, err := ParseManifest(text); err == nil {
			t.Fatalf("%s: manifest accepted", name)
		}
	}
}

// Minimal version selection (section 4.2, Oak.Modules.Versions).

func TestSelectIsMaximumOfRequirements(t *testing.T) {
	v := func(a, b, c int) packageapi.Version { return packageapi.Version{Major: a, Minor: b, Patch: c} }
	selected := Select([]Requirement{
		{Path: "example.com/a", Version: v(1, 2, 0)}, {Path: "example.com/b", Version: v(0, 1, 0)},
		{Path: "example.com/a", Version: v(1, 10, 0)}, {Path: "example.com/a", Version: v(1, 9, 9)},
	})
	if selected["example.com/a"] != v(1, 10, 0) || selected["example.com/b"] != v(0, 1, 0) {
		t.Fatalf("selected = %v", selected)
	}
	if !reflect.DeepEqual(SelectedPaths(selected), []string{"example.com/a", "example.com/b"}) {
		t.Fatalf("paths = %v", SelectedPaths(selected))
	}
	if !Less(v(1, 9, 9), v(1, 10, 0)) || Less(v(2, 0, 0), v(1, 99, 99)) || Less(v(1, 0, 0), v(1, 0, 0)) {
		t.Fatal("Less broken")
	}
}

// Visibility and sealing (section 6, Oak.Modules.Visibility).

func TestLookupVisibilityAndSealing(t *testing.T) {
	exports := Exports{
		"pub_fn":  {Name: "pub_fn", Kind: KindValue, Exported: true},
		"priv_fn": {Name: "priv_fn", Kind: KindValue},
		"Key":     {Name: "Key", Kind: KindType, Exported: true, Opaque: true},
	}
	if _, outcome := Lookup(exports, nil, "pub_fn"); outcome != Resolved {
		t.Fatalf("pub_fn: %v", outcome)
	}
	if _, outcome := Lookup(exports, nil, "priv_fn"); outcome != NotExported {
		t.Fatalf("priv_fn: %v", outcome)
	}
	if _, outcome := Lookup(exports, nil, "nope"); outcome != NoSuchMember {
		t.Fatalf("nope: %v", outcome)
	}
	sig := &Signature{Members: map[string]MemberKind{"Key": KindType, "priv_fn": KindValue}}
	if _, outcome := Lookup(exports, sig, "pub_fn"); outcome != NotInSignature {
		t.Fatalf("sealed pub_fn: %v", outcome)
	}
	// Sealing never widens: a private member listed in the signature stays
	// unreachable.
	if _, outcome := Lookup(exports, sig, "priv_fn"); outcome != NotExported {
		t.Fatalf("sealed priv_fn: %v", outcome)
	}
	member, outcome := Lookup(exports, sig, "Key")
	if outcome != Resolved || !member.Opaque {
		t.Fatalf("sealed Key: %v %+v", outcome, member)
	}
	problems := Conforms(exports, Signature{Members: map[string]MemberKind{"Key": KindValue, "pub_fn": KindValue, "missing": KindType}}, []string{"Key", "pub_fn", "missing"})
	if len(problems) != 2 || problems[0].Name != "Key" || problems[0].Want != KindValue || problems[0].Got != KindType || problems[1].Name != "missing" || problems[1].Outcome != NoSuchMember {
		t.Fatalf("problems = %+v", problems)
	}
	if !ProjectionAllowed("p", "p", true) || ProjectionAllowed("p", "q", true) || !ProjectionAllowed("p", "q", false) {
		t.Fatal("ProjectionAllowed broken")
	}
}

// OpenBind against Oak.Modules.OpenImports: rejected iff an export is
// bound (openBind_none_iff); accepted binds exactly the exports, none bound
// before (openBind_some); growth is monotone toward rejection
// (openBind_none_mono).
func TestOpenBindLaws(t *testing.T) {
	rng := rand.New(rand.NewSource(23))
	for round := 0; round < 500; round++ {
		bound := map[string]bool{}
		for i := 0; i < rng.Intn(6); i++ {
			bound[fmt.Sprintf("n%d", rng.Intn(8))] = true
		}
		var exports []string
		for i := 0; i < rng.Intn(6); i++ {
			exports = append(exports, fmt.Sprintf("n%d", rng.Intn(8)))
		}
		isBound := func(name string) bool { return bound[name] }
		names, collisions := OpenBind(isBound, exports)
		anyBound := false
		for _, name := range exports {
			if bound[name] {
				anyBound = true
			}
		}
		if (len(collisions) != 0) != anyBound {
			t.Fatalf("rejected=%v but bound export present=%v (%v %v)", len(collisions) != 0, anyBound, exports, bound)
		}
		if len(collisions) == 0 {
			if len(names) != len(exports) {
				t.Fatalf("accepted open must bind exactly the exports: %v vs %v", names, exports)
			}
			for i, name := range names {
				if name != exports[i] || bound[name] {
					t.Fatalf("accepted open bound %q, which was already bound or out of order", name)
				}
			}
		} else {
			if names != nil {
				t.Fatal("a rejected open must bind nothing")
			}
			_, more := OpenBind(isBound, append(exports, "extra"))
			if len(more) == 0 {
				t.Fatal("adding exports must not turn a rejection into an acceptance")
			}
		}
	}
}

// admit names recorded-assumption codes the strict profile accepts for this
// module (docs/spec/85-discipline.md section 7); the admissible set is
// exactly the assumptions the checker leaves standing as warnings.
func TestManifestAdmit(t *testing.T) {
	manifest, err := ParseManifest("module example.com/x\nprofile strict\nadmit OAK-B0110\nadmit OAK-D0103 // bounded elsewhere\n")
	if err != nil {
		t.Fatal(err)
	}
	if len(manifest.Admits) != 2 || manifest.Admits[0] != "OAK-B0110" || manifest.Admits[1] != "OAK-D0103" {
		t.Fatalf("admits = %v", manifest.Admits)
	}
	for code := range AdmissibleAssumptions {
		if _, err := ParseManifest("module example.com/x\nadmit " + code + "\n"); err != nil {
			t.Fatalf("%s must be admissible: %v", code, err)
		}
	}
	_, err = ParseManifest("module example.com/x\nadmit OAK-B0109\n")
	if err == nil || !strings.Contains(err.Error(), "not an admissible recorded assumption") || !strings.Contains(err.Error(), "OAK-B0110") {
		t.Fatalf("an error code is never admissible, and the message names the admissible set: %v", err)
	}
}
