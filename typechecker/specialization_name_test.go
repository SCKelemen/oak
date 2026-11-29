package typechecker

import (
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/modules"
)

func TestSpecializationSymbolRecoversTuple(t *testing.T) {
	// The checker keeps the short spelling for the first owner. Exercise
	// the encoded form explicitly so its recovery law is independent of
	// declaration or use order.
	components := []string{"A", "A_B", "_A", "B_", "u8", "3", "p__Value", "λ"}
	owners := make(map[string]Instantiation)
	for _, base := range components {
		for _, first := range components {
			for _, second := range components {
				want := Instantiation{ADT: base, Args: []string{first, second}}
				short := want.MangledName()
				owners[short] = Instantiation{ADT: "occupied"}
				name, cached := want.ChooseName(owners, false)
				if name == "" || cached {
					t.Fatalf("%v: unexpected existing symbol %q", want, name)
				}
				encoded, ok := strings.CutPrefix(name, "__oak_spec__")
				if !ok {
					t.Fatalf("%v: missing generated prefix in %q", want, name)
				}
				parts := strings.Split(encoded, modules.Separator)
				var got []string
				for _, part := range parts[:len(parts)-1] {
					value, ok := modules.Unescape(part)
					if !ok {
						t.Fatalf("malformed component %q", part)
					}
					got = append(got, value)
				}
				if parts[len(parts)-1] != "" || !slices.Equal(got, []string{base, first, second}) {
					t.Fatalf("%s decoded as %q", name, got)
				}
				owners[name] = want
				if again, hit := want.ChooseName(owners, false); !hit || again != name {
					t.Fatalf("cached %q as %q", name, again)
				}
			}
		}
	}
}
