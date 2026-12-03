package compiler

import (
	"errors"
	"strings"
	"testing"
)

// Both source locals are renamed when the indexed operand's return is
// lowered. Their scopes are apart: the block's `slot` ends with the block,
// and the function's is declared after the statement that holds it. The
// program declared the function's first, so that the block's shadowed it,
// which is OAK-T1003 without the return and was accepted with it
// (redeclared_after_return_test.go).
const indexedReturnWithShadow = `choose: (b: Bool): i32 {
  values := [2]i32{5, 37}
  picked: i32 = values[b ? { slot: i32 = 5; return slot } | 1]
  slot: i32 = picked
  slot
}
`

func returnModule(t *testing.T, choose string) Compilation {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":     helloManifest,
		"dep/dep.oak": "package dep\n\npub " + choose,
		"main.oak":    "package main\n\nimport(\"example.com/hello/dep\")\n\nmain: (): i32 = dep.choose(true) + dep.choose(false)\n",
	})
	return New().WithPackageDir(root)
}

func TestModuleGeneratedReturnIdentifiers(t *testing.T) {
	if code, trapped := buildPackageAndRun(t, returnModule(t, indexedReturnWithShadow)); trapped || code != 42 {
		t.Fatalf("qualified calls returned %d, trapped=%t; want 42", code, trapped)
	}
}

// A reserved spelling is refused by the name the source wrote, in a package
// and in a file that compiles alone (docs/spec/83-modules.md section 7):
// the lowering of the return beside it renames nothing the diagnostic
// reads.
func TestSourceReturnIdentifierReservations(t *testing.T) {
	for _, name := range []string{"return__operand_1", "local_neon_abi"} {
		choose := strings.ReplaceAll(indexedReturnWithShadow, "slot", name)
		for mode, comp := range map[string]Compilation{
			"module": returnModule(t, choose),
			"file":   New().WithSource("main.oak", choose+"main: (): i32 = choose(true) + choose(false)\n"),
		} {
			t.Run(mode+"/"+name, func(t *testing.T) {
				_, err := comp.SemanticModel().Get()
				var diagnostics *DiagnosticError
				if !errors.As(err, &diagnostics) {
					t.Fatalf("expected source reservation diagnostic, got %v", err)
				}
				var found bool
				for _, d := range diagnostics.Diagnostics {
					if d.Code == CodeReservedIdentifier {
						if !strings.Contains(d.Message, `"`+name+`"`) {
							t.Fatalf("reserved name diagnostic uses a generated spelling: %v", d)
						}
						found = true
					}
				}
				if !found {
					t.Fatalf("missing %s for %q: %v", CodeReservedIdentifier, name, err)
				}
			})
		}
	}
}

// A statement after a return is discarded by the lowering, and the names it
// spells are read before that: a reserved one is refused in a file that
// compiles alone as in a package, and a member label is no identifier of
// the source in either.
func TestUnreachableReturnSourceReservations(t *testing.T) {
	for _, tc := range []struct {
		name, tail string
		refused    bool
	}{
		{"double underscore", "bad__after: i32 = 1", true},
		{"ABI suffix", "bad_rvv_abi: i32 = 1", true},
		{"member label", "unused.bad__label", false},
	} {
		source := "main: (): i32 { return 42; " + tc.tail + " }\n"
		root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": "package main\n" + source})
		for _, mode := range []struct {
			name string
			comp Compilation
		}{
			{"file", New().WithSource("main.oak", source)},
			{"package", New().WithPackageDir(root)},
		} {
			t.Run(tc.name+"/"+mode.name, func(t *testing.T) {
				if mode.name == "file" {
					if _, err := mode.comp.Parse().Get(); err != nil {
						t.Fatalf("syntax parse: %v", err)
					}
				}
				_, err := mode.comp.SemanticModel().Get()
				if !tc.refused {
					if err != nil {
						t.Fatal(err)
					}
					return
				}
				var diagnostics *DiagnosticError
				if !errors.As(err, &diagnostics) {
					t.Fatalf("missing reserved source name: %v", err)
				}
				name, _, _ := strings.Cut(tc.tail, ":")
				for _, d := range diagnostics.Diagnostics {
					if d.Code == CodeReservedIdentifier && strings.Contains(d.Message, name) {
						return
					}
				}
				t.Fatalf("missing original reserved-name diagnostic: %v", err)
			})
		}
	}
}
