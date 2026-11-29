package compiler

import (
	"errors"
	"strings"
	"testing"
)

// Both source locals are renamed when the indexed operand's return is lowered.
const indexedReturnWithShadow = `choose: (b: Bool): i32 {
  slot: i32 = 1
  values := [2]i32{5, 37}
  values[b ? { slot: i32 = 5; return slot } | slot]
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

func TestSourceReturnIdentifierReservations(t *testing.T) {
	for _, name := range []string{"return__operand_1", "local_neon_abi"} {
		choose := strings.ReplaceAll(indexedReturnWithShadow, "slot", name)
		for mode, comp := range map[string]Compilation{
			"module": returnModule(t, choose),
			"file":   New().WithSource("main.oak", choose+"main: (): i32 = choose(true) + choose(false)\n"),
		} {
			t.Run(mode+"/"+name, func(t *testing.T) {
				_, err := comp.SemanticModel().Get()
				if mode == "file" && name == "return__operand_1" {
					if err != nil {
						t.Fatalf("standalone file rejected a package-reserved spelling: %v", err)
					}
					return
				}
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
