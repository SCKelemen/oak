package compiler

import (
	"errors"
	"fmt"
	"strings"
	"testing"
)

// A binding under a nested variant pattern is the one pattern shape the C
// backend does not lower (docs/spec/90-backend.md §5a). The backend said so
// itself, while it generated code: `oak vet` accepted `.Some(.Some(n))` and
// `oak build` refused it with "codegen: 8:34: the pattern ... nests a
// pattern inside a payload", which had no code and named the end of the
// arm. The check runs before any backend, for every compilation that
// lowers for the code generator and for one that asks (`oak vet`), and
// reports one coded diagnostic at the binding.

const matchLoweringTypes = "Res: type = Ok: i32 | Err: i32\nOpt[T]: type =\n  | Some: T\n  | None\n\n"

// refusedPatterns runs the stage and returns its rejection by the patterns
// phase, failing the test for anything else.
func refusedPatterns(t *testing.T, name string, err error) *DiagnosticError {
	t.Helper()
	var refused *DiagnosticError
	if !errors.As(err, &refused) || refused.Phase != "patterns" {
		t.Fatalf("%s = %v, want a rejection by the patterns phase", name, err)
	}
	for _, d := range refused.Diagnostics {
		if d.Code != CodeMatchShapeNotLowered || !d.HasPosition() || !strings.Contains(d.Title, "nests a pattern inside a payload") {
			t.Fatalf("%s: want %s with a position, got %s", name, CodeMatchShapeNotLowered, d.PlainText())
		}
	}
	return refused
}

func TestNestedBindingPatternIsRefusedBeforeAnyBackend(t *testing.T) {
	for _, tt := range []struct {
		name, body string
		at         []string // line:column of each binding, in source order
	}{
		{
			name: "statement position",
			body: "f: (w: Opt[Res]): i32 {\n  r: i32 = 0\n  w ?\n    | .Some(.Ok(v)) -> { r = v }\n    | .Some(.Err(e)) -> { r = e + 1 }\n    | .None -> { r = 3 }\n  r\n}\n",
			at:   []string{"9:17", "10:18"},
		},
		{
			name: "return position",
			body: "f: (w: Opt[Res]): i32 = w ? .Some(.Ok(v)) => v | .Some(.Err(e)) => e + 1 | .None => 0\n",
			at:   []string{"6:39", "6:61"},
		},
		{
			name: "value position",
			body: "f: (w: Opt[Res]): i32 = (w ? .Some(.Ok(v)) => v | .Some(.Err(e)) => e + 1 | .None => 0) + 1\n",
			at:   []string{"6:40", "6:62"},
		},
		{
			name: "three levels",
			body: "f: (w: Opt[Opt[Res]]): i32 = w ? .Some(.Some(.Ok(v))) => v | _ => 0\n",
			at:   []string{"6:50"},
		},
		{
			// One template, two instances: the tokens are the template's,
			// and the pattern is reported once.
			name: "generic function",
			body: "pick[T]: (w: Opt[Opt[T]], d: T): T = w ? .Some(.Some(v)) => v | _ => d\nf: (w: Opt[Res]): i32 = pick[i32](.Some(.Some(1)), 2) + i32(pick[u8](.Some(.Some(u8(1))), u8(2)))\n",
			at:   []string{"6:54"},
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			src := matchLoweringTypes + tt.body + "\nmain: (): i32 = 0\n"
			comp := New().WithSource("nested.oak", src)
			// What the checker alone is asked: the pattern is Oak, and the
			// interpreter and the Lean extraction evaluate it.
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("Check = %v, want the program accepted", err)
			}
			_, emitErr := comp.EmitC().Get()
			_, vetErr := comp.WithCodegenChecks().Check().Get()
			built, vetted := refusedPatterns(t, "EmitC", emitErr), refusedPatterns(t, "WithCodegenChecks().Check", vetErr)
			if built.Error() != vetted.Error() {
				t.Fatalf("the build and the check disagree:\n%v\n%v", built, vetted)
			}
			var at []string
			for _, d := range built.Diagnostics {
				at = append(at, fmt.Sprintf("%d:%d", d.Range.Start.Line+1, d.Range.Start.Character+1))
			}
			if strings.Join(at, " ") != strings.Join(tt.at, " ") {
				t.Fatalf("diagnostics at %v, want %v:\n%v", at, tt.at, built)
			}
		})
	}
}

// A nested variant pattern that binds nothing is lowered to a guard on both
// tags, and a binding directly under a variant is declared in the arm:
// neither is refused, by the check or by the backend.
func TestNestedPatternWithoutABindingIsLowered(t *testing.T) {
	for name, body := range map[string]string{
		"nested tags":       "f: (w: Opt[Res]): i32 {\n  r: i32 = 0\n  w ?\n    | .Some(.Ok(_)) -> { r = 1 }\n    | .Some(.Err(_)) -> { r = 2 }\n    | .None -> { r = 3 }\n  r\n}\n",
		"nested literal":    "f: (w: Opt[Opt[Bool]]): i32 = w ? .Some(.Some(true)) => 1 | .Some(.Some(false)) => 2 | .Some(.None) => 3 | .None => 4\n",
		"binding, one deep": "f: (w: Opt[Res]): i32 = w ? .Some(r) => (r ? .Ok(v) => v | .Err(e) => e + 1) | .None => 0\n",
	} {
		t.Run(name, func(t *testing.T) {
			src := matchLoweringTypes + body + "\nmain: (): i32 = 0\n"
			comp := New().WithSource("nested.oak", src)
			if _, err := comp.WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("WithCodegenChecks().Check = %v, want the program accepted", err)
			}
			if _, err := comp.EmitC().Get(); err != nil {
				t.Fatalf("EmitC = %v, want C", err)
			}
		})
	}
}
