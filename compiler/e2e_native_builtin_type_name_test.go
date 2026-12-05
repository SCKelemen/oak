package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// Where a type is written, a builtin's name is the builtin, whatever the
// program declares under it: with `uint: type = | A: u64 | B: u8` a
// parameter `f: uint` is a uint, and the checker passes it 4000000000.
// The native lane resolved a type name it does not place as a scalar
// through the program's declarations, so `f` was the sum type, sixteen
// bytes in two registers, and the parameter after it was taken one
// register late; the verifier read the same declaration and proved the
// unit (docs/spec/94-assembler.md §9, "A builtin type's name where a
// type is written"). `second: (f: uint, g: u64): u64 = g` called from a
// function of the C backend's returned what x2 held. Here: the builtin
// names the lane does not place, under a record, a sum type and a
// refinement, as a parameter before another, a local's type and a
// result; the caller is the C backend's (a local of a function type),
// and each program has the C build's value.
func TestE2ENativeBuiltinTypeNameIsNotADeclaration(t *testing.T) {
	requireArm64Host(t)
	kinds := []struct{ name, decl string }{
		{"a record", "%s: type = struct { a: u64, b: u64 }\n"},
		{"a sum type", "%s: type =\n  | A: u64\n  | B: u8\n"},
		{"a refinement", "%s: type = u8 where value > 5\n"},
	}
	positions := []struct {
		name, body, call string
		typed            bool // the function has a value of the type: it is left to the C backend
	}{
		{"a parameter", "pub take: (f: N, g: u64): u64 = g\n", "take(LIT, 35 + mark(0))", true},
		{"a local", "pub take: (g: u64): u64 {\n  v: N = LIT\n  g\n}\n", "take(35 + mark(0))", false},
		{"a result", "pub take: (g: u64): N = LIT\npub snd: (g: u64): u64 = g\n", "snd(35 + mark(0)) + (take(1) == LIT ? 0 | 1)", false},
	}
	for _, builtin := range []struct{ name, literal string }{{"int", "-3"}, {"uint", "4000000000"}, {"uptr", "4000"}} {
		for _, kind := range kinds {
			for _, position := range positions {
				t.Run(builtin.name+"/"+kind.name+"/"+position.name, func(t *testing.T) {
					fill := func(text string) string {
						return strings.ReplaceAll(strings.ReplaceAll(text, "N", builtin.name), "LIT", builtin.literal)
					}
					source := fmt.Sprintf(kind.decl, builtin.name) + "seven: (v: u64): u64 = v + 7\n" + fill(position.body) +
						"main: (): i32 {\n  mark: (u64) -> u64 = seven\n  " + fill(position.call) + " == 42 ? 42 | 7\n}\n"
					var msgs []string
					comp := New().WithSource("builtin_name.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
						if d.Source == "native" {
							msgs = append(msgs, d.Message)
						}
					})
					report := func() string { return strings.Join(msgs, "\n") }
					if _, err := comp.SemanticModel().Get(); err != nil {
						t.Fatalf("the native lane must build the program: %v\n%s", err, report())
					}
					if !strings.Contains(report(), "native backend: main left to the C backend") {
						t.Errorf("main is not the C backend's, so nothing crosses the boundary:\n%s", report())
					}
					if position.typed {
						if strings.Contains(report(), "asm unit take:") {
							t.Errorf("take, with a parameter of the builtin type, is a unit of the lane:\n%s", report())
						}
						// The root's declaration stands under a spelling of
						// its own (ast.GivenUpName), so the parameter's type
						// is the program's and the lane says so; a
						// declaration that reaches it under the builtin's
						// spelling is still "a value of the builtin type".
						kept := "take left to the C backend (a value of the builtin type " + builtin.name + ")"
						own := "take left to the C backend (parameter f of type " + builtin.name + ")"
						if !strings.Contains(report(), kept) && !strings.Contains(report(), own) {
							t.Errorf("the report lacks %q and %q:\n%s", kept, own, report())
						}
						if strings.Contains(report(), "0own_") {
							t.Errorf("the report prints an internal spelling:\n%s", report())
						}
					}
					if code, abnormal := runNativeLane(t, "builtin_name", source); abnormal || code != 42 {
						t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
					}
				})
			}
		}
	}
}

// The same for a fixed-width name under a plain alias: `u8: type = u16`
// leaves a parameter `x: u8` a u8. The lane's table of composites held
// the alias under its name, and the lane's check looked the parameter's
// type up there before it took the width: "record parameter x arrives
// in x0, not w0", a build that stopped. No composite is published under
// a builtin's name: the function is a unit of the lane and the program
// has its value.
func TestE2ENativeFixedWidthNameUnderAnAliasIsTheWidth(t *testing.T) {
	requireArm64Host(t)
	for _, c := range []struct{ name, alias string }{{"u8", "u16"}, {"u16", "u8"}, {"u32", "u8"}, {"i64", "u8"}} {
		t.Run(c.name, func(t *testing.T) {
			source := c.name + ": type = " + c.alias + "\npub take: (x: " + c.name + "): Bool = x == 7\nmain: (): i32 = take(7) ? 42 | 7\n"
			var msgs []string
			comp := New().WithSource("alias.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			if !strings.Contains(report(), "asm unit take: proven") {
				t.Errorf("take is not a proven unit of the lane:\n%s", report())
			}
			if code, abnormal := runNativeLane(t, "alias", source); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
			}
		})
	}
}
