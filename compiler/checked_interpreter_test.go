package compiler

import "testing"

// Every helper of this package that interprets a checked program installs
// the checker's types (object.Environment.SetCheckedTypes), so a shorthand
// constructor is a value of the sum type the checker resolved it to
// (docs/spec/30-adts-patterns.md section 2), whatever the other sum types
// name their variants. With the arithmetic widths alone the interpreter has
// only the variant's name to go by and refuses one that two sum types have
// (`cannot infer unique type for variant`). A program that imports the
// standard library meets such names as a matter of course: several of the
// prelude's error types have a `DestinationTooSmall`, and the rings
// package's `IntrusivePop.Empty` sits beside the prelude's
// `CollectionError.Empty`.
//
// Here Tray and Slot share `Empty`, and Slot shares `Some` with Opt at
// three instantiations: `Opt[u8]`, and `Opt[[2]u8]` and `Opt[Opt[[2]u8]]`,
// whose argument has no name and is identified by its spelling
// (typechecker/structural_atoms.go). Each constructor must be built as the
// checker typed it for main to return 42, through every helper.
func TestHelpersInterpretWithTheCheckedTypes(t *testing.T) {
	const program = `
Opt[T]: type = Some: T | None
Tray: type = Empty | Loaded
Slot: type = Empty | Taken | Some

named: (ok: Bool): Opt[u8] = ok ? .Some(u8(28)) | .None
unnamed: (x: u8): Opt[[2]u8] = .Some([2]u8{ x, x })
nested: (x: u8): Opt[Opt[[2]u8]] = .Some(.Some([2]u8{ x, x }))
tray: (): Tray = .Empty
slot: (): Slot = .Empty
taken: (): Slot = .Some

main: (): i32 {
  t: Tray = tray()
  s: Slot = slot()
  a: i32 = t == .Empty ? 1 | 0
  b: i32 = s == .Empty ? 1 | 0
  c: i32 = taken() == .Some ? 1 | 0
  d: i32 = unnamed(u8(10)) ? | .Some(items) => i32(items[1]) | .None => 0
  e: i32 = nested(u8(1)) ? | .Some(inner) => (inner ? | .Some(items) => i32(items[0]) | .None => 0) | .None => 0
  named(true) ? | .Some(v) => i32(v) + a + b + c + d + e | .None => 0
}
`
	const packaged = "package main\n" + program
	module := func(t *testing.T) string {
		return writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": packaged})
	}
	helpers := []struct {
		name string
		main func(t *testing.T) int64
	}{
		{"interpretChecked", func(t *testing.T) int64 { return interpretChecked(t, program) }},
		{"interpretCompilation", func(t *testing.T) int64 {
			return interpretCompilation(t, New().WithSource("variants.oak", program))
		}},
		{"interpretModule", func(t *testing.T) int64 { return interpretModule(t, module(t)) }},
		{"interpretScopedMain", func(t *testing.T) int64 {
			return interpretScopedMain(t, New().WithPackageDir(module(t)))
		}},
		{"interpretRings", func(t *testing.T) int64 {
			outcome := interpretRings(t, packaged)
			if outcome.trapped {
				t.Fatalf("interpreter error in main(): %s", outcome.message)
			}
			return outcome.value
		}},
		{"aliasInterpret", func(t *testing.T) int64 {
			value, err := aliasInterpret(t, program)
			if err != nil {
				t.Fatal(err)
			}
			return value
		}},
	}
	for _, helper := range helpers {
		t.Run(helper.name, func(t *testing.T) {
			if got := helper.main(t); got != 42 {
				t.Fatalf("main() = %d, want 42", got)
			}
		})
	}
}
