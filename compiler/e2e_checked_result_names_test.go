package compiler

import (
	"errors"
	"fmt"
	"strings"
	"testing"
)

// A checked form finds the variants of its value by name
// (docs/spec/20-types.md section 11.1): `Ok` and `Err` in the type the
// program calls Result, `Overflow` in the type it calls Overflow. The C
// backend took the variant of Result that holds the target and the one
// that holds Overflow, and of Overflow the first variant that holds
// nothing, so a program was built by what its variants hold while the
// interpreter read it by position. Each program exits 42 when a value in
// range is `Ok` and one out of range is `Err(Overflow)`.
func TestE2ECheckedResultFoundByName(t *testing.T) {
	// MORE stands for the arms of the variants a Result declares beside
	// Ok and Err.
	const functions = `
// 1 for Ok, 2 for Err(Overflow), 3 for an Err of anything else.
narrowed: (x: u32): u32 = u8_checked_u32(x) ?
  | .Ok(v) => u32(1)
  | .Err(e) => outcome(e)MORE

added: (x: u8): u32 = u8_checked_add(x, u8(1)) ?
  | .Ok(v) => u32(1)
  | .Err(e) => outcome(e)MORE

from_float: (x: f64): u32 = u8_checked_f64(x) ?
  | .Ok(v) => u32(1)
  | .Err(e) => outcome(e)MORE

main: (): i32 {
  in_range: Bool = narrowed(u32(5)) == u32(1) && added(u8(5)) == u32(1) && from_float(5.0) == u32(1)
  out_of_range: Bool = narrowed(u32(300)) == u32(2) && added(u8(255)) == u32(2) && from_float(300.0) == u32(2)
  in_range && out_of_range ? 42 | 1
}
`
	const oneOverflow = "Overflow: type = | Overflow\noutcome: (e: Overflow): u32 = e ? | .Overflow => u32(2)\n"
	for name, declarations := range map[string]string{
		"as the library declares them": "Result[T, E]: type = Ok: T | Err: E\n" + oneOverflow,
		"Err declared first":           "Result[T, E]: type = Err: E | Ok: T\n" + oneOverflow,
		"a third variant first":        "Result[T, E]: type = Pending | Err: E | Ok: T\n" + oneOverflow,
		// The first variant of Overflow that holds nothing is not the one
		// a checked form makes.
		"a variant before Overflow": "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = | Underflow | Overflow\n" +
			"outcome: (e: Overflow): u32 = e ? | .Overflow => u32(2) | .Underflow => u32(3)\n",
		"a variant with a payload before Overflow": "Result[T, E]: type = Err: E | Ok: T\nOverflow: type = Detail: u32 | Overflow\n" +
			"outcome: (e: Overflow): u32 = e ? | .Overflow => u32(2) | .Detail(d) => u32(3)\n",
	} {
		t.Run(name, func(t *testing.T) {
			more := ""
			if strings.Contains(declarations, "Pending") {
				more = "\n  | .Pending => u32(9)"
			}
			if code, abnormal := buildAndRun(t, "checked_names", declarations+strings.ReplaceAll(functions, "MORE", more)); abnormal || code != 42 {
				t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
		})
	}
}

// A checked form whose Result or Overflow lacks one of the names is
// refused by the checker, for every command, where the form stands
// (OAK-T1107). `oak vet` accepted each of these: the first two were built
// by what the variants hold, and the last, which declares neither type and
// discards the value, stopped in the C compiler on the emitter's marker.
func TestCheckedResultWithoutItsNamesIsRefused(t *testing.T) {
	for name, c := range map[string]struct {
		source       string
		line, column int
		lacks        string
	}{
		"other names": {"Overflow: type = | Overflow\nResult[T, E]: type = Bad: E | Good: T\nf: (x: u32): u32 = u8_checked_u32(x) ? .Good(v) => u32(1) | .Bad(e) => u32(2)\nmain: (): i32 = i32_bits_u32(f(u32(5)))\n",
			3, 34, "has no variant Ok: it declares Bad and Good"},
		"Overflow of other names": {"Overflow: type = Detail: u32 | Plain\nResult[T, E]: type = Ok: T | Err: E\nf: (x: u8): u32 = u8_checked_add(x, u8(1)) ? .Ok(v) => u32(1) | .Err(e) => u32(2)\nmain: (): i32 = i32_bits_u32(f(u8(5)))\n",
			3, 33, "has no variant Overflow: it declares Detail and Plain"},
		"neither type, the value discarded": {"main: (): i32 {\n  _ = u8_checked_u32(u32(5))\n  0\n}\n",
			2, 21, "this program declares no sum type Result"},
	} {
		t.Run(name, func(t *testing.T) {
			for lane, stage := range map[string]func(Compilation) error{
				"a check that generates no code": func(comp Compilation) error { _, err := comp.Check().Get(); return err },
				"emitted C":                      func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
			} {
				err := stage(New().WithSource("checked.oak", c.source))
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) {
					t.Fatalf("%s: want a diagnostic rejection, got %v", lane, err)
				}
				if rejected.Phase != "typecheck" {
					t.Errorf("%s: the phase is %q, want typecheck: the refusal is the language's, and no lane's", lane, rejected.Phase)
				}
				found := false
				for _, d := range rejected.Diagnostics {
					if string(d.Code) != "OAK-T1107" {
						continue
					}
					found = true
					if !strings.Contains(d.Message, c.lacks) {
						t.Errorf("%s: OAK-T1107 says %q, want it to say %q", lane, d.Message, c.lacks)
					}
					if d.Range.Start.Line+1 != c.line || d.Range.Start.Character+1 != c.column {
						t.Errorf("%s: OAK-T1107 at %d:%d, want the checked call at %d:%d", lane, d.Range.Start.Line+1, d.Range.Start.Character+1, c.line, c.column)
					}
				}
				if !found {
					t.Errorf("%s: no OAK-T1107 among:\n%v", lane, err)
				}
			}
		})
	}
}

// In a program of packages a checked form gives the Result and the
// Overflow of the root package or of the library, wherever it stands: the
// checker has one scope, in which a member of another package has an
// internal name. Which type a form should give in a package that declares
// a Result of its own is not settled (docs/spec/20-types.md section 11.1),
// so the form means what it meant, and its refusal says which type it
// looked for and that the package's own is not it.
func TestCheckedFormInAPackageGivesTheProgramsResult(t *testing.T) {
	const main = "package main\nimport(\"example.com/checked/geo\")\n%s" +
		"main: (): i32 {\n  i32_bits_u32(geo.f(u32(5)) * u32(10) + geo.f(u32(300)))\n}\n"
	const form = "pub f: (x: u32): u32 = u8_checked_u32(x) ? .Ok(v) => u32(1) | .Err(e) => u32(2)\n"
	// The root declares the two types, Err first; the package declares
	// none and its form is made of the root's, by name.
	root := writeModule(t, map[string]string{
		"oak.mod":     "module example.com/checked\noak 0.1.0\n",
		"geo/geo.oak": "package geo\n" + form,
		"main.oak":    fmt.Sprintf(main, "Result[T, E]: type = Err: E | Ok: T\nOverflow: type = | Overflow\n"),
	})
	if _, code, abnormal := buildAndRunFrom(t, "checked_root", New().WithPackageDir(root)); abnormal || code != 12 {
		t.Fatalf("the root's Result: exit = (%d, abnormal=%v), want 12", code, abnormal)
	}
	// The package declares the two types and the program has no others.
	own := writeModule(t, map[string]string{
		"oak.mod":     "module example.com/checked\noak 0.1.0\n",
		"geo/geo.oak": "package geo\nResult[T, E]: type = Err: E | Ok: T\nOverflow: type = | Overflow\n" + form,
		"main.oak":    fmt.Sprintf(main, ""),
	})
	for lane, stage := range map[string]func(Compilation) error{
		"a check that generates no code": func(comp Compilation) error { _, err := comp.Check().Get(); return err },
		"emitted C":                      func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
	} {
		err := stage(New().WithPackageDir(own))
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			t.Fatalf("%s: want a diagnostic rejection, got %v", lane, err)
		}
		found := false
		for _, d := range rejected.Diagnostics {
			if string(d.Code) != "OAK-T1107" {
				continue
			}
			found = true
			if !strings.Contains(d.Message, "neither the root package nor the library declares a sum type Result") {
				t.Errorf("%s: OAK-T1107 says %q, want it to name where the form looked", lane, d.Message)
			}
			noted := false
			for _, advice := range d.Advice {
				noted = noted || strings.Contains(advice.Message, "has a type Result and a type Overflow of its own")
			}
			if !noted {
				t.Errorf("%s: OAK-T1107 does not say that the package's own types are not the ones:\n%v", lane, err)
			}
			if d.Range.Start.Line+1 != 4 || d.Range.Start.Character+1 != 38 {
				t.Errorf("%s: OAK-T1107 at %d:%d, want the checked call at 4:38", lane, d.Range.Start.Line+1, d.Range.Start.Character+1)
			}
		}
		if !found {
			t.Errorf("%s: no OAK-T1107 among:\n%v", lane, err)
		}
	}
}

// A type declared as its own name, `Overflow: type = Overflow`, is one
// variant that holds a value of the type. The checker lets the spelling
// through, a check that generates no code keeps the program, and the C
// backend wrote the declaration as a typedef of the type to itself, which
// the C compiler refused after `oak vet` had accepted the program. A
// compilation held to the code generator refuses the declaration with the
// other types it cannot lay out (OAK-T0902, docs/spec/90-backend.md
// section 5), and what the form is stays unsettled.
func TestSelfAliasIsRefusedWhereCodeIsGenerated(t *testing.T) {
	const source = "Overflow: type = Overflow\nResult[T, E]: type = Ok: T | Err: E\n" +
		"f: (x: u32): u32 = u8_checked_u32(x) ? .Ok(v) => u32(1) | .Err(e) => u32(2)\n" +
		"main: (): i32 = i32_bits_u32(f(u32(5)) * u32(10) + f(u32(300)))\n"
	// A check that generates no code keeps the program, and the
	// interpreter runs it.
	if _, err := New().WithSource("self.oak", source).Check().Get(); err != nil {
		t.Fatalf("a check that generates no code refuses the program: %v", err)
	}
	if got := interpretChecked(t, source); got != 12 {
		t.Errorf("the interpreter's main() = %d, want 12", got)
	}
	for lane, stage := range map[string]func(Compilation) error{
		"a check held to the code generator": func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err },
		"emitted C":                          func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
	} {
		err := stage(New().WithSource("self.oak", source))
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			t.Fatalf("%s: want a diagnostic rejection, got %v", lane, err)
		}
		if rejected.Phase != "layout" {
			t.Errorf("%s: the phase is %q, want layout: the checker keeps the program, and no compiled lane lays the type out", lane, rejected.Phase)
		}
		if len(rejected.Diagnostics) != 1 {
			t.Fatalf("%s: want the one refusal, got:\n%v", lane, err)
		}
		d := rejected.Diagnostics[0]
		if string(d.Code) != "OAK-T0902" || !strings.Contains(d.Message, "type Overflow is declared as itself") {
			t.Errorf("%s: got %s %q", lane, d.Code, d.Message)
		}
		if d.Range.Start.Line != 0 || d.Range.Start.Character != 0 {
			t.Errorf("%s: the refusal is at %d:%d, want the declaration's name at 1:1", lane, d.Range.Start.Line+1, d.Range.Start.Character+1)
		}
	}
	// The type with the one value, written with its bar, builds.
	if code, abnormal := buildAndRun(t, "unit_sum", strings.Replace(source, "Overflow: type = Overflow", "Overflow: type = | Overflow", 1)); abnormal || code != 12 {
		t.Fatalf("with the bar: exit = (%d, abnormal=%v), want 12", code, abnormal)
	}
	// In a package that is not the root the declaration has an internal
	// name, and it is the same declaration: refused where code is
	// generated, with the help spelled as the file writes the type.
	module := writeModule(t, map[string]string{
		"oak.mod":     "module example.com/self\noak 0.1.0\n",
		"geo/geo.oak": "package geo\nMarker: type = Marker\npub seven: (): u32 = u32(7)\n",
		"main.oak":    "package main\nimport(\"example.com/self/geo\")\nmain: (): i32 = i32_bits_u32(geo.seven())\n",
	})
	if _, err := New().WithPackageDir(module).Check().Get(); err != nil {
		t.Fatalf("in a package: a check that generates no code refuses the program: %v", err)
	}
	_, err := New().WithPackageDir(module).EmitC().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "layout" || len(rejected.Diagnostics) != 1 || string(rejected.Diagnostics[0].Code) != "OAK-T0902" {
		t.Fatalf("in a package: want the one refusal of the layout phase, got %v", err)
	}
	helped := false
	for _, advice := range rejected.Diagnostics[0].Advice {
		helped = helped || strings.Contains(advice.Message, "`Marker: type = | Marker`")
	}
	if !helped {
		t.Errorf("in a package: the help does not spell the type as its file writes it:\n%v", err)
	}
}
