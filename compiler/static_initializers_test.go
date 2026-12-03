package compiler

import (
	"errors"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// A top-level binding is static storage, and the compiled lanes run no
// initializer before `main`: an initializer that is no compile-time
// constant has nothing they can emit (docs/spec/60-effects-allocation.md
// section 10a). The checker said so with a warning, which `oak vet` printed
// beside an exit status of 0, and the code generator refused the program
// when it came to the declaration: `oak vet` accepted what `oak build`,
// `oak build --native` and `oak run` refused, and the build's refusal
// named a member of a package by its internal name, at a line of no file
// (`global main_sgeo__next`, `5:7`).
//
// A compilation held to what the code generator lowers refuses the
// initializer where the checker judges it: one diagnostic, at the
// declaration, in its file, with the binding named as the program wrote
// it, in the `values` phase (docs/spec/90-backend.md section 5b). So `oak
// vet` and every build print the same lines. A check that generates no
// code keeps the warning, and a session and `oak prove` run the
// initializer when they load the program, where it can be run.
func TestAnInitializerThatIsNoConstantIsRefusedWhereCodeIsGenerated(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		// line and column are the place of the binding, global its name as
		// the program wrote it, and because the reason the diagnostic gives.
		line, column    int
		global, because string
		// runs is what `main` gives where the initializer is run at load,
		// or -1 where no lane can run it in the order the file has.
		runs int64
	}{
		{"a binding that reads a later one", "a: u32 = b + u32(1)\nb: u32 = 41\nmain: (): i32 = i32_bits_u32(a)\n", 1, 1, "a",
			"the initializer reads b, which is declared after it", -1},
		{"a record that reads a later binding", "P: type = struct { x: u32 }\np: P = P { x: late }\nlate: u32 = 42\nmain: (): i32 = i32_bits_u32(p.x)\n", 2, 1, "p",
			"the initializer reads late, which is declared after it", -1},
		{"a binding that reads itself", "a: u32 = a + u32(1)\nmain: (): i32 = i32_bits_u32(a)\n", 1, 1, "a",
			"the initializer reads a, the binding it initializes", -1},
		{"a call of a function", "one: (): u32 = 41\na: u32 = one() + u32(1)\nmain: (): i32 = i32_bits_u32(a)\n", 2, 1, "a",
			"the initializer calls one", 42},
		{"a call of an intrinsic", "r: f64 = sqrt(4.0)\nmain: (): i32 = r == 2.0 ? 42 | 1\n", 1, 1, "r",
			"the initializer calls sqrt", 42},
		{"a function value", "inc: (x: u32): u32 = x + u32(1)\ng: (u32) -> u32 = inc\nmain: (): i32 = i32_bits_u32(g(u32(41)))\n", 2, 1, "g",
			"the initializer reads inc, which is not a constant binding declared before it", 42},
		{"a read of a measured constant", "TILE: u32 (measured: 16, 1024) = 41\nb: u32 = TILE + u32(1)\nmain: (): i32 = i32_bits_u32(b)\n", 2, 1, "b",
			"the initializer reads the measured constant TILE", 42},
		{"a variant of a sum type", "Arm: type = Big | Little\narm64: Arm = Arm.Big\nmain: (): i32 = arm64 ? .Big => 42 | .Little => 1\n", 2, 1, "arm64",
			"the initializer is a variant of a sum type", 42},
		{"a variant by its label", "Arm: type = Big | Little\nmode: Arm = .Big\nmain: (): i32 = mode ? .Big => 42 | .Little => 1\n", 2, 1, "mode",
			"the initializer is a variant of a sum type", 42},
		{"a variant with a payload", "Opt: type = None | Some: u32\no: Opt = Opt.Some(u32(42))\nmain: (): i32 = o ? .Some(v) => i32_bits_u32(v) | .None => 1\n", 2, 1, "o",
			"the initializer is a variant of a sum type", 42},
		// An operator the program binds to a function is a call of the
		// function (docs/spec/10-syntax.md section 14). The initializer
		// reads as arithmetic over constants, so the checker took it for
		// one and said nothing, and the code generator, which is handed
		// the call, refused it.
		{"an operator the program binds", "Vec: type = struct { x: u32, y: u32 }\noperator(+) add: (a: Vec, b: Vec): Vec = Vec { x: a.x + b.x, y: a.y + b.y }\nc: Vec = Vec { x: 40, y: 0 } + Vec { x: 2, y: 0 }\nmain: (): i32 = i32_bits_u32(c.x)\n", 3, 1, "c",
			"the initializer applies +, which the program binds to the function add", 42},
		{"an operator the program binds, over constants declared earlier", "Vec: type = struct { x: u32, y: u32 }\noperator(+) add: (a: Vec, b: Vec): Vec = Vec { x: a.x + b.x, y: a.y + b.y }\np: Vec = Vec { x: 40, y: 0 }\nq: Vec = Vec { x: 2, y: 0 }\nc: Vec = p + q\nmain: (): i32 = i32_bits_u32(c.x)\n", 5, 1, "c",
			"the initializer applies +, which the program binds to the function add", 42},
		{"a comparison the program binds", "Vec: type = struct { x: u32, y: u32 }\noperator(==) same: (a: Vec, b: Vec): Bool = a.x == b.x && a.y == b.y\neq: Bool = Vec { x: 1, y: 2 } == Vec { x: 1, y: 2 }\nmain: (): i32 = eq ? 42 | 1\n", 3, 1, "eq",
			"the initializer applies ==, which the program binds to the function same", 42},
		{"a record that holds a variant", "Arm: type = Big | Little\nCfg: type = struct { arm: Arm, n: u32 }\ncfg: Cfg = Cfg { arm: Arm.Big, n: 42 }\nmain: (): i32 = cfg.arm ? .Big => i32_bits_u32(cfg.n) | .Little => 1\n", 3, 1, "cfg",
			"the initializer is a variant of a sum type", 42},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("static.oak", tc.source) }
			var said string
			for _, lane := range []struct {
				name  string
				check func() error
			}{
				{"a check for vet", func() error { _, err := comp().WithCodegenChecks().Check().Get(); return err }},
				{"a build", func() error { _, err := comp().EmitC().Get(); return err }},
				{"a native build", func() error {
					_, err := comp().WithNativeBodies().EmitNative(HostObjectFormat()).Get()
					return err
				}},
			} {
				err := lane.check()
				var refusal *DiagnosticError
				if err == nil || !errors.As(err, &refusal) {
					t.Errorf("%s: want the initializer refused with a diagnostic, got %v", lane.name, err)
					continue
				}
				if refusal.Phase != valueTypesPhase || len(refusal.Diagnostics) != 1 {
					t.Errorf("%s: phase %q and %d diagnostics, want one of the %s phase:\n%v", lane.name, refusal.Phase, len(refusal.Diagnostics), valueTypesPhase, err)
					continue
				}
				d := refusal.Diagnostics[0]
				if d.Code != typechecker.CodeGlobalInitializerNotConstant || d.Severity != diagnostic.SeverityError {
					t.Errorf("%s: %s of severity %s, want an error %s", lane.name, d.Code, d.Severity, typechecker.CodeGlobalInitializerNotConstant)
				}
				if line, column := int(d.Range.Start.Line)+1, int(d.Range.Start.Character)+1; line != tc.line || column != tc.column {
					t.Errorf("%s: at %d:%d, want the binding's place, %d:%d", lane.name, line, column, tc.line, tc.column)
				}
				text := err.Error()
				for _, want := range []string{"global " + tc.global + " has an initializer that is not a compile-time constant", tc.because, "docs/spec/60-effects-allocation.md section 10a"} {
					if !strings.Contains(text, want) {
						t.Errorf("%s: the refusal lacks %q:\n%s", lane.name, want, text)
					}
				}
				if said == "" {
					said = text
				} else if text != said {
					t.Errorf("%s says\n%s\nand a check for vet says\n%s", lane.name, text, said)
				}
			}
			// A check that generates no code records the initializer as an
			// assumption, and the interpreter runs it at load.
			model, err := comp().Check().Get()
			if err != nil {
				t.Fatalf("a check that generates no code refuses the program: %v", err)
			}
			recorded := 0
			for _, d := range model.Diagnostics {
				if d.Code == typechecker.CodeGlobalInitializerNotConstant {
					recorded++
					if d.Severity != diagnostic.SeverityWarning {
						t.Errorf("a check that generates no code reports %s with severity %s, want a warning", d.Code, d.Severity)
					}
				}
			}
			if recorded != 1 {
				t.Errorf("a check that generates no code records %d assumptions %s, want 1", recorded, typechecker.CodeGlobalInitializerNotConstant)
			}
			if tc.runs >= 0 {
				if got := interpretCheckedCompilation(t, comp()); got != tc.runs {
					t.Errorf("the interpreter gives %d, want %d", got, tc.runs)
				}
			}
		})
	}
}

// The refusal is asked for when every other gate has passed, which is when
// the code generator made it: a program with another error is told that
// error first, by `oak vet` as by a build, as it was.
func TestAnotherErrorIsToldBeforeTheInitializer(t *testing.T) {
	for _, tc := range []struct{ name, source, phase, code string }{
		{"a type error", "one: (): u32 = 41\na: u32 = one()\nmain: (): i32 = a\n", "typecheck", "OAK-T1101"},
		{"a borrow error", "buf: [16]u8\nparent: [*]u8 = span(&buf)\nchild: [*]u8 = parent[0:8]\nvalue: u8 = parent[0]\nmain: (): i32 = 0\n", "borrowcheck", "OAK-B0107"},
		{"a failed clause", "one: (): u32 effects { Os.Syscall } = 41\na: u32 = one()\nquiet: (): u32 forbids { Os.Syscall } = one()\nmain: (): i32 = i32_bits_u32(a + quiet())\n", "effects", "OAK-E0101"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for lane, check := range map[string]func(Compilation) error{
				"a check for vet": func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err },
				"a build":         func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
			} {
				err := check(New().WithSource("first.oak", tc.source))
				var refusal *DiagnosticError
				if err == nil || !errors.As(err, &refusal) {
					t.Errorf("%s: want a diagnostic, got %v", lane, err)
					continue
				}
				if refusal.Phase != tc.phase || !strings.Contains(err.Error(), tc.code) || strings.Contains(err.Error(), "error["+typechecker.CodeGlobalInitializerNotConstant+"]") {
					t.Errorf("%s: want %s of the %s phase and no refusal of the initializer yet, got\n%v", lane, tc.code, tc.phase, err)
				}
			}
		})
	}
}

// A binding the checker takes out of the constants is none for the
// initializers after it, as it is none for the code generator: one that
// reads the binding an operator computes is refused with it.
func TestABindingAnOperatorComputesIsNoConstantForLaterOnes(t *testing.T) {
	const source = "Vec: type = struct { x: u32, y: u32 }\noperator(+) add: (a: Vec, b: Vec): Vec = Vec { x: a.x + b.x, y: a.y + b.y }\nc: Vec = Vec { x: 40, y: 0 } + Vec { x: 2, y: 0 }\nd: Vec = c\nmain: (): i32 = i32_bits_u32(d.x)\n"
	for lane, check := range map[string]func(Compilation) error{
		"a check for vet": func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err },
		"a build":         func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
	} {
		err := check(New().WithSource("later.oak", source))
		var refusal *DiagnosticError
		if err == nil || !errors.As(err, &refusal) || refusal.Phase != valueTypesPhase || len(refusal.Diagnostics) != 2 {
			t.Errorf("%s: want the two bindings refused in the %s phase, got %v", lane, valueTypesPhase, err)
			continue
		}
		for _, want := range []string{
			"3:1: global c has an initializer that is not a compile-time constant",
			"the initializer applies +, which the program binds to the function add",
			"4:1: global d has an initializer that is not a compile-time constant",
			"the initializer reads c, which is not a constant binding declared before it",
		} {
			if !strings.Contains(err.Error(), want) {
				t.Errorf("%s: the refusal lacks %q:\n%v", lane, want, err)
			}
		}
	}
	if got := interpretCheckedCompilation(t, New().WithSource("later.oak", source)); got != 42 {
		t.Errorf("the interpreter gives %d, want 42", got)
	}
}

// A binding of the package without a written type is declared by the
// lowering with the annotation that spells its checked type, and `int`,
// the type of an integer literal that no context gives a width, has no
// spelling for a compiled lane (docs/spec/90-backend.md section 6a). The C
// backend refused such a binding when it came to it (`global k needs a
// type annotation for static storage`, OAK-T0501), and the checker said
// nothing: `oak vet` accepted `k := 42`, with no warning, and `oak build`,
// `oak build --native` and `oak run` refused it.
//
// A compilation held to what the code generator lowers refuses the binding
// at its last gate, with the lowering's own judgment
// (typechecker.StaticBindingsWithoutAType), so `oak vet` and every build
// print the same lines. A check that generates no code says nothing, as
// before, and the interpreter runs the program.
func TestAPackageBindingWithoutATypeIsRefusedWhereCodeIsGenerated(t *testing.T) {
	for _, tc := range []struct{ name, source string }{
		{"an integer literal", "k := 42\nmain: (): i32 = k == 42 ? 42 | 1\n"},
		{"arithmetic over integer literals", "k := 40 + 2\nmain: (): i32 = k == 42 ? 42 | 1\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("untyped.oak", tc.source) }
			var said string
			for _, lane := range []struct {
				name  string
				check func() error
			}{
				{"a check for vet", func() error { _, err := comp().WithCodegenChecks().Check().Get(); return err }},
				{"a build", func() error { _, err := comp().EmitC().Get(); return err }},
				{"a native build", func() error {
					_, err := comp().WithNativeBodies().EmitNative(HostObjectFormat()).Get()
					return err
				}},
			} {
				err := lane.check()
				var refusal *DiagnosticError
				if err == nil || !errors.As(err, &refusal) || refusal.Phase != valueTypesPhase || len(refusal.Diagnostics) != 1 {
					t.Errorf("%s: want one diagnostic of the %s phase, got %v", lane.name, valueTypesPhase, err)
					continue
				}
				d := refusal.Diagnostics[0]
				if d.Code != typechecker.CodeGlobalInitializerNotConstant || d.Severity != diagnostic.SeverityError {
					t.Errorf("%s: %s of severity %s, want an error %s", lane.name, d.Code, d.Severity, typechecker.CodeGlobalInitializerNotConstant)
				}
				text := err.Error()
				for _, want := range []string{"1:1: global k needs a type annotation for static storage", "the type of k is int", "docs/spec/90-backend.md section 6a"} {
					if !strings.Contains(text, want) {
						t.Errorf("%s: the refusal lacks %q:\n%s", lane.name, want, text)
					}
				}
				if said == "" {
					said = text
				} else if text != said {
					t.Errorf("%s says\n%s\nand a check for vet says\n%s", lane.name, text, said)
				}
			}
			model, err := comp().Check().Get()
			if err != nil {
				t.Fatalf("a check that generates no code refuses the program: %v", err)
			}
			for _, d := range model.Diagnostics {
				if d.Code == typechecker.CodeGlobalInitializerNotConstant {
					t.Errorf("a check that generates no code reports %s: %s", d.Code, d.Title)
				}
			}
			if got := interpretCheckedCompilation(t, comp()); got != 42 {
				t.Errorf("the interpreter gives %d, want 42", got)
			}
		})
	}
}

// A binding of the package without a written type whose checked type has a
// spelling is declared with it, and builds: a fixed-width scalar, a Bool,
// a string, a record, an array of scalars, and a list of integer literals,
// whose elements the lowering gives a type.
func TestAPackageBindingWhoseTypeHasASpellingStillBuilds(t *testing.T) {
	for _, tc := range []struct{ name, source string }{
		{"a fixed-width scalar", "k := u32(42)\nmain: (): i32 = i32_bits_u32(k)\n"},
		{"a comparison of integer literals", "b := 1 < 2\nmain: (): i32 = b ? 42 | 1\n"},
		{"a string", "g := \"hello\"\nmain: (): i32 = len(g) == u32(5) ? 42 | 1\n"},
		{"a record", "P: type = struct { x: u32, y: u32 }\np := P { x: 42, y: 1 }\nmain: (): i32 = i32_bits_u32(p.x)\n"},
		{"an array of scalars", "t := [u32(40), u32(2)]\nmain: (): i32 = i32_bits_u32(t[0] + t[1])\n"},
		{"a list of integer literals", "t := [40, 2]\nmain: (): i32 = t[0] + t[1] == 42 ? 42 | 1\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("spelled.oak", tc.source) }
			if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("a check for vet: %v", err)
			}
			checkOnEveryLane(t, "spelled_binding", comp, 42, false)
		})
	}
}

// The refusal names a member of a package as the program wrote it, in the
// file that declares it: the code generator said `global main_sgeo__next`
// at `5:7` (docs/spec/15-diagnostics.md sections 4 and 10).
func TestARefusedInitializerOfAPackageIsNamedAsWritten(t *testing.T) {
	root := writeModule(t, map[string]string{"main.oak": "import(\"cmp\")\n\nmodule geo {\n  pub bump: (x: u32): u32 = x + u32(1)\n  pub next: u32 = bump(u32(41))\n}\n\nmain: (): i32 = cmp.is_equal(.Equal) ? i32_bits_u32(geo.next) | 1\n"})
	file := filepath.Join(root, "main.oak")
	for lane, check := range map[string]func() error{
		"a check for vet": func() error { _, err := New().WithPackageDir(root).WithCodegenChecks().Check().Get(); return err },
		"a build":         func() error { _, err := New().WithPackageDir(root).EmitC().Get(); return err },
	} {
		err := check()
		if err == nil {
			t.Errorf("%s: the program is accepted", lane)
			continue
		}
		text := err.Error()
		if !strings.Contains(text, "error["+typechecker.CodeGlobalInitializerNotConstant+"]: "+file+":5:7: global ") || !strings.Contains(text, "/geo.next has an initializer that is not a compile-time constant") {
			t.Errorf("%s: want the binding named geo.next of its package, at %s:5:7, got\n%s", lane, file, text)
		}
		if strings.Contains(text, "__") {
			t.Errorf("%s: the refusal holds an internal name:\n%s", lane, text)
		}
	}
}

// What the checker takes for a constant, the code generator may still fail
// to evaluate: a division by a constant that is zero. That refusal is the
// generator's, and it names the binding it stopped at as the program wrote
// it, in its file: it said `global initializer (u32(7) / main_sgeo__zero)
// does not fold`, at no place.
func TestAnInitializerThatDoesNotFoldIsPlaced(t *testing.T) {
	_, err := New().WithSource("fold.oak", "zero: u32 = 0\nq: u32 = u32(7) / zero\nmain: (): i32 = i32_bits_u32(q)\n").EmitC().Get()
	if err == nil || !strings.Contains(err.Error(), "error["+typechecker.CodeGlobalInitializerNotConstant+"]: 2:1: global initializer (u32(7) / zero) does not fold: division by zero") {
		t.Errorf("a file given alone: want the refusal at 2:1, got %v", err)
	}
	root := writeModule(t, map[string]string{"main.oak": "import(\"cmp\")\n\nmodule geo {\n  pub zero: u32 = 0\n  pub q: u32 = u32(7) / zero\n}\n\nmain: (): i32 = cmp.is_equal(.Equal) ? i32_bits_u32(geo.q) | 1\n"})
	_, err = New().WithPackageDir(root).EmitC().Get()
	if err == nil {
		t.Fatal("a package: the program is built")
	}
	text := err.Error()
	if !strings.Contains(text, filepath.Join(root, "main.oak")+":5:7: global initializer (u32(7) / ") || !strings.Contains(text, "/geo.zero) does not fold: division by zero") || strings.Contains(text, "__") {
		t.Errorf("a package: want the refusal in the file, at 5:7, naming geo.zero as written, got\n%s", text)
	}
}

// The constant forms build, and give the value the source gives: a read of
// a constant binding declared earlier among them.
func TestAConstantInitializerStillBuilds(t *testing.T) {
	const source = `b: u32 = 41
a: u32 = b + u32(1)
P: type = struct { x: u32, y: u32 }
p: P = P { x: a, y: 0 }
t: [2]u32 = [a, b]

main: (): i32 = i32_bits_u32(p.x + t[0] - a)
`
	comp := func() Compilation { return New().WithSource("constant.oak", source) }
	if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
		t.Fatalf("a check for vet: %v", err)
	}
	checkOnEveryLane(t, "constant_initializers", comp, 42, false)
}
