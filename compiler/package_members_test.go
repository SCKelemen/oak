package compiler

import (
	"errors"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/packagemembers"
	"github.com/SCKelemen/oak/modules"
)

// What a protocol and a `literals` declaration project are members of the
// package that declares them (library request D89).
//
// The chapters say so: the declaration projects "in the declaring
// package", and "`pub` on the declaration exports every projection"
// (docs/spec/112-protocols.md section 2, docs/spec/113-literals.md
// section 2). The lowerings ran after the module pass and named what they
// projected by the declaration's source name, so the projections of
// every package stood in the one flat program: an importer wrote a
// package's projection with no qualifier, with `pub` or without, and was
// accepted; `pub` exported nothing that the import's alias, a selective
// import or an open import could reach (OAK-M0105, "package … has no
// member …"); two packages could not each declare a protocol of one name
// (OAK-M0301, and OAK-T1003 for a literals declaration); and a package
// wrote what the root projects, which no package may of a member of the
// root (docs/spec/83-modules.md section 7).
//
// The tests here hold the modules of internal/packagemembers: a function,
// a binding and a type, which were members, and a projected function and
// type of a protocol and of a literals declaration, each used every way a
// name of another package can be written.

// TestAProjectionIsAMemberOfItsPackage holds every module of the table to
// the rule of a member: a name of a package is used inside it; by an
// importer through the alias, or with no qualifier through a selective
// or an open import, and then only where the declaration is `pub`; one
// name may be declared in two packages; and no package writes what the
// root declares. An accepted module gives 42, and a projection is told
// what the measure is told, with the same code.
func TestAProjectionIsAMemberOfItsPackage(t *testing.T) {
	// codes is what each way is refused with, by the first error: the
	// measure's, which the projections now share.
	measure := map[string]string{}
	rows := map[string]map[string]string{}
	for _, m := range packagemembers.Modules() {
		m := m
		t.Run(m.Name, func(t *testing.T) {
			root := writeModule(t, m.Files)
			model, err := New().WithPackageDir(root).WithCodegenChecks().Check().Get()
			var all []*diagnostic.Diagnostic
			var refusal *DiagnosticError
			switch {
			case err == nil:
				all = model.Diagnostics
			case errors.As(err, &refusal):
				all = refusal.Diagnostics
			default:
				t.Fatalf("oak vet stopped without a diagnostic: %v", err)
			}
			var errs []*diagnostic.Diagnostic
			for _, d := range all {
				if d.Severity == diagnostic.SeverityError {
					errs = append(errs, d)
				}
			}
			if m.Accepted != (len(errs) == 0) {
				t.Fatalf("the rule accepts the module: %v; oak vet says %v", m.Accepted, saidBy(errs))
			}
			if !m.Accepted {
				key := m.Way + " " + m.Placement
				if m.Way != packagemembers.RootsOwn {
					key += " pub:" + map[bool]string{true: "yes", false: "no"}[m.Pub]
				}
				if rows[key] == nil {
					rows[key] = map[string]string{}
				}
				rows[key][m.Thing] = errs[0].Code
				if m.Member && strings.HasPrefix(m.Thing, "function") {
					measure[key] = errs[0].Code
				}
				return
			}
			if got := interpretCheckedCompilation(t, New().WithPackageDir(root)); got != int64(m.Value) {
				t.Errorf("main gives %d, want %d", got, m.Value)
			}
		})
	}
	// A projected function is refused with the code a function is.
	for key, want := range measure {
		for _, thing := range []string{"protocol-function", "literals-function"} {
			if got := rows[key][thing]; got != want {
				t.Errorf("%s: a function is refused with %s and the %s with %q", key, want, thing, got)
			}
		}
	}
	if len(measure) == 0 {
		t.Error("no refused row of the measure")
	}
}

// TestAProtocolsProjectionIsNamedInOnePlace holds the functions that say
// where a projection stands: for a protocol of the root the spelling the
// source writes, and for one of a package the package's internal name
// for it; and the prefix of a package's second names, which a reader
// that makes a name from the declaration's gets.
func TestAProtocolsProjectionIsNamedInOnePlace(t *testing.T) {
	root := &ast.ProtocolDeclaration{Name: &ast.Identifier{Value: "VirtualIrq"}}
	if got := ProtocolProjection(root, "State"); got != "VirtualIrqState" {
		t.Errorf("the root's state type is %q", got)
	}
	if got := ProtocolProjection(root, "_legal"); got != "virtual_irq_legal" {
		t.Errorf("the root's legality function is %q", got)
	}
	if got := ProtocolPrefix(root.Name.Value) + "_legal"; got != "virtual_irq_legal" {
		t.Errorf("the root's prefix gives %q", got)
	}
	const path = "example.com/d89/m"
	held := &ast.ProtocolDeclaration{Name: &ast.Identifier{Value: modules.Mangle(path, "VirtualIrq")}}
	if got := ProtocolName(held); got != "VirtualIrq" {
		t.Errorf("the source's name of a package's protocol is %q", got)
	}
	if got, want := ProtocolProjection(held, "State"), modules.Mangle(path, "VirtualIrqState"); got != want || got != held.Name.Value+"State" {
		t.Errorf("a package's state type is %q, want %q, which is the declaration's name and the suffix", got, want)
	}
	if got, want := ProtocolProjection(held, "_legal"), modules.Mangle(path, "virtual_irq_legal"); got != want {
		t.Errorf("a package's legality function is %q, want %q", got, want)
	}
	second := ProtocolPrefix(held.Name.Value) + "_legal"
	if want := protocolSecondNames + modules.Escape(path) + modules.Separator + "virtual_irq_legal"; second != want {
		t.Errorf("the second name of a package's legality function is %q, want %q", second, want)
	}
}

// TestASecondNameOfAProjectionMeetsNoOtherName holds what keeps the
// second name of a package's projected function apart from every other
// name: a program cannot write it; it is no member's internal name; no
// other family of names the compiler makes begins as it does; and the
// names of two projections differ. The families are read from a build:
// every name of the emitted program that holds the reserved sequence and
// is not a member's.
func TestASecondNameOfAProjectionMeetsNoOtherName(t *testing.T) {
	if !modules.Reserved(protocolSecondNames) || !strings.HasPrefix(protocolSecondNames, modules.Separator) {
		t.Fatalf("%q does not begin with the reserved sequence", protocolSecondNames)
	}
	for _, m := range packagemembers.Modules() {
		if m.Name != "protocol-function.inside.private.package" && m.Name != "protocol-function.twice.two-packages-nested" {
			continue
		}
		root := writeModule(t, m.Files)
		model, err := New().WithPackageDir(root).Check().Get()
		if err != nil {
			t.Fatalf("%s: %v", m.Name, err)
		}
		seen := map[string]bool{}
		members := 0
		for _, stmt := range model.Tree.Root.Statements {
			fn, isFunction := stmt.(*ast.FunctionStatement)
			if !isFunction || fn.Name == nil || fn.Receiver != nil {
				continue
			}
			name := fn.Name.Value
			if seen[name] {
				t.Errorf("%s: %s is declared twice", m.Name, name)
			}
			seen[name] = true
			path, member, internal := modules.Demangle(name)
			switch {
			case strings.HasPrefix(name, protocolSecondNames):
				// No member's name: a package has a path.
				if internal && path != "" {
					t.Errorf("%s: the second name %s reads as the member %s of %s", m.Name, name, member, path)
				}
				// It calls the member the source spells the same way.
				rest := strings.TrimPrefix(name, protocolSecondNames)
				cut := strings.Index(rest, modules.Separator)
				if cut < 0 {
					t.Errorf("%s: the second name %s holds no path", m.Name, name)
					continue
				}
				owner, valid := modules.Unescape(rest[:cut])
				if !valid || !seen[modules.Mangle(owner, rest[cut+len(modules.Separator):])] {
					t.Errorf("%s: the second name %s stands for no member declared before it", m.Name, name)
				}
				members++
			case modules.Reserved(name) && !(internal && path != ""):
				// Another family of generated names.
				if strings.HasPrefix(name, strings.TrimSuffix(protocolSecondNames, modules.Separator)) || strings.HasPrefix(protocolSecondNames, name) {
					t.Errorf("%s: the generated name %s begins as a second name does", m.Name, name)
				}
			}
		}
		if members == 0 {
			t.Errorf("%s: no second name is declared for a protocol of a package", m.Name)
		}
	}
}

// TestAProjectionsNameIsNotTakenFromALabel holds the words of a protocol
// that the program wrote and that stand inside what it projects: a field
// of its data, a state, a step, a step's parameter. Each is spelled here
// like a name the same protocol projects. The lowering of a package's
// protocol gives the projection the package's names where a name is
// read, and leaves a label as it is (renameIdentifiers), so the text
// means in a module nested in a file and in a package what it means as
// one file: the same verdict, with the same codes, and the same value.
func TestAProjectionsNameIsNotTakenFromALabel(t *testing.T) {
	for _, row := range []struct{ name, text string }{
		{"a data field spelled like the transition function, read by the package's own text", `Meter: protocol = {
  data { meter_next: u8 }
  init { meter_next: u8(40) }
  initial Run
  up: Run -> Run when data.meter_next < u8(42) then { data.meter_next = data.meter_next + u8(1) }
}
read: (d: MeterData): i32 = i32(d.meter_next) + 2
run: (): i32 = read(meter_initial_data())
`},
		{"data fields spelled like the legality function and the initial data", `Meter: protocol = {
  data { meter_legal: u8, meter_initial_data: u8 }
  init { meter_legal: u8(40), meter_initial_data: u8(2) }
  initial Run
  up: Run -> Run when data.meter_legal < u8(42) then { data.meter_initial_data = data.meter_initial_data + u8(1) }
}
read: (d: MeterData): i32 = i32(d.meter_legal) + i32(d.meter_initial_data)
run: (): i32 = read(meter_initial_data())
`},
		{"a state spelled like the step type", `Lamp: protocol = {
  initial Off
  light: Off -> LampStep
  dim: LampStep -> Off
}
read: (s: LampState): i32 = s ? | .Off => 7 | .LampStep => 42
run: (): i32 = read(lamp_next(lamp_initial(), .Light))
`},
		{"a step whose variant is spelled like the state type", `Lamp: protocol = {
  initial Off
  lampState: Off -> On
  dim: On -> Off
}
read: (s: LampState): i32 = s ? | .Off => 7 | .On => 42
run: (): i32 = read(lamp_next(lamp_initial(), .LampState))
`},
		{"a step's parameter spelled like the legality function", `Lamp: protocol = {
  initial Off
  light(lamp_legal: u8): Off -> On when lamp_legal < u8(3)
  dim: On -> Off
}
read: (s: LampState): i32 = s ? | .Off => 7 | .On => 42
run: (): i32 = read(lamp_next(lamp_initial(), .Light(u8(1))))
`},
	} {
		row := row
		t.Run(row.name, func(t *testing.T) {
			indented := "  " + strings.ReplaceAll(strings.TrimSuffix(row.text, "\n"), "\n", "\n  ") + "\n"
			exported := strings.Replace(row.text, "\nrun: ", "\npub run: ", 1)
			said := func(files map[string]string) string {
				files["oak.mod"] = "module example.com/labels\noak 0.1.0\n"
				root := writeModule(t, files)
				_, err := New().WithPackageDir(root).WithCodegenChecks().Check().Get()
				if err == nil {
					return "gives " + strconv.FormatInt(interpretCheckedCompilation(t, New().WithPackageDir(root)), 10)
				}
				var refusal *DiagnosticError
				if !errors.As(err, &refusal) {
					return "stopped: " + err.Error()
				}
				seen := map[string]bool{}
				var codes []string
				for _, d := range refusal.Diagnostics {
					if d.Severity == diagnostic.SeverityError && !seen[d.Code] {
						seen[d.Code] = true
						codes = append(codes, d.Code)
					}
				}
				sort.Strings(codes)
				return refusal.Phase + ": " + strings.Join(codes, " ")
			}
			twin := said(map[string]string{"main.oak": "package main\n\n" + row.text + "main: (): i32 = run()\n"})
			nested := said(map[string]string{"main.oak": "package main\n\nmodule m {\n" + strings.Replace(indented, "\n  run: ", "\n  pub run: ", 1) + "}\nmain: (): i32 = m.run()\n"})
			held := said(map[string]string{
				"main.oak": "package main\n\nimport(\"example.com/labels/m\")\nmain: (): i32 = m.run()\n",
				"m/m.oak":  "package m\n\n" + exported,
			})
			if nested != twin || held != twin {
				t.Errorf("as one file: %s; in a nested module: %s; in a package: %s", twin, nested, held)
			}
			t.Logf("%s", twin)
		})
	}
}

// TestAProtocolOverAnotherPackagesDeclaration holds a protocol of a
// package that is declared over something another package declares: a
// resource record, whose type carries the state, and a refinement that a
// step carries. The module pass asks what the protocol projects among
// the package's own text, where the other package's declaration is not;
// the lowering reads the whole program. The package gives what the same
// declarations give as one file.
func TestAProtocolOverAnotherPackagesDeclaration(t *testing.T) {
	for _, row := range []struct{ name, theirs, text string }{
		{"a resource record of another package", "Segment[S]: type = struct { id: u32 }\n", `Custody: protocol = {
  resource Segment
  initial Fresh
  publish: Fresh -> Published via publish(consumed s)
}
publish: (s: Segment[Fresh]): Segment[Published] = Segment { id: s.id }
run: (): i32 {
  fresh: Segment[Fresh] = Segment { id: u32(42) }
  done: Segment[Published] = publish(fresh)
  i32(u8_trunc_u32(done.id))
}
`},
		{"a step that carries a refinement of another package", "Level: type = u8 where value < 4\n", `Dial: protocol = {
  initial Low
  turn(l: Level): Low -> High
  back: High -> Low
}
run: (): i32 = dial_legal(dial_initial(), .Turn(Level(u8(3)))) ? 42 | 7
`},
	} {
		row := row
		t.Run(row.name, func(t *testing.T) {
			said := func(files map[string]string) string {
				files["oak.mod"] = "module example.com/over\noak 0.1.0\n"
				root := writeModule(t, files)
				_, err := New().WithPackageDir(root).WithCodegenChecks().Check().Get()
				if err == nil {
					return "gives " + strconv.FormatInt(interpretCheckedCompilation(t, New().WithPackageDir(root)), 10)
				}
				var refusal *DiagnosticError
				if !errors.As(err, &refusal) {
					return "stopped: " + err.Error()
				}
				return refusal.Phase + ": " + strings.Join(saidBy(refusal.Diagnostics), "; ")
			}
			name := strings.SplitN(row.theirs, "[", 2)[0]
			name = strings.SplitN(name, ":", 2)[0]
			twin := said(map[string]string{"main.oak": "package main\n\n" + row.theirs + row.text + "main: (): i32 = run()\n"})
			held := said(map[string]string{
				"main.oak": "package main\n\nimport(\"example.com/over/m\")\nmain: (): i32 = m.run()\n",
				"a/a.oak":  "package a\n\npub " + row.theirs,
				"m/m.oak":  "package m\n\n{ " + name + " } := import(\"example.com/over/a\")\n" + strings.Replace(row.text, "\nrun: ", "\npub run: ", 1),
			})
			if held != twin {
				t.Errorf("as one file: %s; in a package over another package's declaration: %s", twin, held)
			}
			t.Logf("%s", twin)
		})
	}
}
