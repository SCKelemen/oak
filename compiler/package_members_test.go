package compiler

import (
	"errors"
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
