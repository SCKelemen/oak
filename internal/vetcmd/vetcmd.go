// Package vetcmd implements `oak vet` (docs/spec/115-tooling.md): every
// semantic gate without generating code, and a listing of what the
// checker recorded.
package vetcmd

import (
	"fmt"
	"io"
	"sort"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// NewCommand returns `oak vet`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("vet")
	cmd.Short = "check a package without generating code and list what the checker recorded"
	cmd.Usage = "oak vet [--profile default|strict] [--deps|--all] [dir|file.oak|pattern]..."
	var discipline string
	var packages []string
	var deps, all bool
	cliapp.ProfileFlag(cmd.Flags, &discipline)
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "deps", Usage: "list diagnostics and recorded assumptions from dependencies too (standard library and other modules)"},
		Value:       &deps,
	})
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "all", Usage: "list diagnostics and recorded assumptions from dependencies too (alias for --deps)"},
		Value:       &all,
	})
	cmd.Flags.ArgsVar(clix.ArgsVarOptions{Name: "packages", Usage: "package directories, source files, or patterns (default .)", Value: &packages})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(vetWithDeps(ctx.App.Out, ctx.App.Err, discipline, deps || all, packages))
	}
	return cmd
}

// vet checks every package the arguments name; the status is 1 when one
// of several fails to check. It lists the root module's findings only.
func vet(stdout, stderr io.Writer, profile string, args []string) int {
	return vetWithDeps(stdout, stderr, profile, false, args)
}

// vetWithDeps is vet with the dependency listing --deps asks for.
func vetWithDeps(stdout, stderr io.Writer, profile string, deps bool, args []string) int {
	targets, err := pkgargs.Expand(args)
	if err != nil {
		fmt.Fprintf(stderr, "oak vet: %v\n", err)
		return 1
	}
	if len(targets) > 1 {
		status := 0
		for _, one := range targets {
			if vetOneWithDeps(stdout, stderr, one, profile, deps) != 0 {
				status = 1
			}
		}
		return status
	}
	return vetOneWithDeps(stdout, stderr, targets[0], profile, deps)
}

// vetOne checks one package or file and prints what the checker recorded
// — errors, and the assumptions it could not discharge (unbounded loops,
// tail cycles, unsafe admissions) — the same list the REPL's :obligations
// shows. By default only the root module's findings are listed; the
// assumptions of imported libraries are counted in one line so they stay
// auditable without burying the user's own.
func vetOne(stdout, stderr io.Writer, target, profile string) int {
	return vetOneWithDeps(stdout, stderr, target, profile, false)
}

func vetOneWithDeps(stdout, stderr io.Writer, target, profile string, deps bool) int {
	comp, err := pkgargs.Compilation(target)
	if err != nil {
		fmt.Fprintf(stderr, "oak vet: %v\n", err)
		return 1
	}
	// vet generates no code, and is held to what the code generator lowers
	// all the same: a program it accepts is one `oak build` does not then
	// refuse for a shape the backend lacks (docs/spec/90-backend.md §5a).
	model, err := comp.WithProfile(profile).WithCodegenChecks().SemanticModel().Get()
	if err != nil {
		fmt.Fprintf(stderr, "%v\n", err)
		return 1
	}
	scope := vetScope{deps: deps}
	if model.Tree != nil && model.Tree.Modules != nil {
		scope.rootModule = model.Tree.Modules.RootModule
		scope.rootPackage = model.Tree.Modules.RootPackage
		scope.moduleOf = model.Tree.Modules.ModuleOf
		scope.standard = model.Tree.Modules.StandardLibrary
	}
	recorded, reports := 0, 0
	dependencyRecorded, dependencyReports := 0, 0
	for _, d := range model.Diagnostics {
		if d == nil || d.Severity == diagnostic.SeverityError {
			continue
		}
		if !scope.includesDiagnostic(d) {
			if d.Severity == diagnostic.SeverityWarning {
				dependencyRecorded++
			} else {
				dependencyReports++
			}
			continue
		}
		// Warnings are recorded assumptions the strict profile rejects;
		// information-severity reports (the wrapping-guard report,
		// docs/spec/85-discipline.md section 6a) are listed here and
		// nowhere else, and no profile rejects them.
		if d.Severity == diagnostic.SeverityWarning {
			recorded++
		} else {
			reports++
		}
		fmt.Fprintln(stdout, d.Rendered(modules.DemangleText))
	}
	// Declared operator laws are the author's claims, not the checker's
	// findings (docs/spec/10-syntax.md section 14a): list them beside the
	// assumptions so nothing that licenses a regrouping goes unseen.
	if model.TypeChecker != nil {
		for _, law := range model.TypeChecker.OperatorLaws() {
			if !scope.includesName(law.Function) {
				continue
			}
			declared := law.Law
			if law.Argument != nil {
				declared = fmt.Sprintf("%s(%s)", law.Law, law.Argument.String())
			}
			who := modules.DemangleText(law.Function)
			if law.Symbol != "" {
				who = fmt.Sprintf("operator(%s) %s", law.Symbol, who)
			}
			fmt.Fprintf(stdout, "law: %s on %s declares %s — declared, not checked; the REPL's :lean states it and oak prove decides it over small domains\n", who, modules.DemangleText(law.Type), declared)
		}
		// Measured constants (docs/spec/60-effects-allocation.md section
		// 10b) are the knobs a load may turn: list each with its range and
		// pinned value beside the assumptions, so nothing that changes a
		// run's constants goes unseen.
		for _, m := range model.TypeChecker.MeasuredConstants() {
			if !scope.includesName(m.Name) {
				continue
			}
			fmt.Fprintf(stdout, "measured: %s: %s within %d..%d, pinned %d — supplied at load through OAK_MEASURED_%s or the oak_measured_value hook, checked against the range\n", modules.DemangleText(m.Name), m.Type, m.Lo, m.Hi, m.Pinned, measuredHookName(m.Name))
		}
		// Refinement constructions are proof status made explicit
		// (docs/spec/20-types.md section 12): a guard that stayed is a
		// runtime check, a discharged one cost nothing.
		if guarded, discharged := model.TypeChecker.RefinementConstructions(); guarded+discharged != 0 {
			fmt.Fprintf(stdout, "refinements: %d construction(s) discharged statically, %d guarded at run time\n", discharged, guarded)
		}
		if templates := model.TypeChecker.RefinementTemplates(); len(templates) != 0 {
			names := make([]string, 0, len(templates))
			for name := range templates {
				if scope.includesName(name) {
					names = append(names, name)
				}
			}
			sort.Strings(names)
			for _, name := range names {
				fmt.Fprintf(stdout, "refinement %s: specialized as %s\n", name, strings.Join(templates[name], ", "))
			}
		}
		theorems := 0
		for _, theorem := range typechecker.Theorems(model.Tree.Root) {
			pkg, _ := diagnostic.NodeOrigin(theorem)
			if scope.includesPackage(pkg) {
				theorems++
			}
		}
		if theorems != 0 {
			fmt.Fprintf(stdout, "theorems: %d declared; `oak prove` discharges them\n", theorems)
		}
	}
	if reports != 0 {
		fmt.Fprintf(stdout, "%d report(s); listed by vet only, no profile rejects them\n", reports)
	}
	if recorded == 0 {
		if dependencyRecorded+dependencyReports != 0 {
			fmt.Fprintf(stdout, "%s: no recorded assumptions in the root module\n", target)
		} else {
			fmt.Fprintf(stdout, "%s: no recorded assumptions\n", target)
		}
	} else {
		fmt.Fprintf(stdout, "%d recorded assumption(s); the strict profile rejects them, the REPL's :lean states them\n", recorded)
	}
	if dependencyRecorded+dependencyReports != 0 {
		switch {
		case dependencyReports == 0:
			fmt.Fprintf(stdout, "%d recorded assumption(s) in dependencies; use --deps to list them\n", dependencyRecorded)
		case dependencyRecorded == 0:
			fmt.Fprintf(stdout, "%d report(s) in dependencies; use --deps to list them\n", dependencyReports)
		default:
			fmt.Fprintf(stdout, "%d recorded assumption(s) and %d report(s) in dependencies; use --deps to list them\n", dependencyRecorded, dependencyReports)
		}
	}
	return 0
}

// vetScope decides whether a finding belongs to the build root, the
// module the user asked vet to check. The root package, every package of
// the root module, and findings with no package identity (a single-source
// build's root, and the compiler's monomorphized clones) are root; the
// standard library and packages of dependency modules are not.
type vetScope struct {
	deps        bool
	rootModule  string
	rootPackage string
	moduleOf    map[string]string
	standard    map[string]bool
}

func (s vetScope) includesDiagnostic(d *diagnostic.Diagnostic) bool {
	if s.deps {
		return true
	}
	if d.Package != "" {
		return s.includesPackage(d.Package)
	}
	// A finding with no package is the root's own (a single-source build's
	// root, or a declaration whose tokens carry no package), except when
	// its file is the standard library's.
	return !strings.HasPrefix(d.File, "<stdlib>/")
}

func (s vetScope) includesName(name string) bool {
	if s.deps {
		return true
	}
	path, _, ok := modules.Demangle(name)
	if !ok {
		return true
	}
	return s.includesPackage(path)
}

func (s vetScope) includesPackage(pkg string) bool {
	if pkg == "" || pkg == s.rootPackage {
		return true
	}
	if pkg == "std" || pkg == "testing-host" || s.standard[pkg] {
		return false
	}
	if module, owned := s.moduleOf[pkg]; owned {
		return module == s.rootModule
	}
	// A package the loader could not attribute to a module is the root's:
	// monomorphized clones carry the instantiation's name, not a package.
	return true
}

// measuredHookName is a measured constant's name at the load-time hook:
// the Oak name without its package prefix (codegen.measuredHookName).
func measuredHookName(name string) string {
	if i := strings.LastIndex(name, "__"); i >= 0 {
		return name[i+2:]
	}
	return name
}
