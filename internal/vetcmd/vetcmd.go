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
	cmd.Usage = "oak vet [--profile default|strict] [dir|file.oak|pattern]..."
	var discipline string
	var packages []string
	cliapp.ProfileFlag(cmd.Flags, &discipline)
	cmd.Flags.ArgsVar(clix.ArgsVarOptions{Name: "packages", Usage: "package directories, source files, or patterns (default .)", Value: &packages})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(vet(ctx.App.Out, ctx.App.Err, discipline, packages))
	}
	return cmd
}

// vet checks every package the arguments name; the status is 1 when one
// of several fails to check. A generic package that only a pattern reaches
// is not checked, and a line says so: it is a template, checked where a
// package imports it with arguments, and as a root it is refused
// (OAK-M0305), which made `oak vet ./...` fail for every module that holds
// one (docs/spec/115-tooling.md section 1, "Generic packages"). The filter
// is here and not in the expansion of the pattern, which `oak build`
// shares and which is to keep refusing the package. A generic package that
// an argument names itself is checked as it was, and refused.
func vet(stdout, stderr io.Writer, profile string, args []string) int {
	targets, err := pkgargs.Expand(args)
	if err != nil {
		fmt.Fprintf(stderr, "oak vet: %v\n", err)
		return 1
	}
	if generic, err := pkgargs.PatternedGeneric(args); err == nil && len(generic) != 0 {
		checked := targets[:0:0]
		for _, one := range targets {
			if path, left := generic[one]; left {
				fmt.Fprintln(stderr, pkgargs.GenericLeftOut("oak vet", path, one))
				continue
			}
			checked = append(checked, one)
		}
		if len(checked) == 0 {
			return 0
		}
		targets = checked
	}
	if len(targets) > 1 {
		status := 0
		for _, one := range targets {
			if vetOne(stdout, stderr, one, profile) != 0 {
				status = 1
			}
		}
		return status
	}
	return vetOne(stdout, stderr, targets[0], profile)
}

// vetOne checks one package or file and prints what the checker recorded
// — errors, and the assumptions it could not discharge (unbounded loops,
// tail cycles, unsafe admissions) — the same list the REPL's :obligations
// shows.
func vetOne(stdout, stderr io.Writer, target, profile string) int {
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
	recorded, reports := 0, 0
	for _, d := range model.Diagnostics {
		if d == nil || d.Severity == diagnostic.SeverityError {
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
				names = append(names, name)
			}
			sort.Strings(names)
			for _, name := range names {
				fmt.Fprintf(stdout, "refinement %s: specialized as %s\n", name, strings.Join(templates[name], ", "))
			}
		}
		if theorems := len(typechecker.Theorems(model.Tree.Root)); theorems != 0 {
			fmt.Fprintf(stdout, "theorems: %d declared; `oak prove` discharges them\n", theorems)
		}
	}
	if reports != 0 {
		fmt.Fprintf(stdout, "%d report(s); listed by vet only, no profile rejects them\n", reports)
	}
	if recorded == 0 {
		fmt.Fprintf(stdout, "%s: no recorded assumptions\n", target)
		return 0
	}
	fmt.Fprintf(stdout, "%d recorded assumption(s); the strict profile rejects them, the REPL's :lean states them\n", recorded)
	return 0
}

// measuredHookName is a measured constant's name at the load-time hook:
// the Oak name without its package prefix (codegen.measuredHookName).
func measuredHookName(name string) string {
	if i := strings.LastIndex(name, "__"); i >= 0 {
		return name[i+2:]
	}
	return name
}
