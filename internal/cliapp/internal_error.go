package cliapp

// The internal-error boundary of the oak command line
// (docs/spec/15-diagnostics.md §13.1): a panic in a command is reported as
// one OAK-I0001 line and a documented exit status, never as a Go stack
// trace with the status of a usage error.

import (
	"fmt"
	"io"
	"os"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/internal/stats"
)

// InternalError is the exit status of a command that a failure of the
// compiler itself ended (docs/spec/115-tooling.md section 1). 70 is
// EX_SOFTWARE of BSD sysexits.h, "internal software error": it is none of
// the statuses a command gives its verdict with (0, 1, 2), none a shell or
// timeout(1) assigns (124 to 127), and none a signal leaves (128 and up).
const InternalError = 70

// guard puts the boundary around the handler of cmd and of every command
// under it. A handler starts in the driver phase; when it panics, its own
// deferred calls have already run (temporary directories are removed), the
// panic is reported on the application's error stream with the phase the
// compiler had reached, and the command ends with InternalError.
func guard(cmd *clix.Command) {
	if run := cmd.Run; run != nil {
		cmd.Run = func(ctx *clix.Context) (err error) {
			outer := ice.Current()
			defer func() {
				if value := recover(); value != nil {
					report := ice.Recovered(value)
					ice.Resume(outer)
					printReport(ctx.App.Err, report, version(ctx.App))
					err = Status(InternalError)
				}
			}()
			ice.Enter(ice.Driver)
			err = run(ctx)
			ice.Resume(outer)
			// The work the command did, on one line, when the environment
			// asks for it (docs/spec/115-tooling.md section 3.3).
			if stats.Requested() {
				fmt.Fprintln(ctx.App.Err, stats.Line())
			}
			return err
		}
	}
	for _, child := range cmd.Children {
		guard(child)
	}
}

// ExitOnPanic is deferred, directly, by a main function. A panic that
// reaches it happened outside every command handler, while the application
// was built or in the command-line library: it is reported on w as a
// handler's would be, and the process exits with InternalError.
func ExitOnPanic(w io.Writer) {
	value := recover()
	if value == nil {
		return
	}
	printReport(w, ice.Recovered(value), ice.Version())
	os.Exit(InternalError)
}

// printReport writes an internal error as the diagnostic it is: one
// `error[OAK-I0001]` line that names the phase and the compiler version
// and asks for a report, then the Go stack when OAK_BACKTRACE asks for it.
func printReport(w io.Writer, report *ice.Report, version string) {
	d := diagnostic.NewInternal(diagnostic.CodeInternalPanic, report.Summary(version))
	fmt.Fprintln(w, d.PlainText())
	report.WriteBacktrace(w)
}

// version is the version `oak version` prints, which clix's version
// extension stores in the application, or the build information's when the
// application has none (a command line without that extension).
func version(app *clix.App) string {
	if app != nil && app.Version != "" {
		return app.Version
	}
	return ice.Version()
}
