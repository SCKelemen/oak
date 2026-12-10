package testrunner

import (
	"context"
	"fmt"
	"io"
	"strconv"
	"time"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/internal/cliapp"
)

// NewCommand returns `oak test` (docs/spec/110-testing.md): its flags fill
// a Config, starting from Defaults, and its arguments select test files,
// package directories, or recursive patterns.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("test")
	cmd.Short = "run the tests of a package"
	cmd.Usage = "oak test [flags] [path ...]"
	cmd.Long = "Tests live in *_test.oak files. A theorem declared there is listed by --list and counted at the end of a run; oak prove discharges it."
	defaults := Defaults()
	var cfg Config
	var paths []string
	fs := cmd.Flags
	str := func(value *string, name, usage string) {
		fs.StringVar(clix.StringVarOptions{FlagOptions: clix.FlagOptions{Name: name, Usage: usage}, Value: value})
	}
	// clix's help does not print defaults, so the usage text names them.
	integer := func(value *int, name string, def int, usage string) {
		usage = fmt.Sprintf("%s (default %d)", usage, def)
		fs.IntVar(clix.IntVarOptions{FlagOptions: clix.FlagOptions{Name: name, Usage: usage}, Default: strconv.Itoa(def), Value: value})
	}
	duration := func(value *time.Duration, name string, def time.Duration, usage string) {
		usage = fmt.Sprintf("%s (default %s)", usage, def)
		fs.DurationVar(clix.DurationVarOptions{FlagOptions: clix.FlagOptions{Name: name, Usage: usage}, Default: def.String(), Value: value})
	}
	boolean := func(value *bool, name string, def bool, usage string) {
		if def {
			usage += " (default true)"
		}
		fs.BoolVar(clix.BoolVarOptions{FlagOptions: clix.FlagOptions{Name: name, Usage: usage}, Default: def, Value: value})
	}
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "cc", Usage: "<program> C compiler executable for the host's test harness (env OAK_CC; default cc)", EnvVar: "OAK_CC"},
		Default:     defaults.CC,
		Value:       &cfg.CC,
	})
	cliapp.ProfileFlag(fs, &cfg.Profile)
	cliapp.TargetFlag(fs, &cfg.Target, "build target os/arch (default: $OAKOS/$OAKARCH, else the host; docs/spec/90-backend.md section 2a); a foreign target is built, not run")
	cliapp.CPUFlag(fs, &cfg.CPU)
	str(&cfg.Adapter, "adapter", "<file> trusted deterministic native adapter manifest (also required for replay)")
	integer(&cfg.Runs, "runs", defaults.Runs, "<n> accepted generated cases per property/simulation/fuzz campaign")
	integer(&cfg.MaxBytes, "max-bytes", defaults.MaxBytes, "<n> maximum input/choice-tape bytes (0..1048576)")
	fs.Var(clix.VarOptions{
		FlagOptions: clix.FlagOptions{Name: "seed", Usage: fmt.Sprintf("<n> reproducible root seed (default %d)", defaults.Seed)},
		Default:     strconv.FormatUint(defaults.Seed, 10),
		Value:       &seedValue{value: &cfg.Seed},
	})
	integer(&cfg.Shrink, "shrink", defaults.Shrink, "<n> maximum minimization executions; 0 disables")
	integer(&cfg.MaxDiscards, "max-discards", defaults.MaxDiscards, "<n> maximum rejected generated cases")
	duration(&cfg.Timeout, "timeout", defaults.Timeout, "<duration> per-case process timeout")
	integer(&cfg.TimeoutRetries, "timeout-retries", defaults.TimeoutRetries, "<n> re-executions, alone, of a case that reached --timeout with almost no processor time used, before it is reported as a timeout (0..16); 0 reports every timeout at once")
	duration(&cfg.BuildTimeout, "build-timeout", defaults.BuildTimeout, "<duration> per-package C compiler timeout")
	duration(&cfg.ShrinkTimeout, "shrink-timeout", defaults.ShrinkTimeout, "<duration> minimization time budget (plus at most one case timeout)")
	str(&cfg.Run, "run", "<regexp> test name regular expression")
	str(&cfg.EmitFuzz, "emit-fuzz-harness", "<file> export one --fuzz target as a libFuzzer C harness (new file)")
	str(&cfg.Fuzz, "fuzz", "<regexp> fuzz target regular expression; enables mutation")
	str(&cfg.Sim, "sim", "<regexp> simulation name regular expression")
	str(&cfg.Replay, "replay", "<file> replay one saved artifact against its exact build")
	str(&cfg.Cover, "cover", "<counts> required class sample counts, e.g. 10:5,20:1 (per selected generated test)")
	integer(&cfg.Workers, "workers", defaults.Workers, "<n> concurrent case executions (1..64); results are identical for every value")
	integer(&cfg.Preemptions, "preemptions", defaults.Preemptions, "<n> concurrent tests: how many times an execution may switch away from a thread that could continue (0..16)")
	integer(&cfg.StaleReads, "stale-reads", defaults.StaleReads, "<n> concurrent tests: how many loads of an execution may read a store older than the latest one (0..16); 0 explores sequentially consistent interleavings only")
	integer(&cfg.MaxExecutions, "max-executions", defaults.MaxExecutions, "<n> concurrent tests: maximum executions explored per test; 0 uses the model checker's default")
	str(&cfg.Campaign, "campaign", "<dir> directory of resumable campaign state per test; rerun with a larger --runs to continue")
	boolean(&cfg.JSON, "json", false, "emit one JSON result per test")
	boolean(&cfg.List, "list", false, "list matching tests, and the theorems of the test files, without compilation")
	// -v, as in go test. Before the command name -v is the global
	// --version; after `test` it is this flag (clix resolves a flag on the
	// innermost command that defines it).
	fs.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "verbose", Short: "v", Usage: "include successful test output"},
		Value:       &cfg.Verbose,
	})
	boolean(&cfg.TraceProcesses, "trace-processes", false, "trace compiler/test argv, cwd, full environment values and exec/fork mode to stderr")
	boolean(&cfg.Resident, "resident", defaults.Resident, "run cases in resident harness workers, one fresh fork per case; --resident=false runs one process per case")
	boolean(&cfg.Device, "device", defaults.Device, "replay recorded kernel launches on this machine's GPU and compare with the host (docs/spec/110-testing.md, \"Launch targets\")")
	cliapp.SanitizeFlag(fs, &cfg.Sanitizers)
	fs.ArgsVar(clix.ArgsVarOptions{Name: "packages", Usage: "*_test.oak files, package directories, or ./... patterns", Value: &paths})
	cmd.Run = func(ctx *clix.Context) error {
		cfg.Sanitize = len(cfg.Sanitizers) > 0
		if len(cfg.Sanitizers.Runtime()) > 0 && !fs.Changed("timeout") {
			cfg.Timeout = sanitizedTimeout(cfg.Timeout)
		}
		return cliapp.Status(Run(cfg, paths, ctx.App.Out, ctx.App.Err))
	}
	return cmd
}

// Main runs `oak test` with args, the words after "test", exactly as the
// oak command does, and returns the exit status: the entry point for a
// program or a test that embeds the runner.
func Main(args []string, stdout, stderr io.Writer) int {
	root := clix.NewCommand("oak")
	root.AddCommand(NewCommand())
	app := cliapp.New(root, clix.WithAppOut(stdout), clix.WithAppErr(stderr))
	args = append([]string{"test"}, args...)
	err := cliapp.RetiredFlag(root, args)
	if err == nil {
		err = app.Run(context.Background(), args)
	}
	return cliapp.Exit(stderr, err)
}

// seedValue is the clix value of --seed: a uint64, which no built-in clix
// flag type holds.
type seedValue struct {
	value *uint64
}

func (v *seedValue) Set(text string) error {
	seed, err := strconv.ParseUint(text, 0, 64)
	if err != nil {
		return err
	}
	*v.value = seed
	return nil
}

func (v *seedValue) String() string { return strconv.FormatUint(*v.value, 10) }

// Reset returns the seed to zero before another run of the same app; the
// default then applies again.
func (v *seedValue) Reset() { *v.value = 0 }

// sanitizedTimeout is a sanitized case's default timeout: ten times the
// plain one, and at least 20 seconds. The runtimes slow a program down (Go
// measures 2 to 20 times for its race detector, which is ThreadSanitizer),
// and symbolizing a report starts a symbolizer (atos on macOS) per frame.
// An explicit --timeout is kept as given.
func sanitizedTimeout(plain time.Duration) time.Duration {
	return max(10*plain, 20*time.Second)
}
