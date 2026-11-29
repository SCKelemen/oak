// Command lanes builds a corpus of Oak programs through every backend lane
// and checks that each lane that runs a program agrees with the reference
// exit status: "our backends" (Oak's native AArch64 lowering, the Oak
// linker, the verified profile, and the direct core/wasm32 emitter) against
// "other backends" (the C backend through the host C compiler, and the same
// C compiled for wasm32-wasi by Zig).
//
// A lane's cell is one of:
//
//	N         the program ran and exited with status N
//	ok        built, not run (a target this host cannot execute)
//	refuse    the build refused (the reason is in the lane's log)
//	timeout   the program did not finish (a diverging program)
//	trap      the Wasm engine trapped
//	-         the lane is unavailable here (no Zig, no Wasm engine)
//
// The reference status is the NN of a `.exitNN.oak` file name, else the C
// lane's. A lane that ran and disagrees is a failure: the command prints
// DISAGREE and exits 1. Admission counts are information, not a gate:
// they measure how much of the corpus each lane reaches.
//
// Usage:
//
//	go run ./tools/lanes [--oak build/oak] [--jobs 4] [--json] [--keep dir] [files...]
//
// Without files it runs the default corpus: golden/*_0_source.oak,
// compiler/testdata/syntax/**/*.oak programs with main, and examples/*.oak.
package main

import (
	"bytes"
	"context"
	_ "embed"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

//go:embed run.mjs
var runScript []byte

// lane is one way to build (and maybe run) a program.
type lane struct {
	name  string
	build func(env *env, src, out string) (artifact string, err error)
	run   func(env *env, artifact string) string // nil: build only
}

type env struct {
	oak     string
	work    string
	zig     string
	engine  []string // command prefix that runs run.mjs on a module
	timeout time.Duration
}

func (e *env) oakBuild(out string, args ...string) (string, error) {
	return out, e.command(nil, e.oak, append([]string{"build"}, args...)...)
}

// command runs a build step under the timeout, writing its combined output
// beside the artifact for the log.
func (e *env) command(log *bytes.Buffer, name string, args ...string) error {
	ctx, cancel := context.WithTimeout(context.Background(), 10*e.timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, args...)
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	err := cmd.Run()
	if log != nil {
		log.Write(out.Bytes())
	}
	if err != nil {
		return fmt.Errorf("%s: %w\n%s", name, err, lastLines(out.String(), 6))
	}
	return nil
}

func lastLines(s string, n int) string {
	lines := strings.Split(strings.TrimRight(s, "\n"), "\n")
	if len(lines) > n {
		lines = lines[len(lines)-n:]
	}
	return strings.Join(lines, "\n")
}

// runNative executes a host binary and classifies its exit.
func (e *env) runNative(binary string) string {
	ctx, cancel := context.WithTimeout(context.Background(), e.timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, binary)
	err := cmd.Run()
	if ctx.Err() != nil {
		return "timeout"
	}
	var exit *exec.ExitError
	switch {
	case err == nil:
		return "0"
	case errors.As(err, &exit) && exit.ExitCode() >= 0:
		return strconv.Itoa(exit.ExitCode())
	default:
		return "crash"
	}
}

func (e *env) runWasm(module string) string {
	if e.engine == nil {
		return "-"
	}
	ctx, cancel := context.WithTimeout(context.Background(), e.timeout)
	defer cancel()
	args := append(append([]string{}, e.engine[1:]...), module)
	cmd := exec.CommandContext(ctx, e.engine[0], args...)
	out, err := cmd.Output()
	if ctx.Err() != nil {
		return "timeout"
	}
	if err != nil {
		return "engine error"
	}
	return strings.TrimSpace(string(out))
}

func lanes(e *env) []lane {
	host := func(args ...string) func(*env, string, string) (string, error) {
		return func(e *env, src, out string) (string, error) {
			return e.oakBuild(out, append(append(append([]string{}, args...), "-o", out), src)...)
		}
	}
	run := func(e *env, artifact string) string { return e.runNative(artifact) }
	return []lane{
		{name: "c", build: host(), run: run},
		{name: "native", build: host("--native"), run: run},
		{name: "oak-link", build: host("--link", "oak"), run: run},
		{name: "verified", build: host("--verified"), run: run},
		{name: "oak-link-linux", build: host("--link", "oak", "--target", "linux/arm64")},
		{name: "verified-linux", build: host("--verified", "--target", "linux/arm64")},
		{name: "wasm", build: func(e *env, src, out string) (string, error) {
			out += ".wasm"
			return e.oakBuild(out, "--target", "core/wasm32", "-o", out, src)
		}, run: func(e *env, artifact string) string { return e.runWasm(artifact) }},
		// The wasip1/wasm32 target: Oak's C compiled against wasi-libc by
		// the toolchain oak resolves (zig cc --target=wasm32-wasi).
		{name: "wasip1", build: func(e *env, src, out string) (string, error) {
			if e.zig == "" {
				return "", errUnavailable
			}
			out += ".wasm"
			return e.oakBuild(out, "--target", "wasip1/wasm32", "-o", out, src)
		}, run: func(e *env, artifact string) string { return e.runWasm(artifact) }},
	}
}

var errUnavailable = errors.New("lane unavailable on this host")

// selectLanes keeps the named lanes, in their table order. Without the c
// lane, a program's reference is its `.exitNN.oak` name or nothing.
func selectLanes(all []lane, names string) ([]lane, error) {
	if names == "" {
		return all, nil
	}
	want := map[string]bool{}
	for _, name := range strings.Split(names, ",") {
		want[strings.TrimSpace(name)] = true
	}
	var out []lane
	for _, l := range all {
		if want[l.name] {
			out = append(out, l)
			delete(want, l.name)
		}
	}
	if len(want) != 0 {
		var unknown []string
		for name := range want {
			unknown = append(unknown, name)
		}
		sort.Strings(unknown)
		return nil, fmt.Errorf("unknown lanes: %s", strings.Join(unknown, ", "))
	}
	return out, nil
}

// unmetRequirements names each required lane that ran no program: a lane
// unavailable on this host ("-" everywhere: no Zig, no Wasm engine) or one
// that refused or failed to build every program. CI names the lanes a host
// must run, so a missing tool cannot pass as a lane that agreed by running
// nothing (docs/notes/production-arm64-wasm-2026-11.md, gate G1).
func unmetRequirements(required []string, results []result) []string {
	var unmet []string
	for _, name := range required {
		ran := false
		for _, r := range results {
			if _, err := strconv.Atoi(r.Cells[name]); err == nil {
				ran = true
				break
			}
		}
		if !ran {
			unmet = append(unmet, name)
		}
	}
	return unmet
}

type result struct {
	File      string            `json:"file"`
	Reference string            `json:"reference"`
	Cells     map[string]string `json:"cells"`
	Disagree  []string          `json:"disagree,omitempty"`
}

var (
	expectedExit = regexp.MustCompile(`\.exit(\d+)\.oak$`)
	declaresMain = regexp.MustCompile(`(?m)^main:`)
)

func evaluate(e *env, ls []lane, src string, requireExecution bool) result {
	r := result{File: src, Cells: map[string]string{}}
	dir, err := os.MkdirTemp(e.work, "prog-")
	if err != nil {
		r.Reference = "error: " + err.Error()
		r.Disagree = []string{"reference"}
		return r
	}
	for _, l := range ls {
		out := filepath.Join(dir, l.name)
		artifact, err := l.build(e, src, out)
		switch {
		case errors.Is(err, errUnavailable):
			r.Cells[l.name] = "-"
		case err != nil:
			r.Cells[l.name] = "refuse"
			os.WriteFile(out+".log", []byte(err.Error()), 0o644)
		case l.run == nil:
			r.Cells[l.name] = "ok"
		default:
			r.Cells[l.name] = l.run(e, artifact)
		}
	}
	if m := expectedExit.FindStringSubmatch(src); m != nil {
		r.Reference = m[1]
	} else {
		r.Reference = r.Cells["c"]
	}
	if _, err := strconv.Atoi(r.Reference); err != nil && r.Reference != "timeout" {
		if requireExecution {
			r.Disagree = append(r.Disagree, "reference")
		}
		return r
	}
	for _, l := range ls {
		cell := r.Cells[l.name]
		if !requireExecution && (l.run == nil || cell == "refuse" || cell == "-") {
			continue
		}
		if agrees(r.Reference, cell) {
			continue
		}
		r.Disagree = append(r.Disagree, l.name)
	}
	return r
}

// agrees says whether a lane's cell matches the reference. A diverging
// reference produces no value, so a lane that also produces none — it runs
// out of time, or exhausts a resource (a Wasm engine's call stack traps; a
// native stack overflow crashes) — agrees; a lane that returns a value
// where the reference diverges, or another value, does not.
func agrees(reference, cell string) bool {
	if reference == "timeout" {
		return cell == "timeout" || cell == "trap" || cell == "crash"
	}
	return cell == reference
}

// corpus is the default program set: every file with a `main`.
func corpus(root string) ([]string, error) {
	var files []string
	add := func(pattern string) {
		matches, _ := filepath.Glob(filepath.Join(root, pattern))
		files = append(files, matches...)
	}
	add("golden/*_0_source.oak")
	add("examples/*.oak")
	err := filepath.WalkDir(filepath.Join(root, "compiler/testdata/syntax"), func(path string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && strings.HasSuffix(path, ".oak") {
			files = append(files, path)
		}
		return err
	})
	var withMain []string
	for _, f := range files {
		text, readErr := os.ReadFile(f)
		if readErr == nil && declaresMain.Match(text) {
			withMain = append(withMain, f)
		}
	}
	sort.Strings(withMain)
	return withMain, err
}

func findEngine() []string {
	selected := os.Getenv("OAK_WASM_TEST_ENGINE")
	for _, name := range []string{"deno", "node"} {
		if selected != "" && selected != name {
			continue
		}
		path, err := exec.LookPath(name)
		if err != nil {
			continue
		}
		if name == "deno" {
			return []string{path, "run", "--allow-read"}
		}
		// A Node that cannot start (a broken install) is no engine.
		if exec.Command(path, "--version").Run() != nil {
			continue
		}
		return []string{path}
	}
	return nil
}

func main() {
	oak := flag.String("oak", "build/oak", "the oak binary to test")
	jobs := flag.Int("jobs", max(1, runtime.NumCPU()/2), "programs evaluated at once")
	asJSON := flag.Bool("json", false, "print results as JSON")
	keep := flag.String("keep", "", "keep artifacts and logs under this directory")
	timeout := flag.Duration("timeout", 20*time.Second, "time limit for one program run")
	only := flag.String("lanes", "", "comma-separated lanes to run (default: all)")
	require := flag.String("require", "", "comma-separated lanes that must run at least one program here; a required lane that is unavailable or runs nothing fails the command")
	requireExecution := flag.Bool("require-execution", false, "require every selected lane to execute and match the reference for each executable fixture")
	flag.Parse()
	if *jobs < 1 || *timeout <= 0 {
		fmt.Fprintln(os.Stderr, "--jobs and --timeout must be positive")
		os.Exit(2)
	}

	work := *keep
	if work == "" {
		dir, err := os.MkdirTemp("", "oak-lanes-")
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		defer os.RemoveAll(dir)
		work = dir
	} else if err := os.MkdirAll(work, 0o755); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	oakPath, err := filepath.Abs(*oak)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	e := &env{oak: oakPath, work: work, timeout: *timeout}
	if zig, err := exec.LookPath("zig"); err == nil {
		e.zig = zig
	}
	if engine := findEngine(); engine != nil {
		script := filepath.Join(work, "run.mjs")
		if err := os.WriteFile(script, runScript, 0o644); err == nil {
			e.engine = append(engine, script)
		}
	}
	files := flag.Args()
	defaultCorpus := len(files) == 0
	if defaultCorpus {
		if files, err = corpus("."); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
	}

	if len(files) == 0 {
		fmt.Fprintln(os.Stderr, "no programs in the lane corpus")
		os.Exit(2)
	}
	ls, err := selectLanes(lanes(e), *only)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	var required []string
	if *require != "" {
		requiredLanes, err := selectLanes(ls, *require)
		if err != nil {
			fmt.Fprintf(os.Stderr, "--require: %v (among the selected lanes)\n", err)
			os.Exit(2)
		}
		for _, l := range requiredLanes {
			required = append(required, l.name)
		}
	}
	results := make([]result, len(files))
	var wg sync.WaitGroup
	sem := make(chan struct{}, *jobs)
	for i, f := range files {
		wg.Add(1)
		go func() {
			defer wg.Done()
			sem <- struct{}{}
			defer func() { <-sem }()
			// Parser and checker fixtures in the default syntax corpus promise
			// front-end admission only. Compare them when they run.
			frontendOnly := defaultCorpus && (strings.HasSuffix(f, ".parse.oak") || strings.HasSuffix(f, ".check.oak"))
			results[i] = evaluate(e, ls, f, *requireExecution && !frontendOnly)
		}()
	}
	wg.Wait()

	disagreements := 0
	for _, r := range results {
		disagreements += len(r.Disagree)
	}
	if *asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetIndent("", "  ")
		enc.Encode(results)
	} else {
		printTable(ls, results)
	}
	if disagreements > 0 {
		os.Exit(1)
	}
	if unmet := unmetRequirements(required, results); len(unmet) != 0 {
		fmt.Fprintf(os.Stderr, "required lanes ran no program here: %s (a missing Zig or Wasm engine, or every build refused)\n", strings.Join(unmet, ", "))
		os.Exit(2)
	}
}

func printTable(ls []lane, results []result) {
	header := []string{"file", "ref"}
	for _, l := range ls {
		header = append(header, l.name)
	}
	fmt.Println(strings.Join(header, "\t"))
	ran := map[string]int{}
	admitted := map[string]int{}
	for _, r := range results {
		row := []string{r.File, r.Reference}
		for _, l := range ls {
			cell := r.Cells[l.name]
			if cell != "refuse" && cell != "-" {
				admitted[l.name]++
			}
			if _, err := strconv.Atoi(cell); err == nil {
				ran[l.name]++
			}
			row = append(row, cell)
		}
		if len(r.Disagree) > 0 {
			row = append(row, "DISAGREE:"+strings.Join(r.Disagree, ","))
		}
		fmt.Println(strings.Join(row, "\t"))
	}
	fmt.Printf("\n%d programs\n", len(results))
	for _, l := range ls {
		fmt.Printf("%-15s admitted %3d  ran %3d\n", l.name, admitted[l.name], ran[l.name])
	}
}
