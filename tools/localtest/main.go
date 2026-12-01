// Command localtest runs the repository's Go tests on one machine in
// parallel, and can restrict the run to the tests a change affects.
//
// The compiler and root packages hold most of the tests and run them one
// after another inside a single test binary, so `go test ./...` takes hours.
// localtest builds each test binary once, splits every package's tests into
// chunks balanced by the durations of the previous run, and runs the chunks
// as separate processes, a fixed number at a time.
//
//	go run ./tools/localtest                 # every test, in parallel
//	go run ./tools/localtest --changed       # only tests affected by the change
//	go run ./tools/localtest --changed --list
//	go run ./tools/localtest ./compiler --run 'TestE2EStdlibCrdt'
//
// See README.md for the selection rules and their limits.
package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"sync"
	"time"
)

// goPackage is the part of `go list -json` the tool reads.
type goPackage struct {
	ImportPath      string
	Dir             string
	Deps            []string
	TestImports     []string
	XTestImports    []string
	GoFiles         []string
	TestGoFiles     []string
	XTestGoFiles    []string
	EmbedFiles      []string
	TestEmbedFiles  []string
	XTestEmbedFiles []string
}

func (p *goPackage) hasTests() bool { return len(p.TestGoFiles)+len(p.XTestGoFiles) > 0 }

// chunk is one process: a test binary and the tests it runs.
type chunk struct {
	pkg      *goPackage
	binary   string
	tests    []string
	estimate float64
	command  []string // set for a non-Go job such as `lake build`
	dir      string
}

type result struct {
	chunk      *chunk
	log        string
	seconds    map[string]float64
	failed     []string
	unfinished []string
	err        error
	elapsed    time.Duration
}

var resultLine = regexp.MustCompile(`^--- (PASS|FAIL|SKIP): (\S+) \(([0-9.]+)s\)`)
var runLine = regexp.MustCompile(`^=== RUN\s+(\S+)$`)

func main() {
	jobs := flag.Int("jobs", max(1, runtime.NumCPU()/2), "chunks to run at once")
	changed := flag.Bool("changed", false, "run only the tests affected by the change since --base")
	base := flag.String("base", "origin/specification", "revision the change is measured from")
	run := flag.String("run", "", "keep only tests whose name matches this regular expression")
	race := flag.Bool("race", false, "build the test binaries with the race detector, as CI does")
	list := flag.Bool("list", false, "print the plan and exit")
	lean := flag.Bool("lean", false, "also run `lake build` in spec/lean (implied by --changed when a .lean file changed)")
	timeout := flag.Duration("timeout", 45*time.Minute, "deadline of one chunk")
	target := flag.Duration("chunk", 0, "target duration of one chunk (default: derived from the total and --jobs)")
	flag.Parse()
	if err := mainErr(*jobs, *changed, *base, *run, *race, *list, *lean, *timeout, *target, flag.Args()); err != nil {
		fmt.Fprintln(os.Stderr, "localtest:", err)
		os.Exit(1)
	}
}

func mainErr(jobs int, changed bool, base, run string, race, list, lean bool, timeout, target time.Duration, patterns []string) error {
	root, err := output("", "git", "rev-parse", "--show-toplevel")
	if err != nil {
		return err
	}
	root = strings.TrimSpace(root)
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}
	all, err := listPackages(root, []string{"./..."})
	if err != nil {
		return err
	}
	requested, err := listPackages(root, patterns)
	if err != nil {
		return err
	}
	var filter *regexp.Regexp
	if run != "" {
		if filter, err = regexp.Compile(run); err != nil {
			return err
		}
	}

	// selection maps an import path to nil (every test) or to a set of names.
	selection := map[string]map[string]bool{}
	var oakDirs []string
	for _, p := range requested {
		if p.hasTests() {
			selection[p.ImportPath] = nil
		}
	}
	if changed {
		files, err := changedFiles(root, base)
		if err != nil {
			return err
		}
		plan, err := selectAffected(root, all, files)
		if err != nil {
			return err
		}
		for _, note := range plan.notes {
			fmt.Println(note)
		}
		for path := range selection {
			names, ok := plan.tests[path]
			if !ok {
				delete(selection, path)
			} else {
				selection[path] = names
			}
		}
		lean = lean || plan.lean
		oakDirs = plan.oak
	}

	cache, err := cacheDir(root)
	if err != nil {
		return err
	}
	timings := loadTimings(filepath.Join(cache, "timings.json"))

	var selected []*goPackage
	for _, p := range requested {
		if _, ok := selection[p.ImportPath]; ok {
			selected = append(selected, p)
		}
	}
	binaries := filepath.Join(cache, "bin")
	if race {
		binaries += "-race"
	}
	if len(selected) > 0 {
		fmt.Printf("building %d test binaries\n", len(selected))
		if err := buildBinaries(root, binaries, race, jobs, selected); err != nil {
			return err
		}
	}

	var tests []unit
	total := 0.0
	for _, p := range selected {
		binary := binaryPath(binaries, p)
		if _, err := os.Stat(binary); err != nil {
			continue // a package whose test files hold no tests builds no binary
		}
		names, err := inventory(binary, p.Dir)
		if err != nil {
			return fmt.Errorf("%s: %w", p.ImportPath, err)
		}
		for _, name := range names {
			if only := selection[p.ImportPath]; only != nil && !only[name] {
				continue
			}
			if filter != nil && !filter.MatchString(name) {
				continue
			}
			weight, known := timings[p.ImportPath+"."+name]
			if !known {
				weight = 2
			}
			tests = append(tests, unit{p, binary, name, weight})
			total += weight
		}
	}
	if target == 0 {
		target = time.Duration(total/float64(jobs*4)) * time.Second
		target = min(max(target, 20*time.Second), 3*time.Minute)
	}
	chunks := pack(tests, target.Seconds())
	if lean {
		chunks = append(chunks, &chunk{command: []string{"lake", "build"}, dir: filepath.Join(root, "spec", "lean"), estimate: 600})
	}
	if len(oakDirs) > 0 && !list {
		oak := filepath.Join(cache, "oak")
		if _, err := output(root, "go", "build", "-o", oak, "."); err != nil {
			return err
		}
		for _, dir := range oakDirs {
			chunks = append(chunks, &chunk{command: []string{oak, oakVerb(filepath.Join(root, dir)), dir}, dir: root, estimate: 30})
		}
	}
	sort.SliceStable(chunks, func(i, j int) bool { return chunks[i].estimate > chunks[j].estimate })

	fmt.Printf("%d tests in %d chunks, %d at a time; estimated %s of test time\n",
		len(tests), len(chunks), jobs, time.Duration(total)*time.Second)
	if list {
		for _, c := range chunks {
			fmt.Printf("  %-40s %4d tests  ~%s\n", c.label(root), len(c.tests), time.Duration(c.estimate)*time.Second)
		}
		return nil
	}
	if len(chunks) == 0 {
		fmt.Println("nothing to run")
		return nil
	}

	logs := filepath.Join(cache, "logs")
	os.RemoveAll(logs)
	if err := os.MkdirAll(logs, 0o755); err != nil {
		return err
	}
	started := time.Now()
	results := runChunks(chunks, jobs, timeout, logs, root)
	failures, passed := 0, 0
	for _, r := range results {
		for name, seconds := range r.seconds {
			timings[r.chunk.pkg.ImportPath+"."+name] = seconds
		}
		passed += len(r.seconds) - len(r.failed)
		if len(r.failed)+len(r.unfinished) == 0 && r.err == nil {
			continue
		}
		failures++
		fmt.Printf("\nFAIL %s (log: %s)\n", r.chunk.label(root), r.log)
		for _, name := range r.failed {
			fmt.Printf("  failed:       %s\n", name)
		}
		for _, name := range r.unfinished {
			fmt.Printf("  did not finish: %s\n", name)
		}
		if r.err != nil && len(r.failed) == 0 {
			fmt.Printf("  %v\n", r.err)
		}
	}
	if err := saveTimings(filepath.Join(cache, "timings.json"), timings); err != nil {
		return err
	}
	fmt.Printf("\n%d chunks, %d failed; %d tests passed or skipped; wall time %s\n", len(results), failures, passed, time.Since(started).Round(time.Second))
	if failures > 0 {
		return errors.New("tests failed")
	}
	return nil
}

func (c *chunk) label(root string) string {
	if c.command != nil {
		return filepath.Base(c.command[0]) + " " + strings.Join(c.command[1:], " ")
	}
	rel, _ := filepath.Rel(root, c.pkg.Dir)
	if len(c.tests) == 1 {
		return rel + " " + c.tests[0]
	}
	return fmt.Sprintf("%s %s..%s", rel, c.tests[0], c.tests[len(c.tests)-1])
}

type unit struct {
	pkg    *goPackage
	binary string
	name   string
	weight float64
}

// pack groups each package's tests into chunks of about target seconds,
// first-fit over the tests in decreasing duration. A test longer than the
// target runs alone.
func pack(tests []unit, target float64) []*chunk {
	sort.SliceStable(tests, func(i, j int) bool { return tests[i].weight > tests[j].weight })
	open := map[string][]*chunk{}
	var chunks []*chunk
	for _, t := range tests {
		var into *chunk
		for _, c := range open[t.pkg.ImportPath] {
			if c.estimate+t.weight <= target {
				into = c
				break
			}
		}
		if into == nil {
			into = &chunk{pkg: t.pkg, binary: t.binary, dir: t.pkg.Dir}
			open[t.pkg.ImportPath] = append(open[t.pkg.ImportPath], into)
			chunks = append(chunks, into)
		}
		into.tests = append(into.tests, t.name)
		into.estimate += t.weight
	}
	for _, c := range chunks {
		sort.Strings(c.tests)
	}
	return chunks
}

func runChunks(chunks []*chunk, jobs int, timeout time.Duration, logs, root string) []*result {
	queue := make(chan int)
	results := make([]*result, len(chunks))
	var wg sync.WaitGroup
	var mu sync.Mutex
	done := 0
	for range jobs {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range queue {
				r := runChunk(chunks[i], timeout, filepath.Join(logs, fmt.Sprintf("%03d.log", i)))
				mu.Lock()
				results[i] = r
				done++
				status := "ok  "
				if r.err != nil || len(r.failed)+len(r.unfinished) > 0 {
					status = "FAIL"
				}
				fmt.Printf("[%d/%d] %s %s (%s)\n", done, len(chunks), status, chunks[i].label(root), r.elapsed.Round(time.Second))
				mu.Unlock()
			}
		}()
	}
	for i := range chunks {
		queue <- i
	}
	close(queue)
	wg.Wait()
	return results
}

func runChunk(c *chunk, timeout time.Duration, log string) *result {
	r := &result{chunk: c, log: log, seconds: map[string]float64{}}
	var cmd *exec.Cmd
	if c.command != nil {
		cmd = exec.Command(c.command[0], c.command[1:]...)
	} else {
		quoted := make([]string, len(c.tests))
		for i, name := range c.tests {
			quoted[i] = regexp.QuoteMeta(name)
		}
		cmd = exec.Command(c.binary, "-test.v", "-test.timeout", timeout.String(),
			"-test.run", "^("+strings.Join(quoted, "|")+")$")
	}
	cmd.Dir = c.dir
	file, err := os.Create(log)
	if err != nil {
		r.err = err
		return r
	}
	defer file.Close()
	cmd.Stdout, cmd.Stderr = file, file
	started := time.Now()
	r.err = cmd.Run()
	r.elapsed = time.Since(started)
	if c.command != nil {
		return r
	}
	text, _ := os.ReadFile(log)
	r.failed, r.unfinished = parseLog(text, r.seconds)
	if r.err == nil {
		// A test the binary never reported did not run; that is a failure
		// of the selection, not a pass.
		for _, name := range c.tests {
			if _, ok := r.seconds[name]; !ok {
				r.unfinished = append(r.unfinished, name)
			}
		}
	}
	return r
}

// parseLog reads `go test -v` output: the duration of every top-level test
// that reported, the ones that failed, and the ones that started and never
// reported (a panic or the deadline ended the process).
func parseLog(text []byte, seconds map[string]float64) (failed, unfinished []string) {
	started := map[string]bool{}
	scanner := bufio.NewScanner(bytes.NewReader(text))
	scanner.Buffer(make([]byte, 1<<20), 1<<26)
	for scanner.Scan() {
		line := scanner.Text()
		if m := runLine.FindStringSubmatch(line); m != nil && !strings.Contains(m[1], "/") {
			started[m[1]] = true
		} else if m := resultLine.FindStringSubmatch(line); m != nil {
			var s float64
			fmt.Sscanf(m[3], "%g", &s)
			seconds[m[2]] = s
			delete(started, m[2])
			if m[1] == "FAIL" {
				failed = append(failed, m[2])
			}
		}
	}
	for name := range started {
		unfinished = append(unfinished, name)
	}
	sort.Strings(failed)
	sort.Strings(unfinished)
	return failed, unfinished
}

func listPackages(root string, patterns []string) ([]*goPackage, error) {
	args := append([]string{"list", "-json=ImportPath,Dir,Deps,TestImports,XTestImports,GoFiles,TestGoFiles,XTestGoFiles,EmbedFiles,TestEmbedFiles,XTestEmbedFiles"}, patterns...)
	text, err := output(root, "go", args...)
	if err != nil {
		return nil, err
	}
	var packages []*goPackage
	decoder := json.NewDecoder(strings.NewReader(text))
	for decoder.More() {
		p := &goPackage{}
		if err := decoder.Decode(p); err != nil {
			return nil, err
		}
		packages = append(packages, p)
	}
	return packages, nil
}

// binaryPath names a package's test binary by its whole import path, so two
// packages with the same last element do not collide.
func binaryPath(dir string, p *goPackage) string {
	return filepath.Join(dir, strings.NewReplacer("/", "_", ".", "_").Replace(p.ImportPath)+".test")
}

// buildBinaries compiles every selected package's test binary into dir,
// jobs at a time. The Go build cache makes a repeat cheap.
func buildBinaries(root, dir string, race bool, jobs int, packages []*goPackage) error {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	queue := make(chan *goPackage)
	failures := make(chan error, len(packages))
	var wg sync.WaitGroup
	for range jobs {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for p := range queue {
				binary := binaryPath(dir, p)
				os.Remove(binary)
				args := []string{"test", "-c", "-o", binary}
				if race {
					args = append(args, "-race")
				}
				if _, err := output(root, "go", append(args, p.ImportPath)...); err != nil {
					failures <- err
				}
			}
		}()
	}
	for _, p := range packages {
		queue <- p
	}
	close(queue)
	wg.Wait()
	close(failures)
	return <-failures
}

func inventory(binary, dir string) ([]string, error) {
	text, err := output(dir, binary, "-test.list", "^(Test|Example|Fuzz)")
	if err != nil {
		return nil, err
	}
	var names []string
	for _, line := range strings.Split(text, "\n") {
		if strings.HasPrefix(line, "Test") || strings.HasPrefix(line, "Example") || strings.HasPrefix(line, "Fuzz") {
			names = append(names, strings.TrimSpace(line))
		}
	}
	return names, nil
}

// cacheDir is outside the repository so a run leaves the tree clean. It is
// keyed by the checkout's path: worktrees keep separate binaries and logs.
func cacheDir(root string) (string, error) {
	base, err := os.UserCacheDir()
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256([]byte(root))
	dir := filepath.Join(base, "oak-localtest", fmt.Sprintf("%x", sum[:6]))
	return dir, os.MkdirAll(dir, 0o755)
}

func loadTimings(path string) map[string]float64 {
	timings := map[string]float64{}
	if text, err := os.ReadFile(path); err == nil {
		json.Unmarshal(text, &timings)
	}
	return timings
}

func saveTimings(path string, timings map[string]float64) error {
	text, err := json.MarshalIndent(timings, "", " ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, text, 0o644)
}

func output(dir, name string, args ...string) (string, error) {
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	text, err := cmd.Output()
	if err != nil {
		return "", fmt.Errorf("%s %s: %v\n%s", name, strings.Join(args, " "), err, stderr.String())
	}
	return string(text), nil
}

// oakVerb is the oak command that checks an example directory: `test` when
// it holds Oak tests, `vet` when it is a program only (`oak test` exits 2
// with "no matching Oak tests" there, which is not a failure of the change).
func oakVerb(dir string) string {
	verb := "vet"
	_ = filepath.WalkDir(dir, func(path string, d os.DirEntry, err error) error {
		if err == nil && !d.IsDir() && strings.HasSuffix(path, "_test.oak") {
			verb = "test"
			return filepath.SkipAll
		}
		return nil
	})
	return verb
}
