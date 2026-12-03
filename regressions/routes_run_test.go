//go:build unix

package regressions

import (
	"context"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

// envRoutes turns the comparison of a file with its directory on.
const envRoutes = "OAK_REGRESSIONS_ROUTES"

// routeDiagnostic is one line `oak vet` prints for a diagnostic: its
// severity, its code, and the word before its message when that ends in a
// colon, which is its place when it is one. routePlace reads a place:
// `main.oak:3:5`, `3:5`, or a file alone.
var (
	routeDiagnostic = regexp.MustCompile(`(?m)^(error|warning|info)\[(OAK-[A-Z]+[0-9]+)\]: (?:(\S+): )?`)
	routePlace      = regexp.MustCompile(`^(?:(.*):)?([0-9]+):([0-9]+)$`)
	routeFile       = regexp.MustCompile(`\.(?:oak|oakasm|mod)$`)
)

// TestRoutes gives every program of the result differential to `oak vet`
// twice, as its file and as a directory that holds only that file under
// its own name, and holds the two to one answer: both accept the program
// or both refuse it, and every diagnostic of the one is a diagnostic of
// the other, with its code, at its line and column and in the same file.
//
// A file given alone is the root package of one file
// (docs/spec/83-modules.md section 2; docs/spec/115-tooling.md section 1),
// so the two are one program. The twins hold what is built to that
// (twins/README.md, `directory-of-one`): a program that builds gives the
// recorded result as a directory too. This holds the rest, which is most
// of what the compiler says about a program: the refusals, each with its
// code and its place, and what `oak vet` records for a program it accepts.
// It runs on request, since it starts the compiler some 2,600 times:
//
//	OAK_REGRESSIONS_ROUTES=1 go test ./regressions -run TestRoutes -count=1 -timeout 60m
//
// A program that stands in a module is copied with its module, as a twin
// is, and its directory there is the directory it is given as.
func TestRoutes(t *testing.T) {
	switch mode := os.Getenv(envRoutes); mode {
	case "":
		t.Skipf("the comparison of each program as a file and as its directory takes minutes and runs on request: set %s=1", envRoutes)
	case "1":
	default:
		t.Fatalf("%s=%q: 1 gives each program to `oak vet` as a file and as its directory", envRoutes, mode)
	}
	jobs := defaultJobs
	if text := os.Getenv(envJobs); text != "" {
		n, err := strconv.Atoi(text)
		if err != nil || n < 1 {
			t.Fatalf("%s=%q is not a number of programs to check at a time, such as %d", envJobs, text, defaultJobs)
		}
		jobs = n
	}
	programs, err := DifferentialPrograms(".")
	if err != nil {
		t.Fatal(err)
	}
	h := newHarness(t)
	h.isolateModules(t)
	r := &twinRun{d: &differential{h: h, slots: make(chan struct{}, jobs)}}
	var mu sync.Mutex
	compared, accepted, skipped := 0, 0, 0
	t.Cleanup(func() {
		t.Logf("%d programs given to `oak vet` as a file and as a directory: %d accepted on both, %d refused on both; %d not compared", compared, accepted, compared-accepted, skipped)
	})
	for index, program := range programs {
		t.Run(differentialName(program), func(t *testing.T) {
			t.Parallel()
			r.d.slots <- struct{}{}
			defer func() { <-r.d.slots }()
			module, why, err := twinModuleOf(".", program)
			if err != nil {
				t.Fatal(err)
			}
			if why == "" && module != nil {
				why = routeBeside(program)
			}
			if why != "" {
				mu.Lock()
				skipped++
				mu.Unlock()
				t.Skipf("not compared: %s", why)
			}
			source, err := os.ReadFile(filepath.FromSlash(program))
			if err != nil {
				t.Fatal(err)
			}
			item := twinWork{program: program, source: string(source), module: module}
			work := filepath.Join(h.root, "routes", fmt.Sprintf("%04d-%s", index, strings.ReplaceAll(differentialName(program), "/", "__")))
			if os.Getenv(envKeep) == "" {
				defer os.RemoveAll(work)
			}
			var said, logs [2]string
			for i, made := range []twin{{Source: item.source}, {Source: item.source, Directory: true}} {
				said[i], logs[i], err = r.vet(t.Context(), filepath.Join(work, []string{"file", "directory"}[i]), item, made)
				if err != nil {
					t.Fatalf("no result for the program as a %s: %v%s\nThe machine or the test decided this, not the program. Run it again: %s=1 go test ./regressions -run '^TestRoutes$/^%s$' -count=1",
						[]string{"file", "directory"}[i], err, shown(logs[i]), envRoutes, strings.ReplaceAll(differentialName(program), "/", "$/^"))
				}
			}
			mu.Lock()
			compared++
			if said[0] == "accepted" && said[1] == "accepted" {
				accepted++
			}
			mu.Unlock()
			if said[0] != said[1] {
				t.Errorf("`oak vet` says one thing of the file and another of the directory that holds only it\n  the file:\n%s\n  the directory:\n%s\nA file given alone is the root package of one file (docs/spec/83-modules.md section 2): the two are one program.\n  oak vet of the file printed:%s\n  oak vet of the directory printed:%s",
					indent(indent(said[0])), indent(indent(said[1])), shown(logs[0]), shown(logs[1]))
			}
		})
	}
}

// routeBeside says why a program that stands in a module is not compared
// with its directory: the directory holds another source, and is another
// program.
func routeBeside(program string) string {
	entries, err := os.ReadDir(filepath.Dir(filepath.FromSlash(program)))
	if err != nil {
		return err.Error()
	}
	for _, entry := range entries {
		if name := entry.Name(); !entry.IsDir() && strings.HasSuffix(name, ".oak") && name != path.Base(program) {
			return "its directory in the module holds " + name + " too, and is another program"
		}
	}
	return ""
}

// vet lays a program out as a twin is laid out, the file or the directory
// of it, and gives it to `oak vet`. said is the verdict in a form two
// ways of giving one program are compared in: "accepted" or "refused",
// and below it each diagnostic the command printed, in the order of
// their places: the severity, the code, the file by its last element and
// the line and column. An error means there is no result.
func (r *twinRun) vet(ctx context.Context, work string, item twinWork, made twin) (said, log string, err error) {
	if err := os.RemoveAll(work); err != nil {
		return "", "", err
	}
	run := filepath.Join(work, "run")
	if err := os.MkdirAll(run, 0o755); err != nil {
		return "", "", err
	}
	target, err := r.lay(filepath.Join(work, "source"), item, made)
	if err != nil {
		return "", "", err
	}
	var vet ran
	for _, limit := range buildLimits {
		vet = r.d.within(ctx, limit, run, nil, r.d.h.oak, "vet", target)
		if !stopped(vet) || ctx.Err() != nil {
			break
		}
	}
	log = vet.output()
	switch {
	case ctx.Err() != nil:
		return "", log, fmt.Errorf("the test was stopped during `oak vet`: %v", context.Cause(ctx))
	case vet.err != nil:
		return "", log, fmt.Errorf("`oak vet` did not start: %v", vet.err)
	case stopped(vet):
		return "", log, fmt.Errorf("`oak vet` was stopped at each of its %d time limits, the last of them %s: %s", len(buildLimits), buildLimits[len(buildLimits)-1].Round(time.Second), describe(vet))
	case vet.signal != 0 || vet.exit > 1:
		// A signal, a usage error (2) and an internal error (70;
		// docs/spec/15-diagnostics.md section 13.1) are no verdict, and are
		// compared as what they are.
		return "no verdict: " + describe(vet), log, nil
	}
	said = "accepted"
	if vet.exit == 1 {
		said = "refused"
	}
	var lines []string
	for _, match := range routeDiagnostic.FindAllStringSubmatch(log, -1) {
		file, line, column := "", "", ""
		if place := routePlace.FindStringSubmatch(match[3]); place != nil {
			file, line, column = place[1], place[2], place[3]
		} else if routeFile.MatchString(match[3]) {
			file = match[3]
		}
		// A file is named by the path it was given under for a file and
		// by its absolute path for a directory
		// (docs/spec/15-diagnostics.md section 2): its last element is
		// what the two have in common. A file of the standard library is
		// named `<stdlib>/file` on both.
		if file != "" && !strings.HasPrefix(file, "<") {
			file = path.Base(filepath.ToSlash(file))
		}
		lines = append(lines, fmt.Sprintf("%s %s %s:%s:%s", match[1], match[2], file, line, column))
	}
	slices.Sort(lines)
	if len(lines) != 0 {
		said += "\n" + strings.Join(lines, "\n")
	}
	return said, log, nil
}
