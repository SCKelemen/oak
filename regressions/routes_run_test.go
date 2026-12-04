//go:build unix

package regressions

import (
	"context"
	"fmt"
	"io/fs"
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

// envRoutes widens the comparison of a file with its directory from the
// cases of the corpus to every program of the suites.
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

// TestRoutes gives a program to `oak vet` twice, as its file and as a
// directory that holds only that file under its own name, and holds the
// two to one answer: both accept the program or both refuse it, and every
// diagnostic of the one is a diagnostic of the other, with its code, at
// its line and column and in the same file.
//
// A file given alone is the root package of one file
// (docs/spec/83-modules.md section 2; docs/spec/115-tooling.md section 1),
// so the two are one program. The twins hold what is built to that
// (twins/README.md, `directory-of-one`): a program that builds gives the
// recorded result as a directory too. This holds the rest, which is most
// of what the compiler says about a program: the refusals, each with its
// code and its place, and what `oak vet` records for a program it accepts.
//
// By default the programs are the cases of the corpus, so a case that is
// added is compared the day it is added: some 860 starts of the compiler,
// twenty seconds on a busy host.
// On request they are every program of the result differential, and the
// one-file programs of three directories of the tree beside this one,
// which the road map names for this comparison
// (docs/notes/v1-roadmap-2026-12, tools-cli, row T2): `golden`,
// `compiler/testdata/syntax` and `examples`. That is some 3,200 starts,
// a minute to five by how busy the host is:
//
//	OAK_REGRESSIONS_ROUTES=1 go test ./regressions -run TestRoutes -count=1 -timeout 60m
//
// A program that stands in a module is copied with its module, as a twin
// is, and its directory there is the directory it is given as.
func TestRoutes(t *testing.T) {
	every := false
	switch mode := os.Getenv(envRoutes); mode {
	case "":
	case "1":
		every = true
	default:
		t.Fatalf("%s=%q: 1 gives every program of the suites to `oak vet` as a file and as its directory, and not the cases of the corpus alone", envRoutes, mode)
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
	if every {
		beside, err := routeTreePrograms("..")
		if err != nil {
			t.Fatal(err)
		}
		programs = append(programs, beside...)
	} else {
		programs = slices.DeleteFunc(programs, func(program string) bool {
			return !strings.HasPrefix(program, CasesDir+"/")
		})
	}
	h := newHarness(t)
	h.isolateModules(t)
	r := &twinRun{d: &differential{h: h, slots: make(chan struct{}, jobs)}}
	var mu sync.Mutex
	compared, accepted, skipped := 0, 0, 0
	t.Cleanup(func() {
		rest := ""
		if !every {
			rest = fmt.Sprintf("; these are the cases of the corpus, and %s=1 compares the programs of the result differential, of golden, of compiler/testdata/syntax and of examples too", envRoutes)
		}
		t.Logf("%d programs given to `oak vet` as a file and as a directory: %d accepted on both, %d refused on both; %d not compared%s", compared, accepted, compared-accepted, skipped, rest)
	})
	for index, program := range programs {
		t.Run(routeName(program), func(t *testing.T) {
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
			if why == "" && strings.HasSuffix(program, "_test.oak") {
				why = "a `*_test.oak` file belongs to its package in a test build alone (docs/spec/83-modules.md section 2): the directory that holds only it is no package for `oak vet`"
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
			work := filepath.Join(h.root, "routes", fmt.Sprintf("%04d-%s", index, strings.ReplaceAll(routeName(program), "/", "__")))
			if os.Getenv(envKeep) == "" {
				defer os.RemoveAll(work)
			}
			var said, logs [2]string
			for i, made := range []twin{{Source: item.source}, {Source: item.source, Directory: true}} {
				said[i], logs[i], err = r.vet(t.Context(), filepath.Join(work, []string{"file", "directory"}[i]), item, made)
				if err != nil {
					t.Fatalf("no result for the program as a %s: %v%s\nThe machine or the test decided this, not the program. Run it again: %s=1 go test ./regressions -run '^TestRoutes$/^%s$' -count=1",
						[]string{"file", "directory"}[i], err, shown(logs[i]), envRoutes, strings.ReplaceAll(routeName(program), "/", "$/^"))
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

// routeName is the name of a program's subtest: that of the result
// differential for one of its programs, and `tree/` and the path from the
// repository's root for a program of another directory of the tree.
func routeName(program string) string {
	if inside, isTree := strings.CutPrefix(program, "../"); isTree {
		return "tree/" + strings.TrimSuffix(inside, ".oak")
	}
	return differentialName(program)
}

// routeTreePrograms lists the one-file programs of `golden`,
// `compiler/testdata/syntax` and `examples`, as paths from this package's
// directory; root is the repository's root from there. A file of `golden`
// or of the syntax corpus is a program by itself. A file of `examples` is
// one when it stands directly in `examples` or is the only source of its
// directory: the other directories there are packages of several files.
func routeTreePrograms(root string) ([]string, error) {
	var programs []string
	for _, set := range []string{"golden", "compiler/testdata/syntax", "examples"} {
		top := filepath.Join(root, filepath.FromSlash(set))
		err := filepath.WalkDir(top, func(file string, entry fs.DirEntry, err error) error {
			if err != nil || entry.IsDir() || !strings.HasSuffix(file, ".oak") {
				return err
			}
			if set == "examples" && filepath.Dir(file) != top {
				entries, err := os.ReadDir(filepath.Dir(file))
				if err != nil {
					return err
				}
				for _, other := range entries {
					if name := other.Name(); !other.IsDir() && strings.HasSuffix(name, ".oak") && name != filepath.Base(file) {
						return nil
					}
				}
			}
			programs = append(programs, filepath.ToSlash(file))
			return nil
		})
		if err != nil {
			return nil, err
		}
	}
	slices.Sort(programs)
	return programs, nil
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
