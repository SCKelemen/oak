package regressions

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// The result differential (differential/README.md) is a change detector. For
// each program of a list it records what the compiler under test does
// today: whether the program builds, how the built program ends, and what
// it prints. It does not say that any of that is right; the corpus says
// what is right. What it holds is that nothing changes unseen.

const (
	// DifferentialDir holds the reviewers' programs, in directories that
	// keep their set and path, and ExpectedFile the recorded results; both
	// are relative to this package's directory, as every Result.Path is.
	DifferentialDir = "differential"
	ExpectedFile    = DifferentialDir + "/expected.tsv"
	// CasesDir is the corpus. Its cases are programs of the differential by
	// reference: the expected file names them where they are.
	CasesDir = "cases"
)

// The statuses of a program.
const (
	// StatusBuilt: `oak build` wrote an executable.
	StatusBuilt = "built"
	// StatusRefusedOak: the compiler refused the program with diagnostics
	// of its own.
	StatusRefusedOak = "refused-oak"
	// StatusRefusedC: the compiler accepted the program, and the C
	// compiler or its linker refused the C emitted for it. No program may
	// have this status, whatever the expected file says: the emitted C of
	// a program Oak accepts compiles (road map gate G12).
	StatusRefusedC = "refused-c"
)

// How a built program ended, where that is not an exit status from 0 to
// 255 or a signal ("signal:SIGSEGV").
const (
	// EndTrap: Oak's trap, as the corpus tells one (SIGTRAP or SIGILL).
	EndTrap = "trap"
	// EndTimeout: the program was still running at the time limit.
	EndTimeout = "timeout"
	// NotRun fills the exit and digest columns of a program that was not
	// built.
	NotRun = "-"
)

// DigestBytes is how much of a program's standard output the digest covers.
const DigestBytes = 4096

// Result is what the compiler under test does with one program: a line of
// the expected file.
type Result struct {
	// Path is the program's source file, relative to this package's
	// directory, with slashes: "differential/verify-language/bo/p32.oak",
	// "cases/c-backend/01-store-index-once.oak".
	Path string
	// Status is StatusBuilt, StatusRefusedOak or StatusRefusedC.
	Status string
	// Exit is how the built program ended: an exit status, EndTrap,
	// EndTimeout or "signal:" and a name. NotRun unless Status is
	// StatusBuilt.
	Exit string
	// Digest is OutputDigest of the built program's standard output.
	// NotRun unless Status is StatusBuilt.
	Digest string
}

// String renders the result without its path, for messages.
func (r Result) String() string {
	switch {
	case r.Status != StatusBuilt:
		return r.Status
	case r.Exit == EndTrap || r.Exit == EndTimeout || strings.HasPrefix(r.Exit, "signal:"):
		return fmt.Sprintf("%s, %s, output %s", r.Status, r.Exit, r.Digest)
	}
	return fmt.Sprintf("%s, exit %s, output %s", r.Status, r.Exit, r.Digest)
}

// Line renders the result as its line of the expected file.
func (r Result) Line() string {
	return strings.Join([]string{r.Path, r.Status, r.Exit, r.Digest}, "\t")
}

// OutputDigest is the digest the expected file holds for a program's
// standard output: the first ten hexadecimal digits of the SHA-256 of its
// first DigestBytes bytes.
func OutputDigest(stdout []byte) string {
	sum := sha256.Sum256(stdout[:min(len(stdout), DigestBytes)])
	return hex.EncodeToString(sum[:])[:10]
}

// cCompilationFailed is the line the `oak` command ends a build with when
// the C compiler or its linker exits with an error (cbuild.go): "oak build:
// C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1".
var cCompilationFailed = regexp.MustCompile(`(?m)^.*\bC compilation for \S+ failed \(`)

// RefusalStatus says who refused a program, from what a failed `oak build`
// printed: the C compiler when the command says so, the compiler otherwise.
func RefusalStatus(output string) string {
	if cCompilationFailed.MatchString(output) {
		return StatusRefusedC
	}
	return StatusRefusedOak
}

// Expected is the expected file: the results recorded for the tip of the
// development branch, and the host they were recorded on.
type Expected struct {
	// Host is the platform of the recording, as GOOS/GOARCH.
	Host string
	// Results are the lines, in the order of their paths.
	Results []Result
	byPath  map[string]Result
}

// Result returns the line recorded for path.
func (e Expected) Result(path string) (Result, bool) {
	result, ok := e.byPath[path]
	return result, ok
}

var (
	expectedHost   = regexp.MustCompile(`^# host: ([a-z0-9]+/[a-z0-9]+)$`)
	expectedDigest = regexp.MustCompile(`^[0-9a-f]{10}$`)
	expectedSignal = regexp.MustCompile(`^signal:(SIG[A-Z0-9]+|[0-9]+)$`)
)

// ParseExpected reads the expected file: `#` comments, of which one names
// the host, and one line of four tab-separated fields for each program, in
// the order of the paths. The order is part of the format, so that two
// recordings differ only in the lines whose programs changed.
func ParseExpected(text []byte) (Expected, error) {
	expected := Expected{byPath: map[string]Result{}}
	scanner := bufio.NewScanner(bytes.NewReader(text))
	for line := 1; scanner.Scan(); line++ {
		fail := func(format string, args ...any) (Expected, error) {
			return Expected{}, fmt.Errorf("%s line %d: %s", ExpectedFile, line, fmt.Sprintf(format, args...))
		}
		text := scanner.Text()
		if text == "" {
			continue
		}
		if strings.HasPrefix(text, "#") {
			if match := expectedHost.FindStringSubmatch(text); match != nil {
				if expected.Host != "" {
					return fail("the host is stated twice")
				}
				expected.Host = match[1]
			}
			continue
		}
		fields := strings.Split(text, "\t")
		if len(fields) != 4 {
			return fail("want `path<TAB>status<TAB>exit<TAB>digest`, got %q", text)
		}
		result := Result{Path: fields[0], Status: fields[1], Exit: fields[2], Digest: fields[3]}
		if err := result.check(); err != nil {
			return fail("%v", err)
		}
		if n := len(expected.Results); n > 0 && expected.Results[n-1].Path >= result.Path {
			return fail("%s does not come after %s: the lines are in the order of their paths, each path once", result.Path, expected.Results[n-1].Path)
		}
		expected.Results = append(expected.Results, result)
		expected.byPath[result.Path] = result
	}
	if err := scanner.Err(); err != nil {
		return Expected{}, fmt.Errorf("%s: %w", ExpectedFile, err)
	}
	if expected.Host == "" {
		return Expected{}, fmt.Errorf("%s: no `# host: <os>/<arch>` line says where the results were recorded", ExpectedFile)
	}
	return expected, nil
}

// check reports a result that is not a line the test could have written.
func (r Result) check() error {
	if !strings.HasSuffix(r.Path, ".oak") || path.Clean(r.Path) != r.Path ||
		!(strings.HasPrefix(r.Path, DifferentialDir+"/") || strings.HasPrefix(r.Path, CasesDir+"/")) {
		return fmt.Errorf("path %q is not an .oak file under %s/ or %s/", r.Path, DifferentialDir, CasesDir)
	}
	switch r.Status {
	case StatusBuilt:
		status, err := strconv.Atoi(r.Exit)
		isStatus := err == nil && status >= 0 && status <= 255 && strconv.Itoa(status) == r.Exit
		if !isStatus && r.Exit != EndTrap && r.Exit != EndTimeout && !expectedSignal.MatchString(r.Exit) {
			return fmt.Errorf("%s: exit %q is not a status from 0 to 255, %s, %s or signal:<name>", r.Path, r.Exit, EndTrap, EndTimeout)
		}
		if !expectedDigest.MatchString(r.Digest) {
			return fmt.Errorf("%s: digest %q is not ten hexadecimal digits", r.Path, r.Digest)
		}
	case StatusRefusedOak, StatusRefusedC:
		if r.Exit != NotRun || r.Digest != NotRun {
			return fmt.Errorf("%s: a program that was not built has %s for its exit and its digest, got %q and %q", r.Path, NotRun, r.Exit, r.Digest)
		}
	default:
		return fmt.Errorf("%s: status %q is not %s, %s or %s", r.Path, r.Status, StatusBuilt, StatusRefusedOak, StatusRefusedC)
	}
	return nil
}

// FormatExpected renders the expected file for results recorded on host:
// the header, then the lines in the order of their paths.
func FormatExpected(host string, results []Result) []byte {
	var out bytes.Buffer
	fmt.Fprintf(&out, `# What the compiler does today with each program of the result differential
# (differential/README.md): whether it builds, how the built program ends,
# and a digest of the first %d bytes it prints. This file does not say that
# a result is right. It is written by
#
#   OAK_REGRESSIONS_DIFFERENTIAL=update go test ./regressions -run TestDifferential -count=1 -timeout 60m
#
# and never by hand. A pull request that changes a line says why, for each
# program.
#
# host: %s
#
# path	status	exit	digest
`, DigestBytes, host)
	sorted := slices.Clone(results)
	slices.SortFunc(sorted, func(a, b Result) int { return strings.Compare(a.Path, b.Path) })
	for _, result := range sorted {
		out.WriteString(result.Line())
		out.WriteByte('\n')
	}
	return out.Bytes()
}

// Record is what the expected file holds after a run that observed some of
// the programs: the line of a program that ran is what was observed, the
// line of a program that did not run (a -run pattern left it out, or it
// gave no result) is kept, and the line of a path that is not among the
// programs any more is dropped. added and changed count the new lines and
// the lines that differ from the old ones.
func (e Expected) Record(programs []string, observed map[string]Result) (results []Result, added, changed int) {
	for _, program := range programs {
		was, recorded := e.Result(program)
		now, ran := observed[program]
		switch {
		case ran && !recorded:
			added++
			results = append(results, now)
		case ran:
			if now != was {
				changed++
			}
			results = append(results, now)
		case recorded:
			results = append(results, was)
		}
	}
	return results, added, changed
}

// DifferentialPrograms lists the programs of the differential under dir,
// this package's directory, as paths relative to it, in order: every .oak
// file under DifferentialDir that is not a library package of a module
// there, and every case of the corpus.
func DifferentialPrograms(dir string) ([]string, error) {
	var programs []string
	for _, root := range []string{DifferentialDir, CasesDir} {
		err := filepath.WalkDir(filepath.Join(dir, root), func(file string, entry fs.DirEntry, err error) error {
			if err != nil || entry.IsDir() || !strings.HasSuffix(file, ".oak") {
				return err
			}
			rel, err := filepath.Rel(dir, file)
			if err != nil {
				return err
			}
			if root == DifferentialDir {
				library, err := isLibraryPackage(filepath.Join(dir, root), file)
				if err != nil || library {
					return err
				}
			}
			programs = append(programs, filepath.ToSlash(rel))
			return nil
		})
		if err != nil {
			return nil, err
		}
	}
	slices.Sort(programs)
	return programs, nil
}

var packageClause = regexp.MustCompile(`^package\s+([A-Za-z_][A-Za-z0-9_]*)`)

// isLibraryPackage reports whether file, under root, is a package that a
// program of its module imports and not a program itself: it has a package
// clause that names something other than main, and a directory at or above
// it, below root, holds an oak.mod. Fourteen such packages stand beside
// sixteen of the reviewers' programs.
func isLibraryPackage(root, file string) (bool, error) {
	source, err := os.ReadFile(file)
	if err != nil {
		return false, err
	}
	if !DeclaresLibraryPackage(source) {
		return false, nil
	}
	for dir := filepath.Dir(file); strings.HasPrefix(dir, root+string(filepath.Separator)); dir = filepath.Dir(dir) {
		if _, err := os.Stat(filepath.Join(dir, "oak.mod")); err == nil {
			return true, nil
		}
	}
	return false, nil
}

// DeclaresLibraryPackage reports whether the first line of source that is
// neither blank nor a comment is a package clause for a package other than
// main.
func DeclaresLibraryPackage(source []byte) bool {
	scanner := bufio.NewScanner(bytes.NewReader(source))
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" || strings.HasPrefix(line, "//") {
			continue
		}
		match := packageClause.FindStringSubmatch(line)
		return match != nil && match[1] != "main"
	}
	return false
}
