package compiler

import (
	"fmt"
	"os"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/internal/keptoperands"
)

const (
	// envKeptOperands asks for the whole table of rewrites: all checks
	// every row, and anything else, or nothing, the short table.
	envKeptOperands = "OAK_KEPTOPERANDS"
	// envKeptOperandsOut names a file that takes one line for each row:
	// its name, what a check without the rewrites says of its program,
	// what the check a build makes says, and the rewrites that were made.
	envKeptOperandsOut = "OAK_KEPTOPERANDS_OUT"
	// envKeptOperandsJobs is how many rows are checked at a time.
	envKeptOperandsJobs = "OAK_KEPTOPERANDS_JOBS"
)

// keptOperandsResult is what the two checks say of one row.
type keptOperandsResult struct {
	row keptoperands.Row
	// vet is "ok", or "refused: " and the first error of the check `oak
	// vet` makes: the row's program is not Oak, and the table says so.
	vet string
	// build is "ok", "refused: " and the first error of the check a
	// build makes, or "internal: " and the compiler's own failure.
	build string
	// rewrites are the source rewrites the build's check made.
	rewrites string
}

func firstErrorLine(err error) string {
	var kept []string
	for _, line := range strings.Split(err.Error(), "\n") {
		if line = strings.TrimSpace(line); line != "" {
			kept = append(kept, line)
		}
		if len(kept) == 2 {
			break
		}
	}
	return strings.Join(strings.Fields(strings.Join(kept, " // ")), " ")
}

// checkKeptOperandsRow checks one row's program as `oak vet` does and as
// a build's front end does.
func checkKeptOperandsRow(row keptoperands.Row) keptOperandsResult {
	result := keptOperandsResult{row: row, vet: "ok"}
	source := row.Program()
	compilation := func() Compilation {
		return New().WithSource("row.oak", source).WithCodegenChecks()
	}
	outer := ice.Current()
	func() {
		defer func() {
			if value := recover(); value != nil {
				result.vet = fmt.Sprintf("internal: in %s: %s", ice.Current(), strings.Join(strings.Fields(fmt.Sprint(value)), " "))
				ice.Resume(outer)
			}
		}()
		if _, err := compilation().SemanticModel().Get(); err != nil {
			result.vet = "refused: " + firstErrorLine(err)
		}
	}()
	if result.vet != "ok" {
		// The row is no program. Where its subject alone is one, it is
		// the twin that is refused, which says nothing of the rewrite.
		func() {
			defer func() {
				if recover() != nil {
					ice.Resume(outer)
				}
			}()
			if _, err := New().WithSource("row.oak", row.Subject()).WithCodegenChecks().SemanticModel().Get(); err == nil {
				result.vet = "twin " + result.vet
			}
		}()
		return result
	}
	func() {
		defer func() {
			if value := recover(); value != nil {
				result.build = fmt.Sprintf("internal: in %s: %s", ice.Current(), strings.Join(strings.Fields(fmt.Sprint(value)), " "))
				ice.Resume(outer)
			}
		}()
		report, err := compilation().Optimizations().Get()
		if err != nil {
			result.build = "refused: " + firstErrorLine(err)
			return
		}
		result.build = "ok"
		var rewrites []string
		for _, remark := range report.Remarks {
			if strings.HasPrefix(remark.Transform, "source.") {
				what, _, _ := strings.Cut(remark.Message, ";")
				rewrites = append(rewrites, strings.TrimPrefix(remark.Transform, "source.")+"@"+remark.Function+": "+what)
			}
		}
		result.rewrites = strings.Join(rewrites, " ;; ")
	}()
	return result
}

// TestNoRowOfTheRewriteTableReachesTheOptimizersFailure holds the rewrites
// that run after the check to the programs written against them
// (internal/keptoperands): for each rewrite, an operator in which the
// part the rewrite removes is what gave a type to the part it keeps, at
// every integer type, at Bool and at the floats, in every position an
// operator stands in. A row whose program `oak vet` accepts is accepted by
// the check a build makes, with its rewrites: no row reaches the
// compiler's own failure of the optimization phase
// (compiler/rewritten_types.go), and none is refused.
//
// The short table runs by default. The whole table takes minutes and runs
// on request:
//
//	OAK_KEPTOPERANDS=all go test ./compiler -run TestNoRowOfTheRewriteTableReachesTheOptimizersFailure -count=1 -timeout 120m
func TestNoRowOfTheRewriteTableReachesTheOptimizersFailure(t *testing.T) {
	rows := keptoperands.CoreRows()
	if os.Getenv(envKeptOperands) == "all" {
		rows = keptoperands.Rows()
	}
	jobs := min(runtime.GOMAXPROCS(0), 6)
	if text := os.Getenv(envKeptOperandsJobs); text != "" {
		n, err := strconv.Atoi(text)
		if err != nil || n < 1 {
			t.Fatalf("%s=%q is not a number of rows to check at a time", envKeptOperandsJobs, text)
		}
		jobs = n
	}
	results := make([]keptOperandsResult, len(rows))
	var wait sync.WaitGroup
	next := make(chan int)
	for worker := 0; worker < jobs; worker++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for index := range next {
				results[index] = checkKeptOperandsRow(rows[index])
			}
		}()
	}
	for index := range rows {
		next <- index
	}
	close(next)
	wait.Wait()

	if path := os.Getenv(envKeptOperandsOut); path != "" {
		var out strings.Builder
		for _, result := range results {
			core := ""
			if result.row.Core {
				core = "short"
			}
			fmt.Fprintf(&out, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", result.row.Name, result.row.Pass, result.row.Rule, result.row.Form,
				result.row.Kept, result.row.Position, result.row.Type, core, result.vet, result.build, result.rewrites)
		}
		if err := os.WriteFile(path, []byte(out.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	accepted, rewritten := 0, 0
	failures := map[string][]string{}
	for _, result := range results {
		if strings.HasPrefix(result.vet, "internal") {
			failures["internal, without the rewrites"] = append(failures["internal, without the rewrites"], result.row.Name+": "+result.vet)
		}
		if strings.HasPrefix(result.vet, "twin ") {
			failures["the twin is refused and the subject is not"] = append(failures["the twin is refused and the subject is not"], result.row.Name+": "+result.vet)
		}
		if result.vet != "ok" {
			continue
		}
		accepted++
		if result.rewrites != "" {
			rewritten++
		}
		if result.build != "ok" {
			kind, _, _ := strings.Cut(result.build, ":")
			failures[kind] = append(failures[kind], result.row.Name+": "+result.build)
		}
	}
	t.Logf("%d rows, %d accepted by the check without the rewrites, %d of them rewritten", len(results), accepted, rewritten)
	if accepted == 0 || rewritten == 0 {
		t.Errorf("the table shows nothing: %d rows are accepted and %d rewritten", accepted, rewritten)
	}
	kinds := make([]string, 0, len(failures))
	for kind := range failures {
		kinds = append(kinds, kind)
	}
	sort.Strings(kinds)
	for _, kind := range kinds {
		const shown = 12
		list := failures[kind]
		t.Errorf("%d rows that the check without the rewrites accepts are not accepted by the check a build makes (%s); the first %d:\n  %s",
			len(list), kind, min(shown, len(list)), strings.Join(list[:min(shown, len(list))], "\n  "))
	}
}
