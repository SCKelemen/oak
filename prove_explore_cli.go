package main

import (
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/prove/explore"
	"github.com/SCKelemen/oak/token"
)

// exploreProveCommand implements `oak prove --explore` using the compiled
// packed-state Oak protocol explorer (`prove/explore`).
//
// Exit codes match `oak prove`:
//   - 0: every checked property is decided
//   - 1: at least one property is refuted or open (e.g. state budget exceeded)
//   - 2: usage, compilation, explorer, or I/O error
//   - 124: `--timeout` expired before verdicts completed
func exploreProveCommand(o proveOptions, target string, stdout, stderr io.Writer) int {
	var comp compiler.Compilation
	if info, err := os.Stat(target); err == nil && info.IsDir() {
		pkg, err := loadProofPackage(target)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		comp = pkg.comp
	} else {
		// A file is the root package of one file, as `oak prove` without
		// --explore compiles it (internal/pkgargs).
		file, err := pkgargs.Compilation(target)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		comp = file
	}

	model, err := comp.Check().Get()
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: %v\n", err)
		return 2
	}

	decls := compiler.Protocols(model.Tree)
	if len(decls) == 0 {
		if o.jsonOut {
			encoded, err := prove.FormatJSON(nil)
			if err != nil {
				fmt.Fprintf(stderr, "oak prove: json: %v\n", err)
				return 2
			}
			_, _ = stdout.Write(encoded)
			return 0
		}
		fmt.Fprintln(stdout, "oak prove: no protocols")
		return 0
	}

	var results []prove.Result
	var traces []*explore.ExploreTrace
	declByRow := make(map[string]*ast.ProtocolDeclaration)

	for _, decl := range decls {
		if decl == nil || decl.Name == nil {
			continue
		}
		protoName := decl.Name.Value
		prefix := compiler.ProtocolPrefix(protoName)
		opts := explore.Options{
			Protocol:      protoName,
			MaxStates:     o.maxStates,
			CheckDeadlock: o.deadlock,
		}
		res, err := explore.Explore(model, opts)
		if err != nil {
			if errors.Is(err, context.DeadlineExceeded) {
				fmt.Fprintf(stderr, "oak prove: no verdict within %s (--timeout)\n", o.timeout)
				return proveTimeoutStatus
			}
			fmt.Fprintf(stderr, "oak prove: explore %s: %v\n", protoName, err)
			return 2
		}

		beforeRows := len(results)

		for _, s := range res.Safety {
			row := explorePropertyToProveResult(s, s.Name, true, res)
			results = append(results, row)
			declByRow[row.Name] = decl
			if s.Verdict == explore.VerdictRefuted && s.Trace != nil {
				traces = append(traces, s.Trace)
			}
		}

		if res.Deadlock != nil {
			dlName := prefix + "_deadlock_free"
			row := explorePropertyToProveResult(*res.Deadlock, dlName, false, res)
			results = append(results, row)
			declByRow[row.Name] = decl
			if res.Deadlock.Verdict == explore.VerdictRefuted && res.Deadlock.Trace != nil {
				traces = append(traces, res.Deadlock.Trace)
			}
		}

		for _, lv := range res.Liveness {
			row := explorePropertyToProveResult(lv, lv.Name, false, res)
			results = append(results, row)
			declByRow[row.Name] = decl
			if lv.Verdict == explore.VerdictRefuted && lv.Trace != nil {
				traces = append(traces, lv.Trace)
			}
		}

		// A protocol with no invariants, no liveness entries, and no --deadlock
		// still reports exploration completion or budget truncation so
		// --max-states always fails closed.
		if len(results) == beforeRows {
			row := exploreSummaryToProveResult(protoName, o.maxStates, res)
			results = append(results, row)
			declByRow[row.Name] = decl
		}
	}

	var written []string
	if o.replayTrace != "" && len(traces) > 0 {
		written, err = writeExploreReplayTraces(o.replayTrace, traces, readOfTree(model.Tree), stderr)
		var refusal *outpath.Refusal
		if errors.As(err, &refusal) {
			fmt.Fprintln(stderr, refusal)
			return 2
		}
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: replay-trace: %v\n", err)
			return 2
		}
	}

	prove.AttachLocations(results, model)
	attachProtocolFallbackLocations(results, declByRow, model.Tree.Source.Path)

	exit := 0
	for _, r := range results {
		if !r.Advisory && r.Status != prove.Decided && r.Status != prove.Proved {
			exit = 1
		}
	}

	if o.jsonOut {
		encoded, err := prove.FormatJSON(results)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: json: %v\n", err)
			return 2
		}
		_, _ = stdout.Write(encoded)
		return exit
	}

	for _, r := range results {
		fmt.Fprintf(stdout, "%-9s %s: %s\n", r.Status, prove.SourceName(model.Tree.Modules, r.Name), r.Detail)
	}
	fmt.Fprintf(stdout, "oak prove: %s\n", prove.Summary(results))
	for _, p := range written {
		fmt.Fprintf(stdout, "oak prove: wrote %s\n", p)
	}
	return exit
}

func exploreVerdictToProveStatus(v explore.Verdict) prove.Status {
	switch v {
	case explore.VerdictDecided:
		return prove.Decided
	case explore.VerdictRefuted:
		return prove.Refuted
	default:
		return prove.Open
	}
}

func explorePropertyToProveResult(p explore.PropertyResult, rowName string, isInvariant bool, res *explore.Result) prove.Result {
	status := exploreVerdictToProveStatus(p.Verdict)
	detail := p.Detail
	switch p.Verdict {
	case explore.VerdictDecided:
		if res != nil && res.StateDigest != "" {
			detail = fmt.Sprintf("%s (depth %d, digest %s)", detail, res.MaxDepth, res.StateDigest)
		}
	case explore.VerdictRefuted:
		if p.Trace != nil {
			if summary := p.Trace.FormatStepSummary(); summary != "" {
				detail = fmt.Sprintf("%s: %s", detail, summary)
			}
		}
	}
	row := prove.Result{
		Name:      rowName,
		Status:    status,
		Invariant: isInvariant,
		Detail:    detail,
	}
	if p.Trace != nil {
		actions := make([]int64, 0, len(p.Trace.ActionRanks)+len(p.Trace.CycleRanks))
		actions = append(actions, p.Trace.ActionRanks...)
		actions = append(actions, p.Trace.CycleRanks...)
		row.Trace = &prove.ProtocolTrace{Actions: actions}
	}
	return row
}

func exploreSummaryToProveResult(protoName string, maxStates int, res *explore.Result) prove.Result {
	if res.Truncated {
		budget := maxStates
		if budget <= 0 {
			budget = explore.DefaultMaxStates
		}
		return prove.Result{
			Name:   protoName,
			Status: prove.Open,
			Detail: fmt.Sprintf("truncated at state budget %d (explored %d states, %d transitions)", budget, res.States, res.Transitions),
		}
	}
	return prove.Result{
		Name:   protoName,
		Status: prove.Decided,
		Detail: fmt.Sprintf("explored all %d reachable states (%d transitions, depth %d, digest %s)", res.States, res.Transitions, res.MaxDepth, res.StateDigest),
	}
}

func attachProtocolFallbackLocations(results []prove.Result, declByRow map[string]*ast.ProtocolDeclaration, fallbackFile string) {
	for i := range results {
		if results[i].Line > 0 {
			continue
		}
		decl := declByRow[results[i].Name]
		if decl == nil {
			continue
		}
		var tok token.Token
		if decl.Name != nil && decl.Name.Token.Line > 0 {
			tok = decl.Name.Token
		} else {
			tok = decl.Token
		}
		if tok.Line <= 0 {
			continue
		}
		_, file := tok.Origin()
		if file == "" {
			file = fallbackFile
		}
		rng := diagnostic.TokenToRange(&tok)
		results[i].File = file
		results[i].Line = rng.Start.Line + 1
		results[i].Column = rng.Start.Character + 1
		results[i].EndLine = rng.End.Line + 1
		results[i].EndColumn = rng.End.Character + 1
	}
}

func traceFileSlug(tr *explore.ExploreTrace) string {
	prefix := compiler.ProtocolPrefix(tr.Protocol)
	prop := sanitizeTraceFilePart(tr.Property)
	if prop == "" {
		prop = string(tr.Kind)
	}
	if prefix == "" || strings.HasPrefix(prop, prefix+"_") {
		return prop
	}
	return prefix + "_" + prop
}

func sanitizeTraceFilePart(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		c := s[i]
		if (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '-' {
			b.WriteByte(c)
		} else {
			b.WriteByte('_')
		}
	}
	return strings.Trim(b.String(), "_")
}

func isReplayTraceFileTarget(dest string) bool {
	if info, err := os.Stat(dest); err == nil {
		return !info.IsDir()
	}
	return strings.HasSuffix(strings.ToLower(dest), ".json")
}

// writeExploreReplayTraces emits both the rich ExploreTrace JSON and a
// testrunner-compatible replay artifact for each refutation trace. read is
// what the command read: every path a trace is written at is held to it
// before the first is written (internal/outpath), the artifact beside a
// trace file included, whose name the command makes.
func writeExploreReplayTraces(dest string, traces []*explore.ExploreTrace, read *outpath.Inputs, stderr io.Writer) ([]string, error) {
	fileMode := isReplayTraceFileTarget(dest)
	from := "--replay-trace " + dest
	type files struct{ trace, replay string }
	paths := make([]files, len(traces))
	usedSlugs := make(map[string]int, len(traces))
	baseStem := strings.TrimSuffix(dest, filepath.Ext(dest))

	for i, tr := range traces {
		slug := traceFileSlug(tr)
		usedSlugs[slug]++
		if usedSlugs[slug] > 1 {
			slug = fmt.Sprintf("%s_%d", slug, usedSlugs[slug])
		}

		var tracePath, replayPath string
		if fileMode {
			if i == 0 {
				tracePath = dest
				replayPath = baseStem + ".replay.json"
			} else {
				tracePath = fmt.Sprintf("%s.%s.json", baseStem, slug)
				replayPath = fmt.Sprintf("%s.%s.replay.json", baseStem, slug)
			}
		} else {
			tracePath = filepath.Join(dest, slug+".trace.json")
			replayPath = filepath.Join(dest, slug+".replay.json")
		}
		paths[i] = files{tracePath, replayPath}

		trace := outpath.Derived("the trace", tracePath, from)
		if fileMode && i == 0 {
			trace = outpath.Flag("--replay-trace", dest)
		}
		for _, out := range []outpath.Output{trace, outpath.Derived("the replay artifact", replayPath, from)} {
			if err := read.Check(out); err != nil {
				return nil, err
			}
		}
	}

	if !fileMode {
		if err := os.MkdirAll(dest, 0o755); err != nil {
			return nil, fmt.Errorf("create directory %s: %w", dest, err)
		}
	}

	var written []string
	for i, tr := range traces {
		tracePath, replayPath := paths[i].trace, paths[i].replay

		if err := explore.WriteExploreTrace(tracePath, tr); err != nil {
			return nil, err
		}
		written = append(written, tracePath)

		if _, err := explore.WriteTestRunnerReplayArtifact(replayPath, tr); err != nil {
			// Traces longer than testrunner's 256-command limit still keep
			// their verified ExploreTrace JSON; warn without aborting.
			if strings.Contains(err.Error(), "exceeding testrunner command limit") {
				fmt.Fprintf(stderr, "oak prove: warning: skipped testrunner replay artifact for %s: %v\n", tr.Property, err)
				continue
			}
			return nil, err
		}
		written = append(written, replayPath)
	}
	return written, nil
}
