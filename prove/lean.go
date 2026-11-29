package prove

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"

	leangen "github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/internal/childproc"
)

// Proved is the status of a theorem whose Lean statement checked.
const Proved Status = "proved"

type leanStatement struct {
	name      string // the declaration as written inside its namespace
	qualified string
	start     int
	end       int
}

// Read the top-level declarations in the compiler's generated projection.
// The namespace qualifies the constant queried after the original file.
func projectionStatements(projection string) []leanStatement {
	var statements []leanStatement
	var namespaces []string
	current := -1
	line := 0
	for text := range strings.Lines(projection) {
		line++
		text = strings.TrimSuffix(strings.TrimSuffix(text, "\n"), "\r")
		head, rest, _ := strings.Cut(text, " ")
		switch head {
		case "namespace", "end", "theorem", "def", "structure", "inductive", "axiom", "opaque", "abbrev":
			if current >= 0 {
				statements[current].end = line - 1
				current = -1
			}
		}
		switch head {
		case "namespace":
			namespaces = append(namespaces, rest)
		case "end":
			if len(namespaces) > 0 {
				namespaces = namespaces[:len(namespaces)-1]
			}
		case "theorem":
			name, _, _ := strings.Cut(rest, " ")
			if strings.HasSuffix(name, "_holds") {
				qualified := name
				if len(namespaces) != 0 {
					qualified = strings.Join(namespaces, ".") + "." + name
				}
				current = len(statements)
				statements = append(statements, leanStatement{name: name, qualified: qualified, start: line})
			}
		}
	}
	if current >= 0 {
		statements[current].end = line
	}
	return statements
}

type leanMessage struct {
	FileName string
	Severity string
	Data     string
	Pos      struct{ Line int }
}

// Only the kernel's report for this specific declaration can certify it.
// Both a direct sorry and a dependency on a failed declaration carry sorryAx.
func leanProofEvidence(qualified, report string) (bool, string) {
	subject := "'" + qualified + "'"
	if report == subject+" does not depend on any axioms" {
		return true, ""
	}
	axioms, ok := strings.CutPrefix(report, subject+" depends on axioms: [")
	if !ok || !strings.HasSuffix(axioms, "]") {
		return false, "the kernel gave no axiom report for " + qualified
	}
	for name := range strings.SplitSeq(strings.TrimSuffix(axioms, "]"), ",") {
		name = strings.TrimSpace(name)
		switch name {
		case "propext", "Classical.choice", "Quot.sound":
		default:
			return false, "the proof depends on " + name
		}
	}
	return true, ""
}

// CheckWithLean checks a snapshot of the written projection. A row can
// advance only when Lean reports the axiom dependencies of its exact
// declaration at the appended query. Ordinary local elaboration errors can
// coexist with a successfully proved sibling statement.
func CheckWithLean(leanBinary, path, projection string, results []Result) ([]Result, error) {
	if leanBinary == "" {
		leanBinary = "lean"
	}
	path, err := filepath.Abs(path)
	if err != nil {
		return results, err
	}
	file, err := os.ReadFile(path)
	if err != nil {
		return results, err
	}
	if !bytes.Equal(file, []byte(projection)) {
		return results, fmt.Errorf("lean: the written projection differs from the checked source")
	}

	statements := projectionStatements(projection)
	// An Oak identifier that is a Lean keyword is escaped by the emitter.
	// Multiple source rows claiming the same Lean declaration are ambiguous.
	rows := make(map[string]int, len(results))
	for i, row := range results {
		name := leangen.TheoremDeclarationName(row.Name)
		if _, exists := rows[name]; exists {
			rows[name] = -1
		} else {
			rows[name] = i
		}
	}
	seen := make(map[string]bool, len(statements))
	for _, st := range statements {
		if seen[st.name] {
			rows[st.name] = -1
		}
		seen[st.name] = true
	}
	var queries strings.Builder
	line := strings.Count(projection, "\n") + 1
	queries.WriteByte('\n')
	probes := make(map[int]leanStatement)
	for _, st := range statements {
		if row, ok := rows[st.name]; ok && row >= 0 && results[row].Status == Open {
			line++
			fmt.Fprintf(&queries, "#print axioms %s\n", st.qualified)
			probes[line] = st
		}
	}

	cmd := exec.Command(leanBinary, "--json", "--stdin", path)
	cmd.Stdin = io.MultiReader(strings.NewReader(projection), strings.NewReader(queries.String()))
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	output, runErr := childproc.Output(cmd)
	var global string
	errors := map[string]string{}
	evidence := map[string]bool{}
	decoder := json.NewDecoder(bytes.NewReader(output))
	for {
		var msg leanMessage
		if err := decoder.Decode(&msg); err == io.EOF {
			break
		} else if err != nil {
			return results, fmt.Errorf("lean: unreadable diagnostics: %w", err)
		}
		if probe, ok := probes[msg.Pos.Line]; ok && msg.FileName == path {
			switch msg.Severity {
			case "information":
				accepted, reason := leanProofEvidence(probe.qualified, msg.Data)
				if accepted {
					evidence[probe.name] = true
				} else if _, reported := errors[probe.name]; !reported {
					errors[probe.name] = reason
				}
			case "error":
				errors[probe.name] = msg.Data
			}
			continue
		}
		if msg.Severity == "error" {
			i := sort.Search(len(statements), func(i int) bool { return statements[i].end >= msg.Pos.Line })
			if msg.FileName == path && i < len(statements) && statements[i].start <= msg.Pos.Line {
				if _, seen := errors[statements[i].name]; !seen {
					errors[statements[i].name] = msg.Data
				}
			} else if global == "" {
				global = msg.Data
			}
		}
	}
	if runErr != nil && len(errors) == 0 && global == "" {
		return results, fmt.Errorf("lean: %w\n%s", runErr, strings.TrimSpace(stderr.String()))
	}
	upgraded := append([]Result(nil), results...)
	for _, st := range probes {
		i := rows[st.name]
		reason := global
		if reason == "" {
			reason = errors[st.name]
		}
		if reason == "" && !evidence[st.name] {
			reason = "the kernel gave no axiom report for " + st.qualified
		}
		if reason == "" {
			upgraded[i] = Result{Name: results[i].Name, Status: Proved, Detail: "by Lean, from the projection"}
		} else {
			upgraded[i].Detail = results[i].Detail + " (Lean: " + reason + ")"
		}
	}
	return upgraded, nil
}
