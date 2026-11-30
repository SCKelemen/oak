package main

import (
	"encoding/json"
	"fmt"
	"io"
	"os"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

// synthesizeCommand fixes the source bytes before invoking candidate search.
// Candidate input is data, not a source overlay or an executable agent command.
func synthesizeCommand(path, property, candidatePath string, cases, rounds int, asJSON bool, stdout, stderr io.Writer) int {
	source, err := os.ReadFile(path)
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: synthesis: %v\n", err)
		return 2
	}
	options := prove.SynthesisOptions{Cases: cases, MaxRounds: rounds}
	options.Candidates, err = readSynthesisCandidates(candidatePath)
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: synthesis: %v\n", err)
		return 2
	}
	report, err := prove.SynthesizeInvariant(compiler.SourceText{Path: path, Text: string(source)}, property, options)
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: %v\n", err)
		return 2
	}
	if asJSON {
		encoder := json.NewEncoder(stdout)
		encoder.SetIndent("", "  ")
		if err := encoder.Encode(report); err != nil {
			fmt.Fprintf(stderr, "oak prove: synthesis: %v\n", err)
			return 2
		}
	} else {
		fmt.Fprintf(stdout, "%-9s %s: %s\n", report.Status, report.Property, report.Detail)
		fmt.Fprintf(stdout, "source SHA-256: %s\n", report.SourceSHA256)
		if report.Invariant != "" {
			fmt.Fprintf(stdout, "invariant: %s\n", report.Invariant)
		}
		for _, rejected := range report.Rejected {
			fmt.Fprintf(stdout, "dropped (round %d) %s: %s (%s)\n", rejected.Round, rejected.Predicate, rejected.Check.Status, rejected.Check.Detail)
		}
		for _, check := range report.Checks {
			fmt.Fprintf(stdout, "%-9s %s: %s\n", check.Status, check.Name, check.Detail)
		}
	}
	if report.Status == prove.Decided {
		return 0
	}
	return 1
}

func readSynthesisCandidates(path string) ([]string, error) {
	if path == "" {
		return nil, nil
	}
	file, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer file.Close()
	data, err := io.ReadAll(io.LimitReader(file, (1<<20)+1))
	if err != nil || len(data) > 1<<20 {
		return nil, fmt.Errorf("cannot read candidates within the 1 MiB input limit")
	}
	var predicates []string
	if err := json.Unmarshal(data, &predicates); err != nil || predicates == nil {
		return nil, fmt.Errorf("candidates must be a JSON array of predicate strings")
	}
	return predicates, nil
}
