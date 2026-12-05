package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

func sourceEvidenceCommand(path string, o proveOptions, stdout, stderr io.Writer) int {
	fail := func(err error) int { fmt.Fprintf(stderr, "oak prove: %v\n", err); return 2 }
	body, err := os.ReadFile(path)
	if err != nil {
		return fail(err)
	}
	source := compiler.SourceText{Path: path, Text: string(body)}
	var evidence prove.Evidence
	if o.replay != "" {
		file, err := os.Open(o.replay)
		if err != nil {
			return fail(err)
		}
		defer file.Close()
		decoder := json.NewDecoder(file)
		decoder.DisallowUnknownFields()
		if err := decoder.Decode(&evidence); err != nil {
			return fail(err)
		}
		if decoder.Decode(new(any)) != io.EOF {
			return fail(fmt.Errorf("trailing evidence data"))
		}
	} else {
		solve := func(cnf asm.CNF) (prove.SATOutcome, error) {
			if path, ok := prove.FindSolver(); !ok {
				return prove.SATOutcome{}, fmt.Errorf("configured SAT solver unavailable")
			} else if path != "" {
				return prove.RunSolver(path, cnf, prove.SolverTimeout)
			}
			return runOakSATWithin(cnf, o.conflicts)
		}
		candidates, err := readSynthesisCandidates(o.candidates)
		if err != nil {
			return fail(err)
		}
		options := prove.SynthesisOptions{Cases: o.cases, MaxRounds: o.synthesisRounds, Candidates: candidates}
		evidence, err = prove.ProduceEvidence(source, o.certify, options, solve)
		if errors.Is(err, prove.ErrEvidenceOpen) {
			fmt.Fprintf(stderr, "oak prove: %s %s\n", o.certify, err)
			return 1
		}
		if err != nil {
			return fail(err)
		}
	}
	replayed, err := prove.ReplayEvidence(source, o.certify, evidence, o.cases, func(formula, proof string) error {
		got, err := runOakLRAT(formula, proof)
		if err != nil {
			return err
		}
		if got.Status != 0 {
			return fmt.Errorf("Oak LRAT checker returned %d", got.Status)
		}
		return nil
	})
	if err != nil {
		return fail(err)
	}
	if o.replay == "" {
		if err := json.NewEncoder(stdout).Encode(evidence); err != nil {
			return fail(err)
		}
	} else {
		fmt.Fprintf(stdout, "%-9s %s: %s\n", replayed.Status, replayed.Name, prove.ShownText(replayed.Detail))
	}
	if replayed.Status == prove.Refuted {
		return 1
	}
	return 0
}
