package main

import (
	"fmt"
	"io"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

// applyCertificatePolicy ensures every verdict carries a closed EvidenceClass
// and, when `--require certificate` is active, emits, marshals, and
// independently verifies a standalone JSON certificate for every settled row.
// Returns true when `--require certificate` fails because at least one
// non-advisory decided or Lean-proved row lacks a verified native certificate.
func applyCertificatePolicy(model *compiler.SemanticModel, results []prove.Result, o proveOptions, stderr io.Writer) bool {
	prove.PopulateEvidenceClasses(results)
	if o.require != "certificate" {
		return false
	}

	certOpts := prove.CertificateOptions{
		Cases: o.cases,
	}
	verifyOpts := prove.VerifyOptions{}
	if o.solver == "sat" {
		// Under --solver sat, delegate LRAT proof search to the configured SAT
		// solver (external or Oak) and dual-check LRAT certificates in Go and Oak.
		certOpts.Solver = func(cnf asm.CNF) (prove.SATOutcome, error) {
			if path, found := prove.FindSolver(); !found {
				return prove.SATOutcome{}, fmt.Errorf("configured SAT solver unavailable")
			} else if path != "" {
				return prove.RunSolver(path, cnf, prove.SolverTimeout)
			}
			return runOakSATWithin(cnf, o.conflicts)
		}
		oakCheck := func(formula, proof string) error {
			verdict, err := runOakLRAT(formula, proof)
			if err != nil {
				return err
			}
			if verdict.Status != 0 {
				return fmt.Errorf("Oak LRAT checker refused proof (status %d)", verdict.Status)
			}
			return nil
		}
		certOpts.OakLRATCheck = oakCheck
		verifyOpts.OakLRATCheck = oakCheck
	}

	gaps := prove.CertifySettledResults(model, results, certOpts, verifyOpts)
	for _, gap := range gaps {
		if gap.Status == prove.Proved {
			// External Lean proofs do not satisfy native --require certificate.
			fmt.Fprintf(stderr, "oak prove: --require certificate: %s rests on external Lean evidence, not a native certificate\n", gap.Name)
			continue
		}
		fmt.Fprintf(stderr, "oak prove: --require certificate: %v\n", gap)
	}

	for i := range results {
		r := results[i]
		if r.Advisory {
			continue
		}
		switch r.Status {
		case prove.Refuted:
			// Certify concrete counterexamples where replayable; refuted rows
			// still exit 1 under oak prove's verdict contract.
			if cert, err := prove.EmitCertificateForResult(model, r, certOpts); err == nil {
				if raw, merr := prove.MarshalCertificate(cert); merr == nil {
					if verifiedCert, verifiedRes, verr := prove.VerifyCertificateJSON(model, raw, verifyOpts); verr == nil && verifiedRes.Status == prove.Refuted && verifiedRes.Certified {
						results[i].EvidenceClass = verifiedCert.Class
						results[i].Certified = true
					}
				}
			}

		case prove.Open:
			results[i].EvidenceClass = prove.EvidenceNone
			results[i].Certified = false
		}
	}
	return len(gaps) > 0
}
