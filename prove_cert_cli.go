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

	failed := false
	for i := range results {
		r := results[i]
		if r.Advisory {
			continue
		}
		switch r.Status {
		case prove.Decided:
			cert, err := prove.EmitCertificateForResult(model, r, certOpts)
			if err != nil {
				results[i].Certified = false
				fmt.Fprintf(stderr, "oak prove: --require certificate: %s (%s) has no verified certificate: %s\n",
					r.Name, results[i].EvidenceClass, shownError(err))
				failed = true
				continue
			}
			raw, err := prove.MarshalCertificate(cert)
			if err != nil {
				results[i].Certified = false
				fmt.Fprintf(stderr, "oak prove: --require certificate: %s marshal failed: %v\n", r.Name, err)
				failed = true
				continue
			}
			verifiedCert, verifiedRes, err := prove.VerifyCertificateJSON(model, raw, verifyOpts)
			if err != nil || verifiedRes.Status != prove.Decided || !verifiedRes.Certified {
				results[i].Certified = false
				fmt.Fprintf(stderr, "oak prove: --require certificate: %s verification failed: %s\n", r.Name, shownError(err))
				failed = true
				continue
			}
			results[i].EvidenceClass = verifiedCert.Class
			results[i].Certified = true

		case prove.Proved:
			// External Lean proofs do not satisfy native --require certificate.
			results[i].Certified = false
			results[i].EvidenceClass = prove.EvidenceLean
			fmt.Fprintf(stderr, "oak prove: --require certificate: %s rests on external Lean evidence, not a native certificate\n", r.Name)
			failed = true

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
	return failed
}

// shownError is an error of the certificate rung as the program and the
// chapters spell its names (prove.ShownText): the parameters of an
// obligation by the names its generator has for them.
func shownError(err error) string {
	if err == nil {
		return "<nil>"
	}
	return prove.ShownText(err.Error())
}
