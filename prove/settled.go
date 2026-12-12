package prove

import (
	"errors"
	"fmt"

	"github.com/SCKelemen/oak/compiler"
)

// Settled reports whether r is a final true verdict: the compiler decided it
// (Decided) or an external proof established it (Proved). These are the rows
// gate G14 requires to carry a certificate. A refuted row carries
// counterexample evidence and is certified separately.
func (r Result) Settled() bool {
	return r.Status == Decided || r.Status == Proved
}

// requireSettledEvidence enforces that a settled row names a certificate
// evidence class. A decider that cannot name its evidence does not settle the
// row: it stays open with a reason, because a settled row cannot lack a
// certificate.
func requireSettledEvidence(r Result) Result {
	if !r.Settled() {
		return r
	}
	class := ClassifyEvidence(r)
	if class == EvidenceNone {
		r.Status = Open
		r.Detail += " (the decider named no certificate evidence)"
		r.EvidenceClass = EvidenceNone
		r.Certified = false
		return r
	}
	r.EvidenceClass = class
	return r
}

// CertificateGap is a settled row for which no certificate could be emitted
// and independently verified.
type CertificateGap struct {
	Name   string
	Status Status
	Class  EvidenceClass
	Err    error
}

func (g CertificateGap) Error() string {
	return fmt.Sprintf("%s (%s) has no verified certificate: %v", g.Name, g.Class, g.Err)
}

// CertifySettledResults emits, marshals, and independently verifies a
// standalone certificate for every non-advisory settled row, in result order.
//
// A row is marked Certified only when that verification succeeds. A row that
// arrives already marked Certified is not trusted: it must produce a
// certificate again. This is the invariant that a settled row cannot lack a
// certificate. The results' EvidenceClass and Certified fields are updated
// from the verified certificate, and the gaps are returned in result order.
func CertifySettledResults(model *compiler.SemanticModel, results []Result, opts CertificateOptions, verify VerifyOptions) []CertificateGap {
	var gaps []CertificateGap
	for i := range results {
		r := &results[i]
		if r.Advisory || !r.Settled() {
			continue
		}
		r.EvidenceClass = ClassifyEvidence(*r)
		r.Certified = false

		cert, err := EmitCertificateForResult(model, *r, opts)
		if err != nil {
			gaps = append(gaps, CertificateGap{Name: r.Name, Status: r.Status, Class: r.EvidenceClass, Err: err})
			continue
		}
		raw, err := MarshalCertificate(cert)
		if err != nil {
			gaps = append(gaps, CertificateGap{Name: r.Name, Status: r.Status, Class: r.EvidenceClass, Err: fmt.Errorf("marshal certificate: %w", err)})
			continue
		}
		verifiedCert, verifiedRes, err := VerifyCertificateJSON(model, raw, verify)
		if err != nil {
			gaps = append(gaps, CertificateGap{Name: r.Name, Status: r.Status, Class: r.EvidenceClass, Err: fmt.Errorf("verify certificate: %w", err)})
			continue
		}
		if !verifiedRes.Certified || verifiedRes.Status != r.Status {
			gaps = append(gaps, CertificateGap{Name: r.Name, Status: r.Status, Class: r.EvidenceClass,
				Err: fmt.Errorf("verified certificate gives status %s (certified=%t), want %s", verifiedRes.Status, verifiedRes.Certified, r.Status)})
			continue
		}
		r.EvidenceClass = verifiedCert.Class
		r.Certified = true
	}
	return gaps
}

// ValidateSettledCertificates is CertifySettledResults as one error: nil
// when every settled row carries a verified certificate.
func ValidateSettledCertificates(model *compiler.SemanticModel, results []Result, opts CertificateOptions, verify VerifyOptions) error {
	gaps := CertifySettledResults(model, results, opts, verify)
	if len(gaps) == 0 {
		return nil
	}
	errs := make([]error, len(gaps))
	for i := range gaps {
		errs[i] = gaps[i]
	}
	return errors.Join(errs...)
}
