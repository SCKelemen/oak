package prove

import "testing"

// A word-normal-form certificate verifies exactly when the checker's own
// normalization of the checked theorem proves the claim (cert_wordnf.go), so
// the normalization must never prove a false claim. Each law here is false:
// the ladder refutes it. Before the three repairs below, each was certified
// decided.
func TestWordNFCertificateRefusesFalseLaws(t *testing.T) {
	for _, law := range []struct{ name, src string }{
		// The atoms of the two products share pieces between their "*"s, and
		// a product's key was the multiset of those pieces (splitMonomial).
		{"products of compound atoms", "t: theorem (a: u8, b: u8) { ((a * u8(3)) ^ u8(1)) * ((b * u8(5)) ^ u8(1)) == ((b * u8(3)) ^ u8(1)) * ((a * u8(5)) ^ u8(1)) }"},
		// A u32 compared with a u8, which the comparison promotes: the u32
		// side was read at 8 bits, where 256 is 0.
		{"callee wider than the comparison", "big: (): u32 = 256\nt: theorem (x: u8) { x - x == big() }"},
		{"callee with no parameters", "big: (): u32 = 256\nt: theorem () { u8(0) == big() }"},
		{"constant wider than the comparison", "K: u32 = 256\nt: theorem (x: u8) { x - x == K }"},
		{"constant spelled with its conversion", "K: u32 = u32(256)\nt: theorem (x: u8) { x - x == K }"},
		// Zero extension against sign extension, and sign extension from two
		// widths: each pair's operands print as all ones.
		{"signed widening of an unsigned operand", "t: theorem (x: u8) { i64(u32(4294967295)) == i64(i32(-1)) }"},
		{"signed widening from two widths", "t: theorem (x: u8) { i64(i16(-1)) == i64(i32(65535)) }"},
	} {
		t.Run(law.name, func(t *testing.T) {
			model := checkCertModel(t, "law.oak", "package main\n\n"+law.src+"\n\nmain: (): i32 = 0\n")
			results, err := Theorems(model, 0)
			if err != nil {
				t.Fatalf("Theorems: %v", err)
			}
			var row Result
			for _, r := range results {
				if r.Name == "t" {
					row = r
				}
			}
			if row.Status != Refuted {
				t.Fatalf("the ladder gives %s (%s), not refuted, so this test holds something else", row.Status, row.Detail)
			}
			if cert, err := EmitWordNFCertificate(model, "t"); err == nil {
				res, verr := VerifyCertificate(model, cert, VerifyOptions{})
				t.Errorf("certified a law the ladder refutes (%s): %s, certified %v, verify error %v", row.Detail, res.Status, res.Certified, verr)
			}
		})
	}
}

// The same shapes, true, are still certified.
func TestWordNFCertificateKeepsTrueLaws(t *testing.T) {
	for _, law := range []struct{ name, src string }{
		{"products of compound atoms commute", "t: theorem (a: u8, b: u8) { ((a * u8(3)) ^ u8(1)) * ((b * u8(5)) ^ u8(1)) == ((b * u8(5)) ^ u8(1)) * ((a * u8(3)) ^ u8(1)) }"},
		{"callee of the comparison's width", "big: (): u32 = 256\nt: theorem (x: u32) { x - x + big() == big() }"},
		{"constant of the comparison's width", "K: u32 = 256\nt: theorem (x: u32) { x + K - K == x }"},
		{"unsigned widening", "t: theorem (x: u32) { u64(x) * u64(2) == u64(x) + u64(x) }"},
	} {
		t.Run(law.name, func(t *testing.T) {
			model := checkCertModel(t, "law.oak", "package main\n\n"+law.src+"\n\nmain: (): i32 = 0\n")
			cert, err := EmitWordNFCertificate(model, "t")
			if err != nil {
				t.Fatalf("EmitWordNFCertificate: %v", err)
			}
			raw, err := MarshalCertificate(cert)
			if err != nil {
				t.Fatalf("MarshalCertificate: %v", err)
			}
			if _, res, err := VerifyCertificateJSON(model, raw, VerifyOptions{}); err != nil || res.Status != Decided || !res.Certified {
				t.Fatalf("not verified: %s, certified %v, error %v", res.Status, res.Certified, err)
			}
		})
	}
}
