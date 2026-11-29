package lrat

import (
	"fmt"
	"strings"
	"testing"
)

// An implication chain forces the final empty clause after reading every
// input clause. Setup builds the inputs outside the measured checker call.
func BenchmarkCheckImplicationChain(b *testing.B) {
	const n = 4096
	var formula, proof strings.Builder
	fmt.Fprintf(&formula, "p cnf %d %d\n1 0\n", n, n+1)
	for i := 1; i < n; i++ {
		fmt.Fprintf(&formula, "-%d %d 0\n", i, i+1)
	}
	fmt.Fprintf(&formula, "-%d 0\n", n)
	fmt.Fprintf(&proof, "%d 0", n+2)
	for i := 1; i <= n+1; i++ {
		fmt.Fprintf(&proof, " %d", i)
	}
	proof.WriteString(" 0\n")
	cnf, certificate := formula.String(), proof.String()
	b.ReportAllocs()
	b.SetBytes(int64(len(cnf) + len(certificate)))
	for b.Loop() {
		result, err := Check(cnf, certificate)
		if err != nil || result.Additions != 1 {
			b.Fatalf("Check = %v, %v", result, err)
		}
	}
}
