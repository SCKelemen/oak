package typechecker

import (
	"math"
	"math/big"
	"testing"
)

// The reference never uses a machine-word product or sum. Include an
// overflowing product whose low word looks small as well as boundary sums.
func TestExtentMulAddMatchesIntegers(t *testing.T) {
	values := []int64{-1, 0, 1, 2, 3, 1 << 31, 1<<32 - 1, 1 << 32, math.MaxInt64 / 3, math.MaxInt64 - 1, math.MaxInt64}
	for _, x := range values {
		for _, k := range values {
			for _, c := range values {
				z := new(big.Int).Mul(big.NewInt(x), big.NewInt(k))
				z.Add(z, big.NewInt(c))
				want := x >= 0 && k >= 0 && c >= 0 && z.IsInt64()
				got, ok := extentMulAdd(x, k, c)
				if ok != want || ok && got != z.Int64() {
					t.Fatalf("%d * %d + %d: got (%d, %v), exact %s, representable %v", x, k, c, got, ok, z, want)
				}
			}
		}
	}
}
