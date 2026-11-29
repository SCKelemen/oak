package evaluator

import (
	"math/big"
	"math/rand"
	"testing"

	"github.com/SCKelemen/oak/object"
)

// Check the interpreter's two-word addition and subtraction against an
// independent arbitrary-precision calculation, including carry and borrow
// at both word boundaries.
func TestU128WordArithmetic(t *testing.T) {
	modulus := new(big.Int).Lsh(big.NewInt(1), 128)
	check := func(a, b *object.U128) {
		t.Helper()
		for _, op := range []string{"+", "-"} {
			want := new(big.Int)
			if op == "+" {
				want.Add(a.Big(), b.Big())
			} else {
				want.Sub(a.Big(), b.Big())
			}
			want.Mod(want, modulus)
			got := evalU128Infix(op, a, b).(*object.U128)
			if got.Big().Cmp(want) != 0 {
				t.Fatalf("%v %s %v = %v, want %v", a, op, b, got, want)
			}
		}
	}
	edge := []uint64{0, 1, 1 << 63, ^uint64(0) - 1, ^uint64(0)}
	for _, ah := range edge {
		for _, al := range edge {
			for _, bh := range edge {
				for _, bl := range edge {
					check(&object.U128{Hi: ah, Lo: al}, &object.U128{Hi: bh, Lo: bl})
				}
			}
		}
	}
	rng := rand.New(rand.NewSource(42))
	for i := 0; i < 4096; i++ {
		check(&object.U128{Hi: rng.Uint64(), Lo: rng.Uint64()}, &object.U128{Hi: rng.Uint64(), Lo: rng.Uint64()})
	}
}
