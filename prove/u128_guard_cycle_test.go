package prove

import "testing"

// A refinement may have the name of its base type: `u8: type = byte where
// value > 5` normalizes `byte` to u8, so the base of the guard named u8 is
// the identifier u8. The u128 scan follows the base of every guard it
// reaches, so without a visited set it recursed on that guard until the
// stack overflowed.
func TestU128ScanTerminatesWhenGuardBaseIsGuardName(t *testing.T) {
	src := `
u8: type = byte where value > 5

f: (x: u8): u8 = u8(x)

at_two_hundred: theorem () { f(200) == 200 }

main: (): i32 = f(200) == 200 ? 42 | 7
`
	for _, result := range proveSource(t, src) {
		if result.Name == "at_two_hundred" {
			if result.Status != Decided {
				t.Fatalf("at_two_hundred: status %s (%s), want %s", result.Status, result.Detail, Decided)
			}
			return
		}
	}
	t.Fatal("at_two_hundred was not attempted")
}
