package repl

import (
	"strings"
	"testing"
)

// cli-dx 7: unsigned integer expressions (especially u64 values with the high
// bit set) must render unsigned in the REPL instead of negative int64 storage.
func TestREPLPrintsUnsignedIntegersUnsigned(t *testing.T) {
	got := transcript(t,
		"u64(0) - u64(1)",
		"u32(0) - u32(1)",
		"i64(0) - i64(1)",
		":exit",
	)
	for _, want := range []string{
		"> 18446744073709551615\n",
		"> 4294967295\n",
		"> -1\n",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("REPL transcript missing %q:\n%s", want, got)
		}
	}
}
