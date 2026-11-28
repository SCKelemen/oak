package typechecker

import (
	"bytes"
	"os"
	"testing"
)

func TestTypeChecker_AdvancedTypesSyntaxLockdown(t *testing.T) {
	src, err := os.ReadFile("testdata/types_advanced_positive.oak")
	if err != nil {
		t.Fatal(err)
	}
	if len(bytes.TrimSpace(src)) == 0 {
		t.Fatal("advanced types fixture is empty")
	}
	checkSyntaxSpec(t, string(src))
}
