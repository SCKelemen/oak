package testrunner

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
)

func TestFrameworkLinkTarget(t *testing.T) {
	inputs := []compiler.LinkInput{{Kind: "framework", Path: "Security"}}
	for _, tc := range []struct {
		os   string
		want []string
	}{{"darwin", []string{"-framework", "Security"}}, {"linux", nil}} {
		args, _, err := linkArguments(inputs, t.TempDir(), target.Target{OS: tc.os, Arch: "amd64"})
		if err != nil || !slices.Equal(args, tc.want) {
			t.Fatalf("%s: %v, %v", tc.os, args, err)
		}
	}
}
