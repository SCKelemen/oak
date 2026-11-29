package compiler

import (
	"regexp"
	"testing"
	"time"

	"github.com/SCKelemen/oak/internal/fuzzseed"
)

var importsStd = regexp.MustCompile(`import\(\s*"?std"?\s*\)`)

// FuzzCheck runs the front end through semantic checking (parsing, layout,
// the standard library, typing, borrow, resource and discipline checks) on
// arbitrary input. Checking must finish without panicking and either accept
// the program or reject it with an error, and it must be deterministic: the
// same source gives the same verdict and the same diagnostics, in the same
// order, as docs/spec/15-diagnostics.md section 11 (Determinism) requires.
//
// Seeds that import the umbrella std package are left out: checking one
// checks the whole standard library, about a second, which slows both the
// replay under `go test` and every mutation of the seed. Seeds importing
// individual packages stay.
func FuzzCheck(f *testing.F) {
	for _, src := range fuzzseed.Sources(f, fuzzseed.MaxSeedBytes) {
		if !importsStd.MatchString(src) {
			f.Add(src)
		}
	}
	f.Fuzz(func(t *testing.T, src string) {
		check := func() (accepted bool, diagnostics string) {
			var (
				model *SemanticModel
				err   error
			)
			fuzzseed.Within(t, 60*time.Second, func() {
				model, err = New().WithSource("fuzz.oak", src).Check().Get()
			})
			if err != nil {
				return false, err.Error()
			}
			if model == nil {
				t.Fatalf("Check accepted the program without a semantic model")
			}
			return true, ""
		}
		accepted, diagnostics := check()
		again, repeated := check()
		if accepted != again || diagnostics != repeated {
			t.Fatalf("Check is not deterministic:\nfirst  (accepted=%v): %s\nsecond (accepted=%v): %s",
				accepted, diagnostics, again, repeated)
		}
	})
}
