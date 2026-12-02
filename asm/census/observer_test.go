package census

import (
	"bytes"
	"fmt"
	"os"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/target"
)

// TestObserverChangesNoBuild shows that the census's observer is not on
// the path of a build. A program of the corpus that states a result for
// `oak build --native` is built for each target as that command builds it,
// every body verified anew, once as any build runs and once with the
// observer the census installs: the emitted C and the companion object,
// which holds the natively lowered bodies, are the same bytes.
//
// It holds the lists to builds that validate, too. The census lowers
// without the verifier (takeCensus), and these builds lower with it: a
// function the verifier proves equal to an instruction is lowered from
// that instruction here, and its callers with it. Every form their bodies
// hold is to be a form of the target's list.
//
// One program is built by default, the first that states a native result,
// and every one of them when the census is asked for (OAK_CENSUS): each is
// four builds with the verifier.
func TestObserverChangesNoBuild(t *testing.T) {
	every := os.Getenv(envCensus) != ""
	validator, err := ReadValidator(validatorDir)
	if err != nil {
		t.Fatal(err)
	}
	cases, err := regressions.LoadCases(corpusDir)
	if err != nil {
		t.Fatal(err)
	}
	// A build verifies: neither switch of the census is on.
	t.Setenv("OAK_VERIFY_ONLY", "")
	t.Setenv("OAK_NATIVE_ONLY", "")
	for _, name := range Targets {
		t.Run(strings.ReplaceAll(name, "/", "-"), func(t *testing.T) {
			tgt, err := target.Parse(name)
			if err != nil {
				t.Fatal(err)
			}
			build := func(path string) (compiler.CBuildOutput, error) {
				comp, err := pkgargs.Compilation(path)
				if err != nil {
					return compiler.CBuildOutput{}, err
				}
				return comp.WithTarget(tgt).WithNativeBodies().WithEntryReachable().WithNativeAsm().WithVerifyFresh().EmitCBuild().Get()
			}
			started := time.Now()
			k := newTake(validator)
			programs := 0
			for _, c := range cases {
				if c.Native == nil {
					continue
				}
				if !every && programs != 0 {
					break
				}
				plain, err := build(c.Path)
				if err != nil {
					t.Errorf("%s: %s", c.Name, said(err))
					continue
				}
				if len(plain.Object) == 0 {
					t.Errorf("%s states a result for the native lane, and its build for %s holds no natively lowered body", c.Name, name)
					continue
				}
				k.from = c.Name
				before := k.bodies
				stop := k.observe()
				observed, err := build(c.Path)
				stop()
				if err != nil {
					t.Errorf("%s, with the observer: %s", c.Name, said(err))
					continue
				}
				if k.bodies == before {
					t.Errorf("%s: the observer saw no body of a build that lowered some: the comparison shows nothing", c.Name)
				}
				if plain.C != observed.C {
					t.Errorf("%s: the C of the build differs with the observer installed", c.Name)
				}
				if !bytes.Equal(plain.Object, observed.Object) {
					t.Errorf("%s: the object of the build differs with the observer installed (%d and %d bytes)", c.Name, len(plain.Object), len(observed.Object))
				}
				programs++
			}
			if programs == 0 {
				t.Fatalf("no case of %s states a result for the native lane", corpusDir)
			}
			t.Logf("%s: %d programs built twice, the C and the object the same bytes with the observer and without; the observer saw %d bodies; %s", name, programs, k.bodies, time.Since(started).Round(time.Millisecond))

			recorded, err := readList(name)
			if err != nil {
				t.Fatal(err)
			}
			listed := map[Form]bool{}
			for _, line := range recorded {
				listed[line.Form] = true
			}
			var missing []string
			for _, line := range k.lines() {
				if !listed[line.Form] {
					missing = append(missing, fmt.Sprintf("%s (in %s)", line.Form, strings.Join(k.forms[line.Form].where, ", ")))
				}
			}
			if len(missing) != 0 {
				t.Errorf("builds that validate emit forms %s does not list:\n  %s\nThe census lowers without the verifier, so a form that only a proof brings into a body is one it does not see: write the lists again (README.md), and if the forms are still missing, the census owes a pass that sees them",
					listFile(name), strings.Join(missing, "\n  "))
			}
		})
	}
}
