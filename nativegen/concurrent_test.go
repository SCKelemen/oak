package nativegen

import (
	"bytes"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// Each worker owns its checked syntax, checker and candidate search.
// Compiling unrelated programs concurrently must match sequential emission.
func TestIndependentConcurrentARM64Candidates(t *testing.T) {
	const src = `step: (x: u32): u32 = (x + 1) * 8`
	lane := Lane{Arch: asm.ArchArm64, Strength: true, Reallocate: true}
	start := make(chan struct{})
	var workers sync.WaitGroup
	for worker := 0; worker < 4; worker++ {
		fn, functions, records, tc := checkedFillFunction(t, src, "step")
		baseline, err := CompileFor(lane, fn, functions, records, nil, nil, tc)
		if err != nil {
			t.Fatal(err)
		}
		want, _, err := asm.EncodeFunction(baseline)
		if err != nil {
			t.Fatal(err)
		}
		workers.Add(1)
		go func() {
			defer workers.Done()
			<-start
			var session CompileSession
			for i := 0; i < 12; i++ {
				got, err := session.CompileFor(lane, fn, functions, records, nil, nil, tc)
				if err != nil {
					t.Error(err)
					return
				}
				text, _, err := asm.EncodeFunction(got)
				if err != nil || !bytes.Equal(text, want) {
					t.Errorf("candidate encoding %x, error %v; want %x", text, err, want)
					return
				}
			}
		}()
	}
	close(start)
	workers.Wait()
}

func TestLoweringFactsKeepCandidateIdentity(t *testing.T) {
	original := &asm.Function{Name: "example"}
	facts := editFacts(original)
	facts.rewriteSites = []RewriteSite{{Rewrite: "strength reduction", Decided: true}}
	facts.scheduled = 2
	copy := *original
	if len(RewriteSites(&copy)) != 0 || Scheduled(&copy) != 0 {
		t.Fatal("copy inherited another candidate's rewrite decisions")
	}
	editFacts(&copy).scheduled = 7
	if Scheduled(&copy) != 7 || Scheduled(original) != 2 || len(RewriteSites(original)) != 1 {
		t.Fatal("editing a copy changed the original candidate's reporting")
	}
}
