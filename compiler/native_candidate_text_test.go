package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// A candidate of the native lane's search lowers to one text however often
// it is lowered: the search tells bodies apart by their text, and a verdict
// is cached under it. Slot promotion declared the registers it took in map
// order (machine/slots.go), so a reallocated body with two promoted
// callee-saved registers had `clobber …, x19, x20` in one lowering and
// `…, x20, x19` in another. The case is lowered several times in one
// process with every candidate dumped, the verifier asked about no
// function, and every candidate seen must have had one text each time it
// was seen.
func TestNativeCandidatesLowerToOneText(t *testing.T) {
	source, err := os.ReadFile("../regressions/cases/types-as-proofs/f01-bound-plus-one-wraps.oak")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("OAK_VERIFY_ONLY", "candidate text: no function has this name")
	t.Setenv("OAK_VERIFY_CACHE", "0")
	t.Setenv("OAKCACHE", "off")
	t.Setenv("OAK_NATIVE_DUMP", "candidates")
	const passes = 8
	texts := map[string]map[string][]int{}
	dir := t.TempDir()
	for pass := 0; pass < passes; pass++ {
		dump, err := os.Create(filepath.Join(dir, fmt.Sprintf("pass%d.txt", pass)))
		if err != nil {
			t.Fatal(err)
		}
		saved := os.Stderr
		os.Stderr = dump
		_, buildErr := New().WithSource("f01.oak", string(source)).WithNativeBodies().WithNativeAsm().Check().Get()
		os.Stderr = saved
		dump.Close()
		if buildErr != nil {
			t.Fatalf("pass %d: %v", pass, buildErr)
		}
		text, err := os.ReadFile(dump.Name())
		if err != nil {
			t.Fatal(err)
		}
		for i, block := range strings.Split(string(text), "// candidate ") {
			if i == 0 {
				continue
			}
			header, body, _ := strings.Cut(block, "\n")
			if texts[header] == nil {
				texts[header] = map[string][]int{}
			}
			texts[header][body] = append(texts[header][body], pass)
		}
	}
	if len(texts) < 20 {
		t.Fatalf("only %d candidates were dumped: the case no longer exercises the search", len(texts))
	}
	reallocated := 0
	var differing []string
	for header, variants := range texts {
		if strings.Contains(header, "reallocate") {
			reallocated++
		}
		if len(variants) > 1 {
			differing = append(differing, header)
		}
	}
	if reallocated == 0 {
		t.Fatalf("no reallocated candidate among %d: the case no longer exercises slot promotion", len(texts))
	}
	sort.Strings(differing)
	for i, header := range differing {
		if i == 3 {
			break
		}
		var bodies []string
		for body := range texts[header] {
			bodies = append(bodies, body)
		}
		a, b := strings.Split(bodies[0], "\n"), strings.Split(bodies[1], "\n")
		for line := 0; line < len(a) && line < len(b); line++ {
			if a[line] != b[line] {
				t.Logf("candidate %s, line %d: %q against %q", header, line+1, a[line], b[line])
				break
			}
		}
	}
	if len(differing) != 0 {
		t.Errorf("%d of %d candidates lowered to more than one text in %d passes", len(differing), len(texts), passes)
	}
}
