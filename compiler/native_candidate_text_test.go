package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// A candidate of the native lane's search lowers to one text however often
// it is lowered: the search tells bodies apart by their text, and a verdict
// is cached under it. Slot promotion declared the registers it took in map
// order (machine/slots.go), so a reallocated body with two promoted
// callee-saved registers had `clobber …, x19, x20` in one lowering and
// `…, x20, x19` in another. The case is lowered several times in one
// process with every candidate dumped, the verifier asked about no
// function, and every text of a candidate must be its text in every pass.
func TestNativeCandidatesLowerToOneText(t *testing.T) {
	source, err := os.ReadFile("../regressions/cases/types-as-proofs/f01-bound-plus-one-wraps.oak")
	if err != nil {
		t.Fatal(err)
	}
	candidatesLowerToOneText(t, string(source), "", "reallocate", 20)
}

// The same of a library function with two loops of one length:
// hoist-invariants listed them in map order (nativegen/licm.go,
// findGeneratorLoops) and handed its registers out in that order, so the
// hoisted values of the two loops swapped registers from one lowering to
// the next — instructions, not a declaration.
func TestNativeHoistedCandidatesLowerToOneText(t *testing.T) {
	candidatesLowerToOneText(t, crossDispatchProgram, "hash__sha256_ufinal", "hoist-invariants", 4)
}

// The same of a library function that parks a span across a call: the
// seam checker's answer for one body changed from one check to the next
// (asm/check.go, spanFact.dropLen: a copied base kept a written register as
// its primary length register, on whichever fact a map walk met second), so
// the search lowered a different set of candidates in each build.
func TestNativeCheckedCandidatesLowerToOneText(t *testing.T) {
	const program = "package main\n\nimport(\"encoding\")\n\nmain: (): i32 {\n  out: [16]u8\n  dst: [*]u8 = span(&out)\n  encoding.encoding_value(encoding.percent_encode(dst, text_literal(\"a b/c\"), text_literal(\"\"))) == u32(9) ? 0 | 1\n}\n"
	candidatesLowerToOneText(t, program, "encoding__percent_uencode", "reallocate", 20)
}

func candidatesLowerToOneText(t *testing.T, source, only, pass string, least int) {
	if only != "" {
		t.Setenv("OAK_NATIVE_ONLY", only)
	}
	t.Setenv("OAK_VERIFY_ONLY", "candidate text: no function has this name")
	t.Setenv("OAK_VERIFY_CACHE", "0")
	t.Setenv("OAKCACHE", "off")
	t.Setenv("OAK_NATIVE_DUMP", "candidates")
	const passes = 12
	texts := map[string]map[string][]int{}
	dir := t.TempDir()
	for pass := 0; pass < passes; pass++ {
		dump, err := os.Create(filepath.Join(dir, fmt.Sprintf("pass%d.txt", pass)))
		if err != nil {
			t.Fatal(err)
		}
		saved := os.Stderr
		os.Stderr = dump
		_, buildErr := programOf(t, source).
			WithTarget(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}).
			WithNativeBodies().WithNativeAsm().Check().Get()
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
			// The body ends at its closing brace: what else the lane writes
			// (a refused form, dumped whole) may follow it.
			if end := strings.Index(body, "\n}\n"); end >= 0 {
				body = body[:end+3]
			}
			if texts[header] == nil {
				texts[header] = map[string][]int{}
			}
			texts[header][body] = append(texts[header][body], pass)
		}
	}
	if len(texts) < least {
		t.Fatalf("only %d candidates were dumped: the case no longer exercises the search", len(texts))
	}
	reallocated := 0
	var differing []string
	for header, variants := range texts {
		if strings.Contains(header, pass) {
			reallocated++
		}
		// A candidate lowered again in one search (a refused form, lowered
		// with its guards kept) has a text for each lowering; each must be
		// the text of that lowering in every pass.
		for _, in := range variants {
			seen := map[int]bool{}
			for _, pass := range in {
				seen[pass] = true
			}
			if len(seen) != passes {
				differing = append(differing, header)
				break
			}
		}
	}
	if reallocated == 0 {
		t.Fatalf("no %s candidate among %d: the case no longer exercises the pass", pass, len(texts))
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
		if len(bodies) < 2 {
			t.Logf("candidate %s was not lowered in every pass", header)
			continue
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
		t.Errorf("%d of %d candidates did not lower to the same text in each of %d passes", len(differing), len(texts), passes)
	}
}
