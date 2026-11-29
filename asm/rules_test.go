package asm

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Every spelling rule is listed in the trust base of the assembler chapter
// with the theorem its algebra rests on, and exactly one rule is beyond the
// decider.
func TestSpellingRulesAreDocumented(t *testing.T) {
	chapter, err := os.ReadFile(filepath.Join("..", "docs", "spec", "94-assembler.md"))
	if err != nil {
		t.Fatal(err)
	}
	text := string(chapter)
	start := strings.Index(text, "**Spelling rules: what a proven verdict may rest on")
	if start < 0 {
		t.Fatal("the assembler chapter has no spelling-rule trust base")
	}
	section := text[start:]
	beyond := 0
	seen := map[string]bool{}
	for _, rule := range Rules {
		if rule.Name == "" || rule.Statement == "" || rule.Theorem == "" || seen[rule.Name] {
			t.Errorf("rule %+v is incomplete or repeated", rule)
		}
		seen[rule.Name] = true
		if !strings.Contains(section, "| `"+rule.Name+"` |") {
			t.Errorf("rule %s has no row in the trust base", rule.Name)
		}
		for _, word := range strings.FieldsFunc(rule.Theorem, func(r rune) bool { return r == ' ' || r == ',' || r == ';' }) {
			if strings.HasPrefix(word, "Oak.") && !strings.Contains(section, word[strings.LastIndex(word, ".")+1:]) {
				t.Errorf("rule %s: theorem %s is not named in the trust base", rule.Name, word)
			}
		}
		if rule.Beyond {
			beyond++
		}
	}
	if beyond != 1 || !Rules[ruleHighProduct].Beyond {
		t.Errorf("%d rules are beyond the decider, want high_product alone", beyond)
	}
}

// A verdict carries the rules that fired while it was decided, in its
// field and at the end of its message, and a verdict that used none says
// nothing.
func TestVerdictNamesItsRules(t *testing.T) {
	plain := verifyCase(t, "add_asm: (left, right: u32) -> u32", "left + right", "  bind w0 = left\n  bind w1 = right\n  add w0, w0, w1\n  ret")
	if plain.Kind != VerdictProven || len(plain.Rules) != 0 || strings.Contains(plain.Message, "spelling rules") {
		t.Errorf("a linear proof names rules: %v, %s", plain.Rules, plain.Message)
	}
	byParts := "ph * qh + ((ph * ql + ((pl * ql) >> 32)) >> 32) + ((((ph * ql + ((pl * ql) >> 32)) & 0xFFFFFFFF) + pl * qh) >> 32)"
	body := strings.NewReplacer("ph", "(p >> 32)", "pl", "(p & 0xFFFFFFFF)", "qh", "(q >> 32)", "ql", "(q & 0xFFFFFFFF)").Replace(byParts)
	high := verifyCase(t, "hi: (p, q: u64) -> u64", body, "  bind x0 = p\n  bind x1 = q\n  umulh x0, x0, x1\n  ret")
	if high.Kind != VerdictProven {
		t.Fatalf("umulh against the by-parts sum: %s", high.Message)
	}
	if strings.Join(high.Rules, ",") != "high_product" || !high.Beyond() {
		t.Errorf("rules = %v, beyond = %v, want high_product, beyond the decider", high.Rules, high.Beyond())
	}
	if !strings.HasSuffix(high.Message, "[using spelling rules: high_product (Oak.Stdlib.Bits.by_parts_high_is_umulh; not decided by the verifier)]") {
		t.Errorf("message does not name the rule: %s", high.Message)
	}
	count := verifyCase(t, "f: (x: u32) -> u32", "arm64.cnt32(x)", "  bind w0 = x\n  clobber x0, v16\n  fmov s16, w0\n  cnt v16.8b, v16.8b\n  addv b16, v16.8b\n  umov w0, v16.b[0]\n  ret")
	if count.Kind != VerdictProven || strings.Join(count.Rules, ",") != "popcount_of_word" || count.Beyond() {
		t.Errorf("the population count: rules %v, beyond %v: %s", count.Rules, count.Beyond(), count.Message)
	}
	merged := plain.WithRules([]string{"high_product", "mask_cover"})
	if strings.Join(merged.Rules, ",") != "mask_cover,high_product" || !strings.Contains(merged.Message, "mask_cover, high_product (") {
		t.Errorf("rules added from a callee: %v, %s", merged.Rules, merged.Message)
	}
	// A rule recorded by one verification is not carried into the next.
	after := verifyCase(t, "add_asm: (left, right: u32) -> u32", "left + right", "  bind w0 = left\n  bind w1 = right\n  add w0, w0, w1\n  ret")
	if len(after.Rules) != 0 {
		t.Errorf("rules leaked into a later verdict: %v", after.Rules)
	}
}
