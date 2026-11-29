package asm

import (
	"strings"
	"sync"
	"sync/atomic"
)

// Spelling rules (docs/spec/94-assembler.md §8 "Spelling rules").
//
// The verifier decides that two terms are equal by a linear normal form, by
// structural identity, or by diagrams. Before it compares, it rewrites some
// terms to a canonical spelling. Each such rewrite is a value identity
// whose algebra is machine-checked — in Lean, or by the bit-level decider
// in a test — but whose Go implementation is not: nothing proves that the
// matcher accepts only the shapes the identity is about. A verdict reached
// after a rule fired therefore rests on that rule's implementation as well
// as on the decision procedure, and says so: Verdict.Rules names every
// rule that fired while the verdict was decided, and a proven verdict's
// message ends with them.
//
// A rule is Beyond when the decider cannot itself confirm an instance of
// it: the equality it supplies is then one no other part of the verifier
// checks. Such a verdict is counted apart from the other proofs
// (VerdictProven with Verdict.Beyond()), and the rule validates each use on
// sampled operands before it fires (evidence, not proof).

// Rule is one spelling rule.
type Rule struct {
	// Name is the name a verdict carries.
	Name string
	// Statement is the identity, for all values of its operands.
	Statement string
	// Theorem is where the identity is machine-checked.
	Theorem string
	// Beyond marks an identity the bit-level decider cannot confirm at the
	// width it is used.
	Beyond bool
}

const (
	ruleMaskView = iota
	ruleMaskIdempotent
	ruleMaskCover
	rulePackedLow
	ruleShiftModulo
	ruleRotateSpelling
	rulePackedHigh
	rulePopcountOfWord
	ruleHighProduct
	ruleCount
)

// Rules is the catalog, indexed by the constants above. What is unproved
// of every entry is the same: that the Go matcher fires only on terms of
// the stated shape and builds the stated right-hand side.
var Rules = [ruleCount]Rule{
	ruleMaskView:       {Name: "mask_view", Statement: "a parameter read at a narrower width, under a low-ones mask covering its significant bits, is that view zero-extended", Theorem: "Oak.BitwiseCanonical.and_lowMask_eq_zeroExtend_truncate"},
	ruleMaskIdempotent: {Name: "mask_idempotent", Statement: "(x & m) & m = x & m", Theorem: "Oak.BitwiseCanonical.and_same_mask_idempotent"},
	ruleMaskCover:      {Name: "mask_cover", Statement: "x & (2^k - 1) = x when x < 2^k", Theorem: "Oak.BitwiseCanonical.and_lowMask_eq_self_of_high_zero"},
	rulePackedLow:      {Name: "packed_low", Statement: "(lo | (hi << k)) & (2^k - 1) = lo when lo < 2^k", Theorem: "no Lean theorem states this form; its mask step is Oak.BitwiseCanonical.and_lowMask_eq_self_of_high_zero"},
	ruleShiftModulo:    {Name: "shift_modulo", Statement: "a shift by a multiple of the width, counts taken modulo the width, is the operand", Theorem: "Oak.BitwiseCanonical.shiftLeft_normalized_zero, shiftRight_normalized_zero, arithShiftRight_normalized_zero"},
	ruleRotateSpelling: {Name: "rotate_spelling", Statement: "x ror k = (x >> k) | (x << (w - k)) for 0 < k < w, w in {32, 64}", Theorem: "Oak.BitwiseCanonical.rotateRight32_eq_shift_or, rotateRight64_eq_shift_or"},
	rulePackedHigh:     {Name: "packed_high", Statement: "(lo | (hi << k)) >> k = hi & (2^(w-k) - 1) when lo < 2^k", Theorem: "Oak.BitwiseCanonical.packed_shiftRight_eq_masked_hi, packed_shiftRight_commuted_eq_masked_hi"},
	rulePopcountOfWord: {Name: "popcount_of_word", Statement: "the 8-bit sum of the population counts of the eight bytes of a zero-extended 32- or 64-bit word is the word's population count", Theorem: "decided at the bit level at both widths by asm.TestPopcountOfWordIsTheLaneSum"},
	ruleHighProduct:    {Name: "high_product", Statement: "aH*bH + (middle >> 32) + (cross >> 32) = floor(a*b / 2^64), with middle = aH*bL + ((aL*bL) >> 32) and cross = (middle & (2^32 - 1)) + aL*bH over the 32-bit halves of two 64-bit words", Theorem: "Oak.Stdlib.Bits.by_parts_high_is_umulh", Beyond: true},
}

// ruleUse records the rules that fire while one verification runs. Verify
// holds verifyMu for its whole run, so the bits belong to that run alone:
// the verifier's own goroutines (the diagram orders) are joined before a
// verdict is returned and fire no rule.
var (
	verifyMu sync.Mutex
	ruleUse  atomic.Uint32
)

// noteRule records that a rule fired.
func noteRule(rule int) { ruleUse.Or(1 << uint(rule)) }

// firedRules lists the rules recorded since the last reset, in catalog
// order.
func firedRules() []string {
	bits := ruleUse.Load()
	var names []string
	for rule := range Rules {
		if bits&(1<<uint(rule)) != 0 {
			names = append(names, Rules[rule].Name)
		}
	}
	return names
}

// RuleNamed finds a rule of the catalog.
func RuleNamed(name string) (Rule, bool) {
	for _, rule := range Rules {
		if rule.Name == name {
			return rule, true
		}
	}
	return Rule{}, false
}

// Beyond reports a verdict that rests on a rule the decider cannot itself
// confirm.
func (v Verdict) Beyond() bool {
	for _, name := range v.Rules {
		if rule, known := RuleNamed(name); known && rule.Beyond {
			return true
		}
	}
	return false
}

// rulesNote is the end of a proven verdict's message: the rules it used,
// a Beyond rule with the theorem its identity rests on.
func rulesNote(names []string) string {
	if len(names) == 0 {
		return ""
	}
	parts := make([]string, 0, len(names))
	for _, name := range names {
		if rule, known := RuleNamed(name); known && rule.Beyond {
			parts = append(parts, name+" ("+rule.Theorem+"; not decided by the verifier)")
			continue
		}
		parts = append(parts, name)
	}
	return " [using spelling rules: " + strings.Join(parts, ", ") + "]"
}

// WithRules adds rules a verdict depends on from outside its own run — a
// callee's realization, proved under them — and restates the message.
func (v Verdict) WithRules(names []string) Verdict {
	seen := map[string]bool{}
	for _, name := range v.Rules {
		seen[name] = true
	}
	added := false
	for _, name := range names {
		if !seen[name] {
			seen[name] = true
			added = true
		}
	}
	if !added {
		return v
	}
	var merged []string
	for _, rule := range Rules {
		if seen[rule.Name] {
			merged = append(merged, rule.Name)
		}
	}
	if note := rulesNote(v.Rules); note != "" {
		v.Message = strings.TrimSuffix(v.Message, note)
	}
	v.Rules = merged
	if v.Kind == VerdictProven {
		v.Message += rulesNote(merged)
	}
	return v
}
