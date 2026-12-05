package asm

import "strings"

// The reasons for which the verifier does not lower an Oak body that say
// it could not give an operand a type or a width. A unit declined for one
// of them is not like a unit declined for a call it cannot follow or a
// budget it ran out of: the lane lowered the body at a type of its own
// choosing, and nothing checked the choice. Three of the lane's wrong
// values stood in such units (docs/spec/94-assembler.md §9, "A body the
// verifier does not type"). The native backend leaves such a function to
// the C backend (UntypedBody).
//
// Each is the text of a reason as the lowering gives it, or the part of
// it that does not vary; untyped_body_test.go holds that every reason of
// the lowering that speaks of an unknown type or width, or of the
// checker's context, is here.
var untypedBodyReasons = []string{
	"an inferred local without an unambiguous source primitive type",
	"a comparison with no parameter operand (its width is unknown)",
	contextTypedReason,
	floatLiteralCompositeReason,
	"a float literal outside a float context",
	"a negation or complement of an operand of unknown type",
	"an arithmetic operand with unknown result width",
	"from an operand of unknown width",
}

// ownBodyReason is how a trusted verdict introduces a reason of the
// unit's own body, as against one of a callee's ("a call to f whose body
// contains …"), whose lowering is that callee's.
const ownBodyReason = "not verified (the Oak body contains "

// UntypedBody reports a verdict that declined the unit because the
// verifier could not type its own body, with the reason.
func UntypedBody(v Verdict) (string, bool) {
	if v.Kind != VerdictTrusted {
		return "", false
	}
	at := strings.Index(v.Message, ownBodyReason)
	if at < 0 {
		return "", false
	}
	own := v.Message[at+len(ownBodyReason):]
	for _, reason := range untypedBodyReasons {
		if strings.HasPrefix(own, reason) || (strings.HasPrefix(own, "conversion to ") && strings.Contains(own, reason)) {
			return reason, true
		}
	}
	return "", false
}
