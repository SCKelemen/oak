package codegen

import "strings"

// The names the emitter writes where it cannot emit
// (docs/spec/90-backend.md section 8, section 5b).
//
// The emitter fails closed. Where it meets a shape it has no C for it
// returns an error, or writes a name the generated C never declares, so
// that the C compiler stops on it: a defect of the emitter ends a build
// and never becomes a program that computes something else. A program
// `oak vet` accepts must not reach one (road map gate G12), so each of
// these places stands behind a check that refuses the program first, or is
// one no program reaches. refusal_sites_test.go holds every place to that
// record.

// FailClosedPrefixes are the beginnings of every name the emitter writes
// for what it cannot emit. A name of the generated C that begins with one
// is such a name, and the emitter writes no other name for a refusal.
var FailClosedPrefixes = []string{
	"OAK_UNSUPPORTED_",
	"OAK_UNRESOLVED_",
	"OAK_UNKNOWN_",
	"OAK_INVALID_",
	"OAK_UNCALLABLE_",
	"OAK_CONTEXTUAL_",
	"OAK_CHECKED_ARITHMETIC_NEEDS_",
	"OAK_CHECKED_CONVERSION_NEEDS_",
	"OAK_ATOMIC_CELL_MUST_",
	"OAK_ATOMIC_INITIALIZER_MUST_",
	"OAK_FLOAT_LITERAL_OUT_",
	"OAK_GLOBAL_INITIALIZER_NOT_",
	"OAK_GLOBAL_NEEDS_",
	"OAK_MONOMORPHIZATION_NAME_",
}

// FailClosedName returns the first name in emitted C that the emitter wrote
// for something it could not emit, or "".
func FailClosedName(code string) string {
	first, found := len(code), ""
	for _, prefix := range FailClosedPrefixes {
		for from := 0; from < first; {
			at := strings.Index(code[from:], prefix)
			if at < 0 || from+at >= first {
				break
			}
			at += from
			// A name begins where an identifier begins: OAK_INVALID_X in
			// MY_OAK_INVALID_X is no name of the emitter's.
			if at > 0 && identifierByte(code[at-1]) {
				from = at + 1
				continue
			}
			end := at
			for end < len(code) && identifierByte(code[end]) {
				end++
			}
			first, found = at, code[at:end]
			break
		}
	}
	return found
}

func identifierByte(b byte) bool {
	return b == '_' || b >= 'A' && b <= 'Z' || b >= 'a' && b <= 'z' || b >= '0' && b <= '9'
}
