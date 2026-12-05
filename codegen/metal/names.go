package metal

// Names of the program in Metal (docs/spec/56-kernels.md section 5).
//
// Every name the program chose is written under a prefix of the emitter's
// own, always: a local, a parameter, a field, a record type, a helper, the
// kernel's function. A name written as the program spells it can be a
// word of the device's language: a keyword (`class`, `register`), a type
// or a function of its library (`uint`, `min`), a macro of its headers
// (`INT_MAX`, `NAN`). The device then rejects the text, or reads the name
// as something else. A list of such words cannot be kept whole: the
// device's library defines names its specification does not hold (the
// constants of C's limits and float headers, a library of type traits,
// the simd types), and the next system can add more. Under the prefix no
// word of that language, present or future, can meet a name of the
// program, and no list of them is needed.
//
// The spellings are injective, each in a family of its own, so two names
// of one kernel are never written alike:
//
//   - a value (a local, a parameter, a field): oak_id_<name>, the C
//     backend's prefix and its spelling of the name (codegen.CSpelling,
//     docs/spec/90-backend.md, "C identifier mangling");
//   - the length of a buffer: the buffer's spelling and `__len`; a scalar
//     that crosses in another type: its spelling and `__in`; the buffer
//     of a record parameter's field: the parameter's spelling, `__` and
//     the field's. No identifier of Oak holds `__`
//     (docs/spec/83-modules.md section 7), and the C spelling writes two
//     underscores together only before the `U` of a character it escapes
//     (`a_é` is `a__U0000e9`), which none of `len`, `in` and `oak_id_`
//     begins with. So none of the three is the spelling of a value, and
//     the two parts of a field's spelling are read apart in one way;
//   - a record type, a kernel's function and a helper: oak_ty__,
//     oak_kernel__ and oak_helper__ before the escaped name
//     (modules.Escape, which is injective and writes no `__`).
//
// Until 2026-12-04 a name was written as the program spelled it, and one
// of a list of some hundred words took an underscore after it, as did a
// name ending in `_len`. Locals `class` and `class_` of one kernel were
// both `class_`, the inner declaration hid the outer one, and the device
// read the wrong variable; a local named `signed` or `INT_MAX`, which the
// list lacked, was rejected by the device
// (docs/notes/library-language-requests-2026-11.md, D68).
//
// The host does not ask for a kernel by the function's spelling. The
// function carries `[[host_name("<name>")]]` (Metal Shading Language
// Specification, section 5.1.10), and the Metal API knows it by that
// name: the kernel's own, in the characters of ASCII (HostName). A kernel
// named `float`, `main` or `class` is asked for by that name. The
// attribute takes no string that is not an identifier's ("invalid string
// literal value for 'host_name' attribute", for a name with a zero width
// joiner), so a name outside ASCII is asked for by its C spelling, and
// the kernel's descriptor says so (`entry`).
//
// What the emitter writes after its runtime that is not under its prefix
// is in mslWords, and BareNames holds every emitted file to it.

import (
	"sort"
	"strings"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/modules"
)

const (
	valuePrefix  = "oak_id_"
	typePrefix   = "oak_ty__"
	kernelPrefix = "oak_kernel__"
	helperPrefix = "oak_helper__"
	lengthSuffix = "__len"
)

// LanguageVersion is the version of the Metal Shading Language the emitted
// text needs, major and minor: its 64-bit integers (`long`, `ulong`;
// Metal Shading Language Specification, section 2.1) and the host name of
// a kernel's function (section 5.1.10) are of Metal 2.2.
var LanguageVersion = [2]int{2, 2}

// Value is the spelling of a value's name: a local, a parameter, or a
// record's field as the member of its struct. A member is a value like
// another: written as the program names it, a field named `class` or
// `INT_MAX` is no member the device accepts.
func Value(name string) string {
	return valuePrefix + codegen.CSpelling(name)
}

// Length is the name of the length of a buffer that the program names: a
// buffer parameter, a window, or a record's buffer field as a member.
func Length(buffer string) string {
	return lengthOf(Value(buffer))
}

// lengthOf is the name of a buffer's length, for the buffer's spelling.
func lengthOf(spelled string) string {
	return spelled + lengthSuffix
}

// Crossed is the parameter in which a scalar crosses to the device where
// it crosses in another type than it has in the kernel (boundary.go): a
// Bool, which the first line of the body reads into the scalar's own name.
func Crossed(scalar string) string {
	return Value(scalar) + "__in"
}

// Field is the parameter that carries one field of a record parameter:
// the record crosses as its fields, each a buffer of its own.
func Field(parameter, field string) string {
	return Value(parameter) + "__" + Value(field)
}

// FieldLength is the length beside Field, for a field that is a buffer.
func FieldLength(parameter, field string) string {
	return lengthOf(Field(parameter, field))
}

// Record is the name of a record's struct. The record's name may be the
// one its package gives it (`tensor__Tensor2`).
func Record(name string) string {
	return typePrefix + modules.Escape(name)
}

// Function is the name of a kernel's function in the source. The host
// asks for the kernel by HostName.
func Function(kernel string) string {
	return kernelPrefix + modules.Escape(kernel)
}

// HostName is the name by which a host asks the compiled library for a
// kernel, the string of its function's `host_name` attribute: the
// kernel's own name where that is ASCII, and its C spelling
// (codegen.CSpelling, which is injective) where it is not.
func HostName(kernel string) string {
	return codegen.CSpelling(kernel)
}

// Helper is the name of a helper function that is specialized to no
// function-valued argument.
func Helper(name string) string {
	return helperPrefix + modules.Escape(name)
}

// words builds a set from whitespace-separated lists.
func words(lists ...string) map[string]bool {
	set := map[string]bool{}
	for _, list := range lists {
		for _, word := range strings.Fields(list) {
			set[word] = true
		}
	}
	return set
}

// mslWords are the words of the device's language that the emitter writes
// after its runtime, outside its own prefix: in a struct, a helper or a
// kernel. A name of the program is never one of them, because it is never
// written without the prefix.
var mslWords = words(
	// Declarations, statements and the two literals of a Bool.
	`kernel void static inline struct const return if else while for break true false`,
	// Address spaces (Metal Shading Language Specification, chapter 4).
	`device constant threadgroup`,
	// The types of a kernel's scalars and of the fault word (chapter 2).
	`bool char uchar short ushort int uint long ulong float atomic_uint`,
	// Attributes (chapter 5).
	`host_name buffer thread_position_in_grid threadgroup_position_in_grid thread_position_in_threadgroup`,
	// The library (chapter 6): conversions of bits, the float intrinsics,
	// the group's barrier and the simdgroup shuffle.
	`as_type precise sqrt fabs fma copysign floor ceil trunc round rint fmin fmax
	isnan isfinite isinf isnormal
	threadgroup_barrier mem_flags mem_threadgroup simd_shuffle_xor`,
)

// BareNames lists the identifiers of emitted text that are neither under
// the emitter's prefix nor words of mslWords. Comments and string
// literals are not read: the descriptors name the program's things as the
// program does, and a kernel's host name is its own. The text is what
// follows the runtime, whose functions name their own parameters.
//
// Emit refuses a file for which the list is not empty. A name of the
// program written bare would be on it, and so would a word the emitter
// began to write before mslWords had it.
func BareNames(text string) []string {
	seen := map[string]bool{}
	for _, line := range strings.Split(text, "\n") {
		for i := 0; i < len(line); {
			c := line[i]
			switch {
			case c == '/' && i+1 < len(line) && line[i+1] == '/':
				i = len(line)
			case c == '"':
				// A string literal, to its closing quote.
				i++
				for i < len(line) && line[i] != '"' {
					if line[i] == '\\' {
						i++
					}
					i++
				}
				i++
			case isDigit(c) || c == '.' && i+1 < len(line) && isDigit(line[i+1]):
				// A number with its suffix: `1u`, `3uL`, `2.0f`, `0x1p+3f`.
				i++
				for i < len(line) {
					d := line[i]
					if (d == '+' || d == '-') && strings.ContainsRune("eEpP", rune(line[i-1])) {
						i++
						continue
					}
					if !isWordByte(d) && d != '.' {
						break
					}
					i++
				}
			case isWordByte(c):
				from := i
				for i < len(line) && isWordByte(line[i]) {
					i++
				}
				if word := line[from:i]; !strings.HasPrefix(word, "oak_") && !mslWords[word] {
					seen[word] = true
				}
			default:
				i++
			}
		}
	}
	bare := make([]string, 0, len(seen))
	for word := range seen {
		bare = append(bare, word)
	}
	sort.Strings(bare)
	return bare
}

func isDigit(c byte) bool { return c >= '0' && c <= '9' }

func isWordByte(c byte) bool {
	return c == '_' || isDigit(c) || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= 0x80
}
