package codegen

// The names of a program against the macros of a unit's headers
// (docs/spec/90-backend.md, "C identifier mangling"; library request D73).
//
// A value name is written into C as the program spelled it unless the
// spelling is one the emitter knows to be taken (codegen/identifiers.go).
// What the headers of a unit define is not the emitter's to know: every
// target's C library has its own macros, and a target constant includes
// any header the program names (docs/spec/92-ffi.md section 2.11). A name
// that a header defines as an object-like macro is replaced wherever it
// stands. The C compiler then stops at what the replacement left, with
// words about a file the program's author never saw, or, where the
// replacement is another plain identifier (`#define sv_onstack sv_flags`
// in the <stdlib.h> of macOS), it does not stop: two variables of the
// program are one C variable, and the built program reads the wrong one.
//
// So the unit asks its own C compiler. For each distinct name it writes as
// the program spelled it, a line after the last header and before the
// first line that comes from the program compares the name with what the
// preprocessor makes of it, and a compiler that folds the comparison stops
// at an array of negative size whose name holds the name of the program:
//
//	OAK_NAME_IS_FREE(total);
//
// A function-like macro of the name is no macro of it here, as it is none
// where the name stands without a parenthesis after it, and a macro that
// is defined as its own name changes nothing. The C stage of a build
// reads the name out of the C compiler's words (StoppedNames) and reports
// it as a diagnostic of the program (compiler/header_names.go); a unit
// written out with --emit-c carries the lines to whoever compiles it.
//
// The lines need no list of names, hold on every target, and cost a
// declaration each. What they do not see is a declaration: a top-level
// binding spelled like a function a header declares is still the C
// compiler's to refuse.

import (
	"sort"
	"strings"
)

// nameStopPrefix begins the name of the array a stop line declares: after
// it stands the name of the program, as the unit spells it. The prefix is
// a family of the emitter's under oak_ (emitterFamilies), so no function
// or type of a program is spelled with it.
const nameStopPrefix = "oak_name_is_free_"

// nameStopMacro is the macro a stop line invokes.
const nameStopMacro = "OAK_NAME_IS_FREE"

// nameStopPrelude opens the stop lines of a unit. The comparison is of two
// string literals and is folded by GCC and by Clang, which are the
// compilers the guard admits; under another compiler the lines are left
// out, and a name that is a macro there meets the C compiler as it did.
// OAK_NAME_ takes whatever the name expands to, a replacement with a comma
// in it too, and writes it as a string.
const nameStopPrelude = `/* names of the program (docs/spec/90-backend.md, "C identifier mangling"): this
   file writes each of them as the program spelled it, so none may be a macro
   of a header included above. A C compiler that stops at a line below, at an
   array of negative size, has found one that is: the name wants another
   spelling in the Oak source. GCC and Clang fold the comparison. */
#if defined(__clang__) || defined(__GNUC__)
#define OAK_NAME_(...) #__VA_ARGS__
#define ` + nameStopMacro + `(name) typedef char ` + nameStopPrefix + `##name[ __builtin_strcmp(OAK_NAME_(name), #name) == 0 ? 1 : -1 ]
`

// headerNameStopMacro is the macro a stop line of a generated header
// invokes, and headerNameStopPrelude opens those lines
// (docs/spec/92-ffi.md section 2.6). A header is read under the macros of
// whoever includes it, so it asks the same question of its fields and
// payload members, where it is included. Two things differ from a unit's
// lines. The line declares an array and does not define a type: two
// headers that share a field name repeat the line in one file, a
// declaration may be repeated, and Clang under -std=c99 warns of a type
// defined twice. And a consumer can leave the lines out with one macro,
// since the consumer's own headers are the consumer's to order.
const headerNameStopMacro = "OAK_HEADER_NAME_IS_FREE"

const headerNameStopPrelude = `/* names of the Oak program (docs/spec/92-ffi.md section 2.6): the fields and
   payload members of the types below are written as the program spelled them.
   A macro of one of those names, defined where this header is included, would
   rename the member here and not in the object this header describes. Each
   line below stops a C or C++ compiler that folds its comparison, GCC or
   Clang, at an array of negative size when its name is such a macro. Include
   this header before the one that defines the macro, or define
   OAK_HEADER_NAMES_UNCHECKED before this header to leave the lines out. */
#if (defined(__clang__) || defined(__GNUC__)) && !defined(OAK_HEADER_NAMES_UNCHECKED)
#define OAK_HEADER_NAME_(...) #__VA_ARGS__
#define ` + headerNameStopMacro + `(name) extern char ` + nameStopPrefix + `##name[ __builtin_strcmp(OAK_HEADER_NAME_(name), #name) == 0 ? 1 : -1 ]
`

// nameWritten remembers that the unit writes spelled, a value name, as
// the program spelled it.
func (cg *CodeGenerator) nameWritten(spelled string) {
	if cg.writtenNames == nil {
		cg.writtenNames = make(map[string]struct{})
	}
	cg.writtenNames[spelled] = struct{}{}
}

// nameStops is the text spliced at namesOffset: one stop line for each
// name the unit wrote as the program spelled it, in the order of the
// names, so that the text is a function of the program. A unit that wrote
// none has no lines.
func (cg *CodeGenerator) nameStops() string {
	return cg.stopLines(nameStopPrelude, nameStopMacro)
}

// headerNameStops is nameStops for a generated header: the lines of the
// fields and payload members its types are written with.
func (cg *CodeGenerator) headerNameStops() string {
	return cg.stopLines(headerNameStopPrelude, headerNameStopMacro)
}

// stopLines writes the names the generator remembered, one invocation of
// macro for each, between prelude and the end of its guard.
func (cg *CodeGenerator) stopLines(prelude, macro string) string {
	if len(cg.writtenNames) == 0 {
		return ""
	}
	names := make([]string, 0, len(cg.writtenNames))
	size := len(prelude) + len("#endif\n\n")
	for name := range cg.writtenNames {
		names = append(names, name)
		size += len(macro) + len(name) + len("();\n")
	}
	sort.Strings(names)
	var stops strings.Builder
	stops.Grow(size)
	stops.WriteString(prelude)
	for _, name := range names {
		stops.WriteString(macro)
		stops.WriteByte('(')
		stops.WriteString(name)
		stops.WriteString(");\n")
	}
	stops.WriteString("#endif\n\n")
	return stops.String()
}

// StoppedNames reads what a C compiler said about a file that holds a unit
// of this package, and returns the names of the program whose stop lines
// it stopped at, in the order of the names. file is the name the compiler
// was given the text under, text what it was given: the unit, or a text
// that holds the unit, as the harness of `oak test` does.
//
// A stop line is told two ways. The array it declares is named after the
// name, and both compilers say the array's name: Clang "'oak_name_is_free_x'
// declared as an array with a negative size", GCC "size of array
// 'oak_name_is_free_x' is negative". And where the replacement of a macro
// leaves the line no declaration at all (a lone parenthesis), the error is
// at the line: Clang reports the stop line itself, GCC the line of the
// macro's definition with a note that names the stop line. A name is
// returned only when the text has its stop line, so no other error about a
// name of that shape is read as one.
func StoppedNames(words, file, text string) []string {
	if !strings.Contains(words, nameStopPrefix) && !strings.Contains(words, nameStopMacro) {
		return nil
	}
	lines := strings.Split(text, "\n")
	stopLine := func(number int) (string, bool) {
		if number < 1 || number > len(lines) {
			return "", false
		}
		name, isStop := strings.CutPrefix(lines[number-1], nameStopMacro+"(")
		if !isStop {
			return "", false
		}
		return strings.CutSuffix(name, ");")
	}
	declared := make(map[string]bool)
	for _, line := range lines {
		if name, isStop := strings.CutPrefix(line, nameStopMacro+"("); isStop {
			if name, whole := strings.CutSuffix(name, ");"); whole {
				declared[name] = true
			}
		}
	}
	found := make(map[string]bool)
	for _, line := range strings.Split(words, "\n") {
		isError := strings.Contains(line, " error: ") || strings.Contains(line, " fatal error: ")
		if isError {
			for rest := line; ; {
				at := strings.Index(rest, nameStopPrefix)
				if at < 0 {
					break
				}
				rest = rest[at+len(nameStopPrefix):]
				end := 0
				for end < len(rest) && (rest[end] == '_' || rest[end] >= '0' && rest[end] <= '9' || rest[end] >= 'A' && rest[end] <= 'Z' || rest[end] >= 'a' && rest[end] <= 'z') {
					end++
				}
				if name := rest[:end]; declared[name] {
					found[name] = true
				}
			}
		}
		if !isError && !strings.Contains(line, "in expansion of macro '"+nameStopMacro+"'") {
			continue
		}
		// <file>:<line>:<column>: ..., the file named as the compiler was
		// given it or by a path that ends in it.
		place, _, located := strings.Cut(line, ": ")
		if !located {
			continue
		}
		parts := strings.Split(place, ":")
		if len(parts) < 3 {
			continue
		}
		path := strings.Join(parts[:len(parts)-2], ":")
		if path != file && !strings.HasSuffix(path, "/"+file) {
			continue
		}
		number := 0
		for _, digit := range parts[len(parts)-2] {
			if digit < '0' || digit > '9' {
				number = -1
				break
			}
			number = number*10 + int(digit-'0')
		}
		if name, isStop := stopLine(number); isStop {
			found[name] = true
		}
	}
	names := make([]string, 0, len(found))
	for name := range found {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// NameStopsBegin reports the line of a preprocessed unit at which the stop
// lines begin: the definition of their macro. Every macro a header of the
// unit defines stands above it.
func NameStopsBegin(line string) bool {
	return strings.HasPrefix(line, "#define "+nameStopMacro+"(")
}
