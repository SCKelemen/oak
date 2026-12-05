// Package modules implements the pure decision procedures of the Oak module
// system (docs/spec/83-modules.md): injective package-qualified naming,
// dependency ordering, import-path validation, manifest parsing, minimal
// version selection, and the visibility/sealing lookup rule. Nothing here
// touches the filesystem or the syntax tree; the compiler's loader
// (compiler/modules.go) drives these procedures. The functions are kept as
// line-for-line transliterations of `Oak.Modules` (Lean), which proves their
// laws.
package modules

import (
	"fmt"
	"strings"
)

// Separator joins the escaped package path and the escaped declaration name
// in an internal (mangled) name. Escaped text never contains two adjacent
// underscores, so the first occurrence of Separator is the unique split
// point (Oak.Modules.Mangle.decode_mangle).
const Separator = "__"

// Escape maps a package path or identifier to the alphabet `[A-Za-z0-9_]`
// such that no two consecutive underscores ever appear in the output:
//
//	ASCII letter or digit -> itself
//	'_'                   -> "_u"
//	'/'                   -> "_s"
//	'.'                   -> "_d"
//	'-'                   -> "_h"
//	any other code point  -> "_x" + six lowercase hex digits
//
// Every '_' in the output is followed by one of `u s d h x`, never by '_'.
// Escape is injective (Oak.Modules.Mangle.unescape_escape).
func Escape(text string) string {
	var out strings.Builder
	for _, r := range text {
		switch {
		case isASCIIAlnum(r):
			out.WriteRune(r)
		case r == '_':
			out.WriteString("_u")
		case r == '/':
			out.WriteString("_s")
		case r == '.':
			out.WriteString("_d")
		case r == '-':
			out.WriteString("_h")
		default:
			fmt.Fprintf(&out, "_x%06x", r)
		}
	}
	return out.String()
}

// Unescape inverts Escape. It reports false for text that Escape cannot
// have produced (a lone '_', an unknown escape letter, a non-alphanumeric
// literal character, or a malformed hex run).
func Unescape(text string) (string, bool) {
	var out strings.Builder
	runes := []rune(text)
	for i := 0; i < len(runes); i++ {
		r := runes[i]
		if r != '_' {
			if !isASCIIAlnum(r) {
				return "", false
			}
			out.WriteRune(r)
			continue
		}
		if i+1 >= len(runes) {
			return "", false
		}
		i++
		switch runes[i] {
		case 'u':
			out.WriteRune('_')
		case 's':
			out.WriteRune('/')
		case 'd':
			out.WriteRune('.')
		case 'h':
			out.WriteRune('-')
		case 'x':
			// Six hex digits must follow at runes[i+1 .. i+6].
			if i+7 > len(runes) {
				return "", false
			}
			value := rune(0)
			for _, h := range runes[i+1 : i+7] {
				d, ok := hexDigit(h)
				if !ok {
					return "", false
				}
				value = value*16 + rune(d)
			}
			out.WriteRune(value)
			i += 6
		default:
			return "", false
		}
	}
	return out.String(), true
}

// Mangle produces the internal name of declaration `name` owned by the
// package at import path `path`. The result is a valid Oak and C identifier
// fragment that user code can never spell, because identifiers containing
// Separator are reserved (Reserved).
func Mangle(path, name string) string {
	return Escape(path) + Separator + Escape(name)
}

// Demangle recovers the package path and declaration name of a mangled
// internal name. It reports false for text that is not a canonical mangling.
func Demangle(internal string) (path, name string, ok bool) {
	index := strings.Index(internal, Separator)
	if index < 0 {
		return "", "", false
	}
	path, ok = Unescape(internal[:index])
	if !ok {
		return "", "", false
	}
	name, ok = Unescape(internal[index+len(Separator):])
	if !ok {
		return "", "", false
	}
	if Mangle(path, name) != internal {
		return "", "", false
	}
	return path, name, true
}

// Reserved reports whether an identifier spelled by user code collides with
// the internal-name space: identifiers containing two adjacent underscores
// are reserved for the compiler (and, as it happens, for C).
func Reserved(identifier string) bool {
	return strings.Contains(identifier, Separator)
}

// SpecializationPrefix begins the symbol of an instance of a generic
// declaration whose customary symbol is taken. `Idx[Thread]` is `Idx_Thread`
// unless a declaration or another instance holds that spelling; then it is
// `__oak_spec__Idx__Thread__` (typechecker.Instantiation.ChooseName,
// docs/spec/20-types.md section 11.2). Like a package-qualified name it is
// one user code cannot spell (Reserved).
const SpecializationPrefix = Separator + "oak_spec" + Separator

// Specialization builds that symbol: the prefix, then the escaped name of
// the generic declaration and each escaped argument, every one followed by
// Separator. Escaped text never contains Separator, so every boundary is
// kept, underscores inside a name included
// (Oak.Monomorphization.encodeArgs_injective).
func Specialization(declaration string, args []string) string {
	var out strings.Builder
	out.WriteString(SpecializationPrefix)
	out.WriteString(Escape(declaration))
	out.WriteString(Separator)
	for _, arg := range args {
		out.WriteString(Escape(arg))
		out.WriteString(Separator)
	}
	return out.String()
}

// DemangleSpecialization recovers the generic declaration and the arguments
// of a symbol Specialization built. It reports false for any other text.
func DemangleSpecialization(symbol string) (declaration string, args []string, ok bool) {
	rest, isSymbol := strings.CutPrefix(symbol, SpecializationPrefix)
	if !isSymbol || !strings.HasSuffix(rest, Separator) {
		return "", nil, false
	}
	components := strings.Split(strings.TrimSuffix(rest, Separator), Separator)
	for i, component := range components {
		text, valid := Unescape(component)
		if !valid || text == "" {
			return "", nil, false
		}
		components[i] = text
	}
	return components[0], components[1:], true
}

// The path of an instance of a generic package is the generic package's
// path, InstanceMark, and the atoms of the arguments joined by AtomSeparator
// (docs/spec/83-modules.md sections 6.7 and 7). An import path holds no
// InstanceMark and an atom neither it nor AtomSeparator, so the path
// decodes in one way, and two instances have one path only where they are
// one generic package at the same arguments.
const (
	InstanceMark  = "@"
	AtomSeparator = ","
)

// InstancePath is the path of the instance of the generic package at
// template whose arguments have the atoms given.
func InstancePath(template string, atoms []string) string {
	return template + InstanceMark + strings.Join(atoms, AtomSeparator)
}

// arrayAtomHead stands where the name of a generic type stands in the atom
// of an application, for an array type: no declaration is spelled so.
const arrayAtomHead = "[]"

// ApplicationAtom is the atom of an argument that applies a generic type
// to arguments, `Box[u8]`, given the atom of the type and of each
// argument. It is the encoding of Specialization, which keeps every
// boundary: joined with an underscore, `Box[u8]` and a type named Box_u8
// were one atom, and the two imports one instance.
func ApplicationAtom(head string, args []string) string {
	return Specialization(head, args)
}

// ArrayAtom is the atom of an argument that is an array type, `[2]u8`,
// given the atom of its length and of its element.
func ArrayAtom(length, element string) string {
	return Specialization(arrayAtomHead, []string{length, element})
}

// spellInstancePath writes the path of a package as a message may print
// it: the atoms of an instance's arguments are names of the elaborated
// program, and each is spelled as the source spells it.
func spellInstancePath(path string) string {
	template, rest, isInstance := strings.Cut(path, InstanceMark)
	if !isInstance {
		return path
	}
	// A nested module of an instance has its name after the atoms.
	below := ""
	if slash := strings.IndexByte(rest, '/'); slash >= 0 {
		rest, below = rest[:slash], rest[slash:]
	}
	atoms := strings.Split(rest, AtomSeparator)
	for i, atom := range atoms {
		atoms[i] = DemangleText(atom)
	}
	return template + InstanceMark + strings.Join(atoms, AtomSeparator) + below
}

// DemangleText rewrites every canonical mangled name inside free text to its
// source spelling, so diagnostics rendered from the elaborated program read
// as the programmer wrote them: a package-qualified name to `path.name`, and
// the symbol of an instance (SpecializationPrefix) to the application the
// source writes, `Idx[Thread]`. Neither is a name a message may print: a
// program cannot spell it, and its reader did not write it
// (docs/spec/15-diagnostics.md section 4).
//
// A package has a path and a member has a name, so a word with nothing
// before the separator or nothing after it is no internal name: the
// separator alone (`__`), which a message about the reservation names, and
// a C identifier a program binds (`__error`, a section `__DATA`) are left
// as they are. The text is the compiler's own. Text that quotes what the
// program wrote is not handed to this function: a reserved identifier
// (`utf8__valid` in the diagnostic that refuses it) and the name of a file
// read like internal names and are none (diagnostic.Diagnostic.Rendered).
func DemangleText(text string) string {
	var out strings.Builder
	i := 0
	for i < len(text) {
		if !isIdentStart(text[i]) {
			out.WriteByte(text[i])
			i++
			continue
		}
		j := i
		for j < len(text) && isIdentByte(text[j]) {
			j++
		}
		word := text[i:j]
		if declaration, args, ok := DemangleSpecialization(word); ok && declaration == arrayAtomHead && len(args) == 2 {
			// The atom of an array type (ArrayAtom): its length and its
			// element, as the source writes the type.
			out.WriteByte('[')
			out.WriteString(DemangleText(args[0]))
			out.WriteByte(']')
			out.WriteString(DemangleText(args[1]))
		} else if ok {
			// A component is itself a name of the elaborated program: a
			// package-qualified declaration, or another instance.
			out.WriteString(DemangleText(declaration))
			out.WriteByte('[')
			for k, arg := range args {
				if k > 0 {
					out.WriteString(", ")
				}
				out.WriteString(DemangleText(arg))
			}
			out.WriteByte(']')
		} else if path, name, ok := Demangle(word); ok && path != "" && name != "" {
			// The package may be an instance of a generic package, whose
			// path holds the names of its arguments.
			out.WriteString(spellInstancePath(path))
			out.WriteByte('.')
			out.WriteString(name)
		} else {
			out.WriteString(word)
		}
		i = j
	}
	return out.String()
}

func isASCIIAlnum(r rune) bool {
	return ('a' <= r && r <= 'z') || ('A' <= r && r <= 'Z') || ('0' <= r && r <= '9')
}

func isIdentStart(b byte) bool {
	return ('a' <= b && b <= 'z') || ('A' <= b && b <= 'Z') || b == '_'
}

func isIdentByte(b byte) bool {
	return isIdentStart(b) || ('0' <= b && b <= '9')
}

func hexDigit(r rune) (int, bool) {
	switch {
	case '0' <= r && r <= '9':
		return int(r - '0'), true
	case 'a' <= r && r <= 'f':
		return int(r-'a') + 10, true
	}
	return 0, false
}

// OpenBind is the loader's check for `open import(path)`
// (docs/spec/83-modules.md section 3.2), a transliteration of
// Oak.Modules.OpenImports.openBind: given the names the importing package
// already binds and the opened package's exports, it either rejects — some
// export is already bound, returned as the offending names — or accepts and
// binds exactly the exports. Acceptance never rebinds a name, so what an
// identifier means never depends on precedence.
func OpenBind(bound func(name string) bool, exports []string) (names []string, collisions []string) {
	for _, name := range exports {
		if bound(name) {
			collisions = append(collisions, name)
		}
	}
	if len(collisions) != 0 {
		return nil, collisions
	}
	return append([]string(nil), exports...), nil
}
