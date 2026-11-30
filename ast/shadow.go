package ast

import "strings"

// A function the root package declares under the name of a compiler builtin
// (docs/spec/83-modules.md section 3.4): a declaration of the package comes
// before a builtin, so a call of that name in the package names the
// function. Every later stage tells a builtin from a function by the
// spelling of the callee, so before checking the compiler renames such a
// function, in its declaration and wherever the package names it, to a
// spelling no stage reads as a builtin (compiler/builtin_shadow.go). The
// spelling begins with a digit, which no identifier of a program can, and
// has no `__`, so it is not the internal name of any package's member.
const builtinShadowPrefix = "0fn_"

// BuiltinShadowName is the internal spelling of a root function declared
// under the builtin name.
func BuiltinShadowName(name string) string { return builtinShadowPrefix + name }

// BuiltinShadowed returns the name a program gave a function that carries
// the internal spelling, and whether it carries one.
func BuiltinShadowed(internal string) (name string, shadowed bool) {
	name, shadowed = strings.CutPrefix(internal, builtinShadowPrefix)
	return name, shadowed && name != ""
}

// SourceSpelling writes text the way the program spelled it: each internal
// spelling of BuiltinShadowName is replaced by the function's own name, so
// a diagnostic about `assert` says assert.
func SourceSpelling(text string) string {
	if !strings.Contains(text, builtinShadowPrefix) {
		return text
	}
	var out strings.Builder
	for {
		at := strings.Index(text, builtinShadowPrefix)
		if at < 0 {
			out.WriteString(text)
			return out.String()
		}
		// Only at the start of a word: `x0fn_y` is some other text.
		if at > 0 && isWordByte(text[at-1]) {
			out.WriteString(text[:at+len(builtinShadowPrefix)])
			text = text[at+len(builtinShadowPrefix):]
			continue
		}
		out.WriteString(text[:at])
		text = text[at+len(builtinShadowPrefix):]
	}
}

func isWordByte(c byte) bool {
	return c == '_' || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}
