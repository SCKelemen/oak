package ast

import (
	"strconv"
	"strings"
)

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

// OutOfPackageName is the same spelling, given for the same reason to an
// identifier of a package other than the root that is spelled like a
// declaration of the root (docs/spec/83-modules.md section 3.4). The root's
// declarations keep their names in the one scope the checker has, and no
// other package names them: under this spelling the identifier names what
// its own package binds (a parameter, a local, a type parameter), and
// nothing where the package binds nothing (compiler/modules.go). A
// function of the root that is spelled like a builtin already has the
// spelling as its own, and is never among the names so given.
func OutOfPackageName(name string) string { return builtinShadowPrefix + name }

// BuiltinShadowed returns the name a program gave a function that carries
// the internal spelling, and whether it carries one.
func BuiltinShadowed(internal string) (name string, shadowed bool) {
	name, shadowed = strings.CutPrefix(internal, builtinShadowPrefix)
	return name, shadowed && name != ""
}

// A generic function declared inside a body (docs/spec/20-types.md section
// 11.2). Its instances are functions of the program, named by the template
// and the type arguments, and a body may declare a template under a name
// that another body, or the package, declares too. So the compiler knows
// such a template under a name of its own, which no program can write: it
// begins with a digit, counts the declarations of the unit, and has no
// `__`. The program's tree keeps the name the program wrote.
const localTemplatePrefix = "0in"

// LocalTemplateName is the name the compiler knows the n-th generic
// function declared inside a body under.
func LocalTemplateName(n int, name string) string {
	return localTemplatePrefix + strconv.Itoa(n) + "_" + name
}

// localTemplateSpelled reports how many bytes at the start of text spell
// the prefix of a LocalTemplateName: `0in`, digits, `_`.
func localTemplateSpelled(text string) int {
	if !strings.HasPrefix(text, localTemplatePrefix) {
		return 0
	}
	at := len(localTemplatePrefix)
	digits := at
	for at < len(text) && text[at] >= '0' && text[at] <= '9' {
		at++
	}
	if at == digits || at >= len(text) || text[at] != '_' {
		return 0
	}
	return at + 1
}

// SourceSpelling writes text the way the program spelled it: each internal
// spelling of BuiltinShadowName is replaced by the function's own name, so
// a diagnostic about `assert` says assert, and so is each spelling of
// LocalTemplateName.
func SourceSpelling(text string) string {
	if !strings.Contains(text, builtinShadowPrefix) && !strings.Contains(text, localTemplatePrefix) {
		return text
	}
	var out strings.Builder
	// Only at the start of a word: `x0fn_y` is some other text. What
	// follows a prefix that was taken away starts the word again, so the
	// two spellings may stand one before the other.
	start := true
	for at := 0; at < len(text); {
		if start {
			if strings.HasPrefix(text[at:], builtinShadowPrefix) {
				at += len(builtinShadowPrefix)
				continue
			}
			if skip := localTemplateSpelled(text[at:]); skip > 0 {
				at += skip
				continue
			}
		}
		out.WriteByte(text[at])
		start = !isWordByte(text[at])
		at++
	}
	return out.String()
}

func isWordByte(c byte) bool {
	return c == '_' || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}
