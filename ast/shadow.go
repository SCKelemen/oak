package ast

import (
	"reflect"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/token"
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

// BuiltinShadowed returns the name a program gave a function that carries
// the internal spelling, and whether it carries one.
func BuiltinShadowed(internal string) (name string, shadowed bool) {
	name, shadowed = strings.CutPrefix(internal, builtinShadowPrefix)
	return name, shadowed && name != ""
}

// A type or a value the root package declares under a name the language
// means (docs/spec/83-modules.md section 3.4): the name of a builtin type,
// or of a builtin that is called by its name. Every other text of the
// program writes such a name for the language's, and the checker reads
// some of what is written with it by the spelling alone, so the root's
// declaration gives the name up: it stands in the flat program, and
// wherever the root's own text means it, under a spelling no program can
// write (compiler/builtin_shadow.go). The spelling begins with a digit and
// has no `__`, like the one above, and is not that one: a binder of
// function type under a called builtin's name takes BuiltinShadowName in
// any package, by the elaborator and by the checker, and a declaration of
// the root is no binder of another package.
const givenUpPrefix = "0own_"

// GivenUpName is the internal spelling of a type or a value the root
// declares under a name the language means.
func GivenUpName(name string) string { return givenUpPrefix + name }

// GivenUp returns the name a program gave a declaration that carries the
// spelling of GivenUpName, and whether it carries one.
func GivenUp(internal string) (name string, givenUp bool) {
	name, givenUp = strings.CutPrefix(internal, givenUpPrefix)
	return name, givenUp && name != ""
}

// An instance of a generic function (docs/spec/20-types.md section 11.2).
// The checker rewrites a call of the generic function to a call of the
// instance by name, and every stage looks that name up where the call
// stands: among the builtins, which are told from a function by the
// spelling of the callee, and in the scopes around the call. So the
// compiler knows the instance under a name no program can write, and no
// builtin has: it begins with a digit and has no `__`. The rest of it is
// the spelling the instance has in C and in a message, `same_u32` for
// `same` at `u32` (typechecker/genericfn.go).
const instancePrefix = "0spec_"

// InstanceName is the name the compiler knows an instance of a generic
// function under, given the instance's spelling.
func InstanceName(spelling string) string { return instancePrefix + spelling }

// InstanceNamed returns the spelling of an instance that carries the
// compiler's name for one, and whether it carries one.
func InstanceNamed(internal string) (spelling string, isInstance bool) {
	spelling, isInstance = strings.CutPrefix(internal, instancePrefix)
	return spelling, isInstance && spelling != ""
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
// GivenUpName, of LocalTemplateName and of InstanceName.
func SourceSpelling(text string) string {
	if !strings.Contains(text, builtinShadowPrefix) && !strings.Contains(text, givenUpPrefix) && !strings.Contains(text, localTemplatePrefix) && !strings.Contains(text, instancePrefix) {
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
			if strings.HasPrefix(text[at:], givenUpPrefix) {
				at += len(givenUpPrefix)
				continue
			}
			if strings.HasPrefix(text[at:], instancePrefix) {
				at += len(instancePrefix)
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

// RenameUses gives every identifier under root that is spelled from the
// spelling to, except a member label, which names nothing in scope: the
// name after a dot, the name of a variant, of a field accessor, of a
// method of an interface, and of a method (a function with a receiver).
// Binders are identifiers like any other, so a declaration under root that
// takes the name again is renamed with its uses and keeps its own scope.
// It is the walk the elaborator renames a declaration's uses with
// (compiler/builtin_shadow.go), for a stage that learns later that a name
// has to change: the checker, of a binding whose type it inferred
// (typechecker/called_binders.go).
func RenameUses(root any, from, to string) {
	if root == nil || from == to {
		return
	}
	renameUses(reflect.ValueOf(root), from, to, false)
}

var (
	tokenReflectType             = reflect.TypeOf(token.Token{})
	indexExpressionReflectType   = reflect.TypeOf(IndexExpression{})
	variantExpressionReflectType = reflect.TypeOf(VariantExpression{})
	variantPatternReflectType    = reflect.TypeOf(VariantPattern{})
	adtVariantReflectType        = reflect.TypeOf(ADTVariant{})
	interfaceMethodReflectType   = reflect.TypeOf(InterfaceMethod{})
	fieldAccessorReflectType     = reflect.TypeOf(FieldAccessorExpression{})
	functionStatementReflectType = reflect.TypeOf(FunctionStatement{})
)

// labelField reports whether the field of that name of a node holds a
// member label.
func labelField(node reflect.Value, field string) bool {
	switch node.Type() {
	case indexExpressionReflectType:
		return field == "Index" && node.FieldByName("Dot").Bool()
	case variantExpressionReflectType, variantPatternReflectType:
		return field == "Variant"
	case adtVariantReflectType, interfaceMethodReflectType:
		return field == "Name"
	case fieldAccessorReflectType:
		return field == "Field"
	case functionStatementReflectType:
		return field == "Name" && !node.FieldByName("Receiver").IsNil()
	}
	return false
}

func renameUses(v reflect.Value, from, to string, label bool) {
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			renameUses(v.Elem(), from, to, label)
		}
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		if id, isIdentifier := v.Interface().(*Identifier); isIdentifier {
			// A name the module pass resolved is no use of anything the
			// tree under root binds (ResolvedIdentifier).
			if !label && id.Value == from && id.Origin != ResolvedIdentifier {
				id.Value = to
			}
			return
		}
		renameUses(v.Elem(), from, to, label)
	case reflect.Struct:
		typ := v.Type()
		if typ == tokenReflectType {
			return
		}
		for i := 0; i < typ.NumField(); i++ {
			if field := typ.Field(i); field.IsExported() {
				renameUses(v.Field(i), from, to, label || labelField(v, field.Name))
			}
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			renameUses(v.Index(i), from, to, label)
		}
	case reflect.Map:
		for entries := v.MapRange(); entries.Next(); {
			renameUses(entries.Value(), from, to, label)
		}
	}
}
