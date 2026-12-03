package compiler

import "github.com/SCKelemen/oak/modules"

// utf8Validator names the function the builtins is_valid_utf8 and
// str_from_utf8 lower to: the standard library's utf8.valid, under its
// internal name, when the loader took the library's `utf8` package into
// the build (docs/spec/70-strings.md section 8), and nothing otherwise. A
// backend asks here. It does not look a function up by this spelling: only
// the loader knows which package a function came from, and a function of
// the program that is merely spelled like the internal name is the
// program's own, whatever let the program spell it.
func utf8Validator(info *ModuleInfo) string {
	if info != nil && info.StandardLibrary["utf8"] {
		return modules.Mangle("utf8", "valid")
	}
	return ""
}
