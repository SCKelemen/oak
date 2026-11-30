package typechecker

// Extern bindings of variadic C functions (docs/spec/92-ffi.md section 2.3).
//
// An extern binding has a fixed parameter list. A C function declared with
// `...` takes its variable arguments by another convention than its fixed
// ones: on darwin/arm64 they go on the stack where a fixed parameter goes
// in a register, on x86-64 the caller counts the vector registers it used,
// on wasm32 they travel behind one extra pointer. A binding that spells a
// variable argument as a parameter, `open(path, flags, mode)`, therefore
// puts it where the function does not read it. `open` then creates the file
// with whatever the stack held, and nothing in the emitted C says so: the
// binding is Oak's own declaration, held against no header (the review's
// c-backend finding 13).
//
// Oak cannot see a C declaration, so it knows a function is variadic only
// from this table: the functions the C standard and POSIX declare with
// `...`, and a few every hosted C library shares, each with the number of
// its fixed parameters. A binding of one of them
//
//   - with exactly the fixed parameters is admitted and declared variadic
//     in the emitted C, so the call it makes, with no variable argument, is
//     the call C makes (`open(path, O_RDONLY)`, `fcntl(fd, F_GETFD)`);
//   - with any other number of parameters cannot be called correctly and
//     is refused (OAK-F0117);
//   - of `execl`, `execle` or `execlp` is refused whatever its parameters:
//     every call of those ends its variable arguments with a null pointer,
//     which no binding passes.
//
// A variadic function outside the table, a third-party library's or one a
// single platform declares so (`ptrace` and `prctl` on Linux, `shm_open` on
// Darwin), is not known to be one: its binding is the author's assertion,
// like every other fact of the signature.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
)

// CodeExternVariadic rejects an extern binding of a variadic C function
// that no call can make correctly: its parameters are not exactly the
// function's fixed ones, so a call would pass a variable argument as a
// fixed one or leave a fixed one out, or the function needs a variable
// argument on every call (docs/spec/92-ffi.md section 2.3).
const CodeExternVariadic = "OAK-F0117"

// variadicCFunction is one function C declares with a variable argument
// list: the number of parameters before the `...`, the declaration as its
// header spells it, and, for a function every call of which passes a
// variable argument, the function of fixed arity to bind in its place.
type variadicCFunction struct {
	fixed     int
	prototype string
	instead   string
}

// variadicCFunctions are the variadic functions of the C standard library
// (<stdio.h>, <wchar.h>) and of POSIX, the large-file spellings glibc gives
// three of them, and two extensions every hosted C library Oak targets
// declares alike. The checker does not know the target, so a refusal here
// must be right wherever the symbol is the C library's. A name that only
// some platforms make variadic (`shm_open`, `ptrace`), that only one
// platform has (`prctl`, `mremap`, `clone`: on Linux, where an integer
// variable argument travels as a fixed one does), or that a library of the
// program's own might well define otherwise (`err`, `warn`, `error`), is
// left out.
var variadicCFunctions = map[string]variadicCFunction{
	// ISO C, <stdio.h>
	"printf":   {fixed: 1, prototype: "int printf(const char *format, ...)"},
	"fprintf":  {fixed: 2, prototype: "int fprintf(FILE *stream, const char *format, ...)"},
	"sprintf":  {fixed: 2, prototype: "int sprintf(char *s, const char *format, ...)"},
	"snprintf": {fixed: 3, prototype: "int snprintf(char *s, size_t n, const char *format, ...)"},
	"scanf":    {fixed: 1, prototype: "int scanf(const char *format, ...)"},
	"fscanf":   {fixed: 2, prototype: "int fscanf(FILE *stream, const char *format, ...)"},
	"sscanf":   {fixed: 2, prototype: "int sscanf(const char *s, const char *format, ...)"},
	// ISO C, <wchar.h>
	"wprintf":  {fixed: 1, prototype: "int wprintf(const wchar_t *format, ...)"},
	"fwprintf": {fixed: 2, prototype: "int fwprintf(FILE *stream, const wchar_t *format, ...)"},
	"swprintf": {fixed: 3, prototype: "int swprintf(wchar_t *s, size_t n, const wchar_t *format, ...)"},
	"wscanf":   {fixed: 1, prototype: "int wscanf(const wchar_t *format, ...)"},
	"fwscanf":  {fixed: 2, prototype: "int fwscanf(FILE *stream, const wchar_t *format, ...)"},
	"swscanf":  {fixed: 2, prototype: "int swscanf(const wchar_t *s, const wchar_t *format, ...)"},
	// POSIX
	"open":      {fixed: 2, prototype: "int open(const char *path, int oflag, ...)"},
	"openat":    {fixed: 3, prototype: "int openat(int fd, const char *path, int oflag, ...)"},
	"fcntl":     {fixed: 2, prototype: "int fcntl(int fildes, int cmd, ...)"},
	"dprintf":   {fixed: 2, prototype: "int dprintf(int fildes, const char *format, ...)"},
	"syslog":    {fixed: 2, prototype: "void syslog(int priority, const char *format, ...)"},
	"sem_open":  {fixed: 2, prototype: "sem_t *sem_open(const char *name, int oflag, ...)"},
	"mq_open":   {fixed: 2, prototype: "mqd_t mq_open(const char *name, int oflag, ...)"},
	"semctl":    {fixed: 3, prototype: "int semctl(int semid, int semnum, int cmd, ...)"},
	"ulimit":    {fixed: 1, prototype: "long ulimit(int cmd, ...)"},
	"strfmon":   {fixed: 3, prototype: "ssize_t strfmon(char *s, size_t maxsize, const char *format, ...)"},
	"strfmon_l": {fixed: 4, prototype: "ssize_t strfmon_l(char *s, size_t maxsize, locale_t locale, const char *format, ...)"},
	// The request is an `unsigned long` in glibc and on Darwin, an `int`
	// in POSIX and musl; the `...` follows it in all of them.
	"ioctl": {fixed: 2, prototype: "int ioctl(int fildes, unsigned long request, ...)"},
	// The variable arguments are the rest of the argument list and the
	// null pointer that ends it (then the environment, for execle): no
	// call is without one.
	"execl":  {fixed: 2, prototype: "int execl(const char *path, const char *arg0, ...)", instead: "execv"},
	"execle": {fixed: 2, prototype: "int execle(const char *path, const char *arg0, ...)", instead: "execve"},
	"execlp": {fixed: 2, prototype: "int execlp(const char *file, const char *arg0, ...)", instead: "execvp"},
	// The large-file spellings of glibc.
	"open64":   {fixed: 2, prototype: "int open64(const char *path, int oflag, ...)"},
	"openat64": {fixed: 3, prototype: "int openat64(int fd, const char *path, int oflag, ...)"},
	"fcntl64":  {fixed: 2, prototype: "int fcntl64(int fildes, int cmd, ...)"},
	// Extensions glibc, musl, bionic and Darwin share.
	"asprintf": {fixed: 2, prototype: "int asprintf(char **strp, const char *format, ...)"},
	"syscall":  {fixed: 1, prototype: "long syscall(long number, ...)"},
}

// VariadicCFunction reports whether symbol names a C function known to
// take a variable argument list, with the number of its fixed parameters
// and its C declaration.
func VariadicCFunction(symbol string) (fixed int, prototype string, variadic bool) {
	function, known := variadicCFunctions[symbol]
	return function.fixed, function.prototype, known
}

// ExternCParameters counts the parameters an extern binding has in C: one
// for each of its own, two for a Buffer, which crosses as its pointer and
// its element count (docs/spec/92-ffi.md section 2.8).
func ExternCParameters(fn *ast.FunctionStatement) int {
	count := 0
	for _, param := range fn.Parameters {
		count++
		if isBufferSyntax(param.Type) {
			count++
		}
	}
	return count
}

// ExternDeclaredVariadic reports whether an extern binding is declared
// with `...` in the emitted C: it binds a variadic C function by exactly
// its fixed parameters, so its call passes no variable argument, and the
// function is one a call without a variable argument can be made to.
func ExternDeclaredVariadic(fn *ast.FunctionStatement) bool {
	if fn == nil || fn.ExternSymbol == "" {
		return false
	}
	function, known := variadicCFunctions[fn.ExternSymbol]
	return known && function.instead == "" && ExternCParameters(fn) == function.fixed
}

// isBufferSyntax recognizes the type syntax Buffer[T] and Buffer[T, S].
func isBufferSyntax(typ ast.Expression) bool {
	index, isIndex := typ.(*ast.IndexExpression)
	if !isIndex {
		return false
	}
	if base, isBase := index.Left.(*ast.Identifier); isBase && base.Value == "Buffer" {
		return true
	}
	if inner, isInner := index.Left.(*ast.IndexExpression); isInner {
		base, isBase := inner.Left.(*ast.Identifier)
		return isBase && base.Value == "Buffer"
	}
	return false
}

// checkVariadicExtern refuses a binding of a variadic C function that no
// call can make correctly: one that does not spell exactly the function's
// fixed parameters, and any binding of a function that takes a variable
// argument on every call.
func (tc *TypeChecker) checkVariadicExtern(stmt *ast.FunctionStatement) {
	function, known := variadicCFunctions[stmt.ExternSymbol]
	if !known {
		return
	}
	passed := ExternCParameters(stmt)
	if function.instead == "" && passed == function.fixed {
		return
	}
	subject := fmt.Sprintf("extern binding %s cannot be called correctly: %s is variadic in C (`%s`)", stmt.Name.Value, stmt.ExternSymbol, function.prototype)
	switch {
	case function.instead != "":
		d := tc.addTypeDiagnostic(stmt.Name, CodeExternVariadic,
			subject+", and every call of it ends its variable arguments with a null pointer, which a binding does not pass")
		d.AddNote("a binding passes its own parameters as the function's fixed ones and nothing after them (docs/spec/92-ffi.md section 2.3)")
		d.AddHelp(fmt.Sprintf("bind %s, which takes the argument list as an array", function.instead))
	case passed > function.fixed:
		d := tc.addTypeDiagnostic(stmt.Name, CodeExternVariadic,
			fmt.Sprintf("%s, and the binding has %s where %s has %d before the `...`", subject, countOf(passed, "parameter"), stmt.ExternSymbol, function.fixed))
		d.AddNote("a parameter after the function's fixed ones would be a variable argument, and C passes those by another convention: on darwin/arm64 on the stack, where a fixed parameter goes in a register, so the function reads something else (docs/spec/92-ffi.md section 2.3)")
		d.AddHelp(fmt.Sprintf("bind %s with its %s when the call needs no variable argument, or bind a C function of fixed arity that makes the variadic call", stmt.ExternSymbol, countOf(function.fixed, "fixed parameter")))
	default:
		d := tc.addTypeDiagnostic(stmt.Name, CodeExternVariadic,
			fmt.Sprintf("%s, and the binding has %s where %s has %d before the `...`", subject, countOf(passed, "parameter"), stmt.ExternSymbol, function.fixed))
		d.AddNote("the function reads every one of its fixed parameters; a binding that leaves one out passes it nothing (docs/spec/92-ffi.md section 2.3)")
		d.AddHelp(fmt.Sprintf("give the binding the %s of %s", countOf(function.fixed, "fixed parameter"), stmt.ExternSymbol))
	}
}

// countOf spells a count with its noun: "1 parameter", "3 parameters".
func countOf(n int, noun string) string {
	if n == 1 {
		return fmt.Sprintf("1 %s", noun)
	}
	return fmt.Sprintf("%d %ss", n, noun)
}
