package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A binding of a variadic C function (docs/spec/92-ffi.md section 2.3;
// review: c-backend finding 13). With exactly the function's fixed
// parameters the binding stands, and the backend declares it variadic;
// with more, it would pass a variable argument as a fixed one, and with
// fewer it would leave a fixed one out: both are OAK-F0117 at the binding.
// So is every binding of a function that takes a variable argument on
// every call.
func TestExternBindingOfAVariadicFunction(t *testing.T) {
	tests := []struct {
		name, input string
		// want is a fragment of the one OAK-F0117, or "" when the binding
		// stands.
		want string
	}{
		{"open with a mode", `c_open: (path: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("open")`,
			"extern binding c_open cannot be called correctly: open is variadic in C (`int open(const char *path, int oflag, ...)`), and the binding has 3 parameters where open has 2 before the `...`"},
		{"printf with an argument", `c_printf: (fmt: c.String, a: c.Int): c.Int = c.extern("printf")`,
			"the binding has 2 parameters where printf has 1 before the `...`"},
		{"fcntl with an argument", `c_fcntl: (fd: c.Int, cmd: c.Int, arg: c.Int): c.Int = c.extern("fcntl")`,
			"the binding has 3 parameters where fcntl has 2 before the `...`"},
		{"ioctl with an argument", `c_ioctl: (fd: c.Int, request: c.ULong, arg: c.Ptr): c.Int = c.extern("ioctl")`,
			"the binding has 3 parameters where ioctl has 2 before the `...`"},
		{"snprintf with an argument", `c_snprintf: (s: c.Ptr, n: c.Size, fmt: c.String, a: c.Int): c.Int = c.extern("snprintf")`,
			"the binding has 4 parameters where snprintf has 3 before the `...`"},
		{"openat with a mode", `c_openat: (dir: c.Int, path: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("openat")`,
			"the binding has 4 parameters where openat has 3 before the `...`"},
		{"execl with its arguments", `c_execl: (path: c.String, arg0: c.String, arg1: c.String, end: c.Ptr): c.Int = c.extern("execl")`,
			"extern binding c_execl cannot be called correctly: execl is variadic in C (`int execl(const char *path, const char *arg0, ...)`), and every call of it ends its variable arguments with a null pointer, which a binding does not pass"},
		{"execl by its fixed parameters", `c_execl: (path: c.String, arg0: c.String): c.Int = c.extern("execl")`,
			"every call of it ends its variable arguments with a null pointer"},
		{"execlp by its fixed parameters", `c_execlp: (file: c.String, arg0: c.String): c.Int = c.extern("execlp")`,
			"= help: bind execvp, which takes the argument list as an array"},
		{"execle by its fixed parameters", `c_execle: (path: c.String, arg0: c.String): c.Int = c.extern("execle")`,
			"= help: bind execve, which takes the argument list as an array"},
		{"open without its flags", `c_open: (path: c.String): c.Int = c.extern("open")`,
			"the binding has 1 parameter where open has 2 before the `...`"},
		{"printf without a format", `c_printf: (): c.Int = c.extern("printf")`,
			"the binding has 0 parameters where printf has 1 before the `...`"},

		{"open by its fixed parameters", `c_open: (path: c.String, flags: c.Int): c.Int = c.extern("open")`, ""},
		{"printf by its fixed parameter", `c_printf: (fmt: c.String): c.Int = c.extern("printf")`, ""},
		{"fcntl by its fixed parameters", `c_fcntl: (fd: c.Int, cmd: c.Int): c.Int = c.extern("fcntl")`, ""},
		{"ioctl by its fixed parameters", `c_ioctl: (fd: c.Int, request: c.ULong): c.Int = c.extern("ioctl")`, ""},

		// Functions of fixed arity, some beside a variadic sibling.
		{"creat", `c_creat: (path: c.String, mode: c.Int): c.Int = c.extern("creat")`, ""},
		{"close", `c_close: (fd: c.Int): c.Int = c.extern("close")`, ""},
		{"read", `c_read: (fd: c.Int, buf: c.Ptr, n: c.Size): c.Long = c.extern("read")`, ""},
		{"puts", `c_puts: (s: c.String): c.Int = c.extern("puts")`, ""},
		{"putchar", `c_putchar: (ch: c.Int): c.Int = c.extern("putchar")`, ""},
		{"strlen", `c_strlen: (s: c.String): c.UInt64 = c.extern("strlen")`, ""},
		{"vprintf takes a va_list, not a variable argument list", `c_vprintf: (fmt: c.String, args: c.Ptr): c.Int = c.extern("vprintf")`, ""},
		{"execv", `c_execv: (path: c.String, argv: c.Ptr): c.Int = c.extern("execv")`, ""},
		{"execve", `c_execve: (path: c.String, argv: c.Ptr, envp: c.Ptr): c.Int = c.extern("execve")`, ""},
		// Variadic on one platform only, or the name of something else on
		// another: not in the table.
		{"shm_open as Linux declares it", `c_shm_open: (name: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("shm_open")`, ""},
		{"a library's clone", `c_clone: (object: c.Ptr): c.Ptr = c.extern("clone")`, ""},
		{"posix_spawn_file_actions_addopen", `addopen: (actions: c.Ptr, fd: c.Int, path: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("posix_spawn_file_actions_addopen")`, ""},
		{"a library's own function", `mylib_log: (fmt: c.String, a: c.Int, b: c.Int): () = c.extern("mylib_log")`, ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tc := setupTypeChecker(tt.input)
			tc.CheckProgram(parseProgram(tt.input))
			var refusals []string
			for _, d := range tc.Diagnostics() {
				if d.Code != CodeExternVariadic {
					t.Fatalf("unexpected diagnostic %s: %s", d.Code, d.Message)
				}
				refusals = append(refusals, d.PlainText())
			}
			if tt.want == "" {
				if len(refusals) != 0 {
					t.Fatalf("the binding stands, got:\n%s", strings.Join(refusals, "\n"))
				}
				return
			}
			if len(refusals) != 1 || !strings.Contains(refusals[0], tt.want) {
				t.Fatalf("want one %s containing %q, got:\n%s", CodeExternVariadic, tt.want, strings.Join(refusals, "\n"))
			}
			for _, advice := range []string{"docs/spec/92-ffi.md section 2.3", "= help: "} {
				if !strings.Contains(refusals[0], advice) {
					t.Errorf("the refusal lacks %q:\n%s", advice, refusals[0])
				}
			}
		})
	}
}

// A refused binding is still declared, so the program reports the binding
// once and not every call of it as an undefined name.
func TestRefusedVariadicBindingIsReportedOnce(t *testing.T) {
	const input = `c_open: (path: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("open")
first: (): c.Int = c_open(c.String("a"), c.Int(i32(0)), c.Int(i32(420)))
second: (): c.Int = c_open(c.String("b"), c.Int(i32(0)), c.Int(i32(420)))`
	tc := setupTypeChecker(input)
	tc.CheckProgram(parseProgram(input))
	if errors := tc.Errors(); len(errors) != 1 || !strings.Contains(errors[0], "c_open cannot be called correctly") {
		t.Fatalf("want the one refusal of the binding, got %d: %v", len(errors), errors)
	}
}

// The table: every entry has at least one fixed parameter (C requires one
// before `...`), a declaration that names the function and ends in the
// ellipsis, and as many fixed parameters as that declaration spells. The
// function named in place of one that cannot be bound is not variadic.
func TestVariadicCFunctionTable(t *testing.T) {
	if len(variadicCFunctions) == 0 {
		t.Fatal("the table is empty")
	}
	for name, function := range variadicCFunctions {
		open := strings.Index(function.prototype, name+"(")
		if open < 0 || !strings.HasSuffix(function.prototype, ", ...)") {
			t.Errorf("%s: the declaration %q does not declare it with an ellipsis", name, function.prototype)
			continue
		}
		if _, alsoVariadic := variadicCFunctions[function.instead]; alsoVariadic {
			t.Errorf("%s: %s, named in its place, is variadic too", name, function.instead)
		}
		// Parameters are separated by commas outside parentheses (a
		// parameter may be a function pointer).
		depth, commas := 0, 0
		for _, r := range function.prototype[open+len(name)+1:] {
			switch r {
			case '(':
				depth++
			case ')':
				depth--
			case ',':
				if depth == 0 {
					commas++
				}
			}
		}
		if function.fixed < 1 || function.fixed != commas {
			t.Errorf("%s: %d fixed parameters recorded, the declaration %q spells %d", name, function.fixed, function.prototype, commas)
		}
		fixed, prototype, variadic := VariadicCFunction(name)
		if !variadic || fixed != function.fixed || prototype != function.prototype {
			t.Errorf("VariadicCFunction(%q) = (%d, %q, %v)", name, fixed, prototype, variadic)
		}
	}
	for _, name := range []string{"puts", "creat", "close", "vprintf", "execv", "execve", "execvp", "strlen", "shm_open", "clone", ""} {
		if _, _, variadic := VariadicCFunction(name); variadic {
			t.Errorf("%q is not variadic", name)
		}
	}
}

// What the backend declares: a binding by exactly the fixed parameters is
// declared variadic, any other binding of the function is not (the checker
// refuses it), and a Buffer counts as the two parameters it crosses as.
func TestExternDeclaredVariadic(t *testing.T) {
	for input, want := range map[string]bool{
		`f: (path: c.String, flags: c.Int): c.Int = c.extern("open")`:                   true,
		`f: (path: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("open")`:      false,
		`f: (path: c.String): c.Int = c.extern("open")`:                                 false,
		`f: (fmt: c.String): c.Int = c.extern("printf")`:                                true,
		`f: (s: c.String): c.Int = c.extern("puts")`:                                    false,
		`f: (b: Buffer[u8, Host]): Buffer[u8, Device] = c.extern("sprintf")`:            true,
		`f: (b: Buffer[u8, Host], n: c.Size): Buffer[u8, Device] = c.extern("sprintf")`: false,
		`f: (path: c.String, flags: c.Int): c.Int { c.Int(i32(0)) }`:                    false,
		`f: (path: c.String, arg0: c.String): c.Int = c.extern("execl")`:                false,
	} {
		var function *ast.FunctionStatement
		for _, statement := range parseProgram(input).Statements {
			if fn, isFunction := statement.(*ast.FunctionStatement); isFunction {
				function = fn
			}
		}
		if function == nil {
			t.Fatalf("%q: no function parsed", input)
		}
		got := ExternDeclaredVariadic(function)
		if got != want {
			t.Errorf("ExternDeclaredVariadic(%q) = %v, want %v", input, got, want)
		}
	}
}
