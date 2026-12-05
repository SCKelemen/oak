package codegen_test

import (
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
)

// The reading of a unit for the functions it names and does not define
// (codegen/host_references.go; docs/spec/92-ffi.md section 2.9.3; library
// request D73). The text below holds each form the reading tells apart;
// every name of it that begins with zq_no is one the reading must leave.
const hostReferencesText = `/* a comment calls zq_no_comment(1) */
// so does a line: zq_no_line(2)
#include <stdio.h>
#if defined(ZQ) && zq_no_condition(3)
#error zq_no_error( don't
#endif /* a comment that runs
   past the directive's line: zq_no_trailing(4) */
#define ZQ_SHIFTS(T, zq_no_parameter) \
  static T zq_no_pasted_##T(T v) { return zq_in_macro(v, zq_no_parameter(1)); }
#define ZQ_OBJECT zq_in_object_macro(5)
extern ptrdiff_t oak_host_libc_write(int fd, const void *buf, size_t len) __asm__(OAK_HOST_LABEL("write"));
extern long oak_host_libc_syscall(long number, ...) __asm__("syscall");
extern int zq_declared(void *buffer, size_t length);
u32 oak_export_zq_own( u32 x ) __asm__(OAK_EXPORT_LABEL("zq_no_exported"));
u32 (zq_no_exported)( u32 x );
extern u32 oak_extern_bound( u32 x ) __asm__(OAK_EXTERN_LABEL(zq_no_bound));
static u64 zq_no_global __asm__(OAK_GLOBAL_LABEL("zq_no_global_label"));
__attribute__((target("+sha2"), zq_no_attribute(1))) static void oak_f(void) {
  register u64 x0_v __asm__("zq_no_register") = 1;
  __asm__ volatile("mrs %0, ID" : "=r"(zq_no_operand));
  const char *s = "zq_no_string(6)"; char c = '('; char q = '\'';
  p.zq_no_member(7); q->zq_no_arrow(8);
  (zq_no_variable)( 9 );
  if (zq_declared(buf + done, chunk) != 0) { return zq_returned(10); }
  zq_called (11);
  zq_called(12);
  zq_split
    (13);
  y = 8u + 0x1fu + 1e+9 + zq_after_number(14) + sizeof(zq_no_type);
}
__asm__(".globl zq_no_assembly\n" "zq_no_assembly:\n");
ZQ_SHIFTS(u8, 8u)
`

func TestHostReferencesReadsTheFormsOfAUnit(t *testing.T) {
	all := codegen.HostReferences(hostReferencesText)
	var left []string
	for name := range all {
		if strings.HasPrefix(name, "zq_no") {
			left = append(left, name)
		}
	}
	sort.Strings(left)
	if len(left) != 0 {
		t.Errorf("the reading takes %v for names the unit calls or binds", left)
	}
	// A keyword is no name, and neither is a directive's word.
	for _, word := range []string{"if", "sizeof", "return", "defined", "define", "include", "error", "T"} {
		if _, read := all[word]; read {
			t.Errorf("the reading takes %q for a name the unit calls", word)
		}
	}
	wants := map[string]codegen.HostReference{
		"write":              {Line: 11, Label: true, Text: `extern ptrdiff_t oak_host_libc_write(int fd, const void *buf, size_t len) __asm__(OAK_HOST_LABEL("write"));`},
		"syscall":            {Line: 12, Label: true, Text: `extern long oak_host_libc_syscall(long number, ...) __asm__("syscall");`},
		"zq_in_macro":        {Line: 9, Text: `static T zq_no_pasted_##T(T v) { return zq_in_macro(v, zq_no_parameter(1)); }`},
		"zq_in_object_macro": {Line: 10, Text: `#define ZQ_OBJECT zq_in_object_macro(5)`},
		// The declaration is the first place, and the call is the one shown.
		"zq_declared":     {Line: 24, More: 1, Text: `if (zq_declared(buf + done, chunk) != 0) { return zq_returned(10); }`},
		"zq_returned":     {Line: 24, Text: `if (zq_declared(buf + done, chunk) != 0) { return zq_returned(10); }`},
		"zq_called":       {Line: 25, More: 1, Text: `zq_called (11);`},
		"zq_split":        {Line: 27, Text: `zq_split`},
		"zq_after_number": {Line: 29, Text: `y = 8u + 0x1fu + 1e+9 + zq_after_number(14) + sizeof(zq_no_type);`},
		// The emitter's own names are read like any other.
		"oak_host_libc_write": {Line: 11, Text: `extern ptrdiff_t oak_host_libc_write(int fd, const void *buf, size_t len) __asm__(OAK_HOST_LABEL("write"));`},
		"ZQ_SHIFTS":           {Line: 32, Text: `ZQ_SHIFTS(u8, 8u)`},
	}
	for name, want := range wants {
		got, read := all[name]
		if !read {
			t.Errorf("%s: the reading does not find it", name)
			continue
		}
		if got.Line != want.Line || got.Label != want.Label || got.More != want.More || got.Text != want.Text {
			t.Errorf("%s: read at line %d (label %v, %d more): %s\nwant line %d (label %v, %d more): %s",
				name, got.Line, got.Label, got.More, got.Text, want.Line, want.Label, want.More, want.Text)
		}
	}
	// Asked about some symbols, the reading answers for those alone, and
	// as it does when asked about none.
	asked := codegen.HostReferences(hostReferencesText, "write", "zq_called", "zq_no_member", "zq_absent")
	if len(asked) != 2 || asked["write"] != all["write"] || asked["zq_called"] != all["zq_called"] {
		t.Errorf("asked about four symbols, the reading gives %+v", asked)
	}
	if got := codegen.HostReferences(""); len(got) != 0 {
		t.Errorf("an empty unit names %v", got)
	}
}

// A text that ends inside a comment, a literal or a group is read to its
// end and no further.
func TestHostReferencesReadsATextThatEndsEarly(t *testing.T) {
	for _, text := range []string{
		"zq_a(1); /* never closed zq_no(2)",
		"zq_a(1); \"never closed zq_no(2)",
		"zq_a(1); __attribute__((zq_no(2)",
		"zq_a(1); __asm__(\"zq_no\"",
		"zq_a(1);\n#define",
		"zq_a(1);\n#define ZQ(",
		"zq_a(1); '",
		"zq_a(1); zq_no",
	} {
		got := codegen.HostReferences(text)
		if _, read := got["zq_a"]; !read || len(got) != 1 {
			t.Errorf("%q: the reading gives %v, want zq_a alone", text, got)
		}
	}
}

func TestTheFunctionsACCompilerCallsOnItsOwn(t *testing.T) {
	for _, symbol := range []string{"memcpy", "memmove", "memset", "memcmp", "bzero"} {
		if !codegen.CCompilerCalls(symbol) {
			t.Errorf("%s is not among the functions a C compiler calls on its own", symbol)
		}
	}
	for _, symbol := range []string{"strlen", "write", "sleep", "memchr", "__bzero", ""} {
		if codegen.CCompilerCalls(symbol) {
			t.Errorf("%s is among the functions a C compiler calls on its own", symbol)
		}
	}
}
