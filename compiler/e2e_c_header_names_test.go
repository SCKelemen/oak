package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// A generated header is read under the macros of the file that includes
// it, which are not the emitter's to know (docs/spec/92-ffi.md section
// 2.6; library request D73). So the header asks about the names it writes
// as the program spelled them, its fields and payload members, where it is
// included; it writes the parameters of its prototypes under the emitter's
// form and their functions in parentheses; and it binds an explicit export
// to its symbol by a label. The tests here read the header and compile it
// in files that define such macros.

const headerNamesAPI = `
Effect: type = None | Send: u32
Point: type = struct { x: i32, y: i32 }
pub make_point: (first: i32, second: i32): Point = Point { x: first, y: second }
pub total: (corner: Point, deltas: [2]u32): u32 {
  u32_bits_i32(corner.x + corner.y) + deltas[0] + deltas[1]
}
pub next_effect: (amount: u32): Effect {
  e: Effect = .None
  amount > 0 ? { e = .Send(amount) }
  e
}
export("zq_scaled") pub scaled: (amount: u32, factor: u32): u32 = amount * factor
probe: (): c.UInt = c.extern("probe_header")
main: (): i32 {
  assert(u32(probe()) == 42)
  42
}
`

// headerNamesConsumer is the C file every consumer of the tests ends in:
// it reads a field of each name, a payload member and every prototype, and
// gives 42 when each is what the object defines. A function is named in
// parentheses, as the header declares it.
const headerNamesConsumer = `
unsigned int probe_header(void) {
  oak_Point pt = (oak_make_point)(20, 5);
  oak_arr_u32_2 arr = { { 3, 4 } };
  oak_Effect e = (oak_next_effect)(7u);
  if (e.tag != oak_Effect_tag_Send || e.payload.Send != 7u) { return 0u; }
  if (pt.x != 20 || pt.y != 5) { return 1u; }
  return (oak_total)(pt, arr) + (zq_scaled)(5u, 2u); /* 32 + 10 */
}
`

var headerStopLine = regexp.MustCompile(`(?m)^OAK_HEADER_NAME_IS_FREE\(([A-Za-z_][A-Za-z0-9_]*)\);$`)

func TestGeneratedHeaderAsksAboutItsFieldsAndPayloadMembers(t *testing.T) {
	header, err := New().WithSource("api.oak", headerNamesAPI).EmitHeader().Get()
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, m := range headerStopLine.FindAllStringSubmatch(header, -1) {
		names = append(names, m[1])
	}
	// The fields and the payload member, and no parameter: a prototype
	// writes none of its parameters as the program spelled it.
	if got := strings.Join(names, " "); got != "Send x y" {
		t.Errorf("the header asks about %q, want the payload member Send and the fields x and y:\n%s", got, header)
	}
	for _, want := range []string{
		"#if (defined(__clang__) || defined(__GNUC__)) && !defined(OAK_HEADER_NAMES_UNCHECKED)\n",
		"#define OAK_HEADER_NAME_IS_FREE(name) extern char oak_name_is_free_##name[ __builtin_strcmp(OAK_HEADER_NAME_(name), #name) == 0 ? 1 : -1 ]\n",
		"OAK_HEADER_NAMES_UNCHECKED before this header to leave the lines out. */\n",
		"oak_Point (oak_make_point)( i32 oak_id_first, i32 oak_id_second );\n",
		"u32 (oak_total)( oak_Point oak_id_corner, oak_arr_u32_2 oak_id_deltas );\n",
		"oak_Effect (oak_next_effect)( u32 oak_id_amount );\n",
		"#define OAK_HEADER_SYMBOL(symbol) __asm__(OAK_HEADER_LABEL_(__USER_LABEL_PREFIX__) symbol)\n",
		"u32 (zq_scaled)( u32 oak_id_amount, u32 oak_id_factor ) OAK_HEADER_SYMBOL(\"zq_scaled\");\n",
	} {
		if !strings.Contains(header, want) {
			t.Errorf("the header lacks %q", want)
		}
	}
	// The lines stand after the header's own includes and before its
	// first definition from the program.
	lines := strings.Index(header, "OAK_HEADER_NAME_IS_FREE(Send);")
	if include := strings.LastIndex(header, "#include "); include < 0 || include > lines {
		t.Errorf("the header includes a header below its stop lines")
	}
	for _, definition := range []string{"typedef struct oak_Point {", "typedef struct oak_Effect {", "/* exported functions */"} {
		if at := strings.Index(header, definition); at < 0 || at < lines {
			t.Errorf("%q does not stand below the header's stop lines", definition)
		}
	}
	if t.Failed() {
		t.Logf("the header:\n%s", header)
	}
}

func TestE2EGeneratedHeaderUnderTheMacrosOfItsConsumer(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	comp := New().WithSource("api.oak", headerNamesAPI)
	header, err := comp.EmitHeader().Get()
	if err != nil {
		t.Fatal(err)
	}
	other, err := New().WithSource("other.oak", `
Vec: type = struct { x: i32, y: i32, z: i32 }
Shape: type = Square: u32 | Send: u32
pub make_vec: (x: i32, y: i32): Vec = Vec { x: x, y: y, z: 0 }
main: (): i32 = 0
`).EmitHeader().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	write := func(name, text string) string {
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	write("api.h", header)
	write("other.h", other)
	compiles := func(source string, flags ...string) (string, bool) {
		arguments := append(append([]string{"-O1", "-I" + dir}, flags...), "-c", "-o", filepath.Join(dir, "consumer.o"), source)
		out, err := exec.Command(cc, arguments...).CombinedOutput()
		return string(out), err == nil
	}
	folds := false
	if out, ok := compiles(write("folds.c", "#if defined(__clang__) || defined(__GNUC__)\n#error folds\n#endif\n"), "-std=c99"); !ok && strings.Contains(out, "folds") {
		folds = true
	}

	// Nothing of the consumer's: the header is what it was.
	plain := write("plain.c", "#include \"api.h\"\n"+headerNamesConsumer)
	if _, code, abnormal := buildAndRunFrom(t, "header_names_plain", comp, "-I"+dir, plain); abnormal || code != 42 {
		t.Fatalf("a consumer without macros: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}

	// Macros of every parameter's name, function-like macros of two of the
	// functions, and an object-like macro of the explicit export's symbol,
	// all defined before the header: no prototype is theirs to change,
	// and the export is still the object's `zq_scaled`.
	hostile := write("hostile.c", `#define first 12
#define second (
#define corner ]
#define deltas +
#define amount -
#define factor ;
#define oak_total(a, b) zq_nothing
#define oak_make_point(a) zq_nothing
#define zq_scaled zq_another_name
#include "api.h"
`+headerNamesConsumer)
	if _, code, abnormal := buildAndRunFrom(t, "header_names_hostile", comp, "-I"+dir, hostile); abnormal || code != 42 {
		t.Errorf("a consumer whose macros are spelled like the header's parameters and functions: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}

	// Two headers that share the names of fields and of a payload member,
	// one of them twice: a line of one may be repeated by the other.
	for _, dialect := range []string{"-std=c99", "-std=c11"} {
		out, ok := compiles(write("two.c", "#include \"api.h\"\n#include \"other.h\"\n#include \"api.h\"\n"+headerNamesConsumer), dialect)
		if !ok || strings.Contains(out, "oak_name_is_free") || strings.Contains(out, "redefinition") {
			t.Errorf("two headers that share names (%s): compiled %v, and the C compiler says:\n%s", dialect, ok, firstLines(out, 12))
		}
	}

	if !folds {
		t.Log("the host's C compiler is neither GCC nor Clang: the header's stop lines are left out")
		return
	}

	// A macro of a field's name, defined before the header, renames the
	// field in the header's record. The line of that name stops the
	// compiler and names it; the other names pass.
	renamed := write("renamed.c", "#define x zq_renamed\n#include \"api.h\"\n"+headerNamesConsumer)
	for _, dialect := range []string{"-std=c99", "-std=c11"} {
		out, ok := compiles(renamed, dialect)
		if ok || !strings.Contains(out, "oak_name_is_free_x") || strings.Contains(out, "oak_name_is_free_y") || strings.Contains(out, "oak_name_is_free_Send") {
			t.Errorf("a macro of the field x before the header (%s): compiled %v, and the C compiler says:\n%s", dialect, ok, firstLines(out, 12))
		}
	}
	// The consumer may leave the lines out. Its file then reads the field
	// under the macro's name everywhere, and the record is laid out as the
	// object lays it out, so the program is the same program.
	if _, code, abnormal := buildAndRunFrom(t, "header_names_unchecked", comp, "-I"+dir, "-DOAK_HEADER_NAMES_UNCHECKED", renamed); abnormal || code != 42 {
		t.Errorf("the same consumer with OAK_HEADER_NAMES_UNCHECKED: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}

	// A C++ consumer sees the same stop. A C++ compiler that does not
	// take the header at all (GCC's reads no `_Alignof`) has nothing to
	// show.
	cxx, err := exec.LookPath("c++")
	if err != nil {
		return
	}
	body := "\nint zq_use(void) { oak_Point pt = (oak_make_point)(20, 5); return pt.x + pt.y; }\n"
	compilesCxx := func(source string) (string, bool) {
		out, err := exec.Command(cxx, "-std=c++17", "-I"+dir, "-c", "-o", filepath.Join(dir, "consumer_cxx.o"), source).CombinedOutput()
		return string(out), err == nil
	}
	if out, ok := compilesCxx(write("plain.cc", "extern \"C\" {\n#include \"api.h\"\n}\n"+body)); !ok {
		t.Logf("the host's C++ compiler does not take the header, with or without a macro:\n%s", firstLines(out, 4))
		return
	}
	if out, ok := compilesCxx(write("renamed.cc", "#define x zq_renamed\nextern \"C\" {\n#include \"api.h\"\n}\n"+body)); ok || !strings.Contains(out, "oak_name_is_free_x") {
		t.Errorf("a macro of the field x before the header, in C++: compiled %v, and the compiler says:\n%s", ok, firstLines(out, 12))
	}
}
