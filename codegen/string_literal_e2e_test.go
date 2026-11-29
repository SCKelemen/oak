package codegen_test

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
)

// cDialects are the C dialects the emitted literals must read the same in.
// -std=c99 is what `oak build` passes: an ISO dialect, so the C compiler
// replaces trigraphs. The GNU dialect leaves them alone.
var cDialects = []string{"-std=c99", "-std=gnu11"}

// literal is one Oak string literal: the body as the source spells it and
// the bytes it means (docs/spec/10-syntax.md section 2a).
type literal struct {
	spelling string
	bytes    string
}

// spelled is a literal written out by hand, the way a program has it.
func spelled(spelling, bytes string) literal {
	return literal{spelling: spelling, bytes: bytes}
}

// holding is a literal of arbitrary bytes: printable ASCII stands for
// itself, NUL is \0, and every other byte is \xHH, so the Oak source is
// valid UTF-8 whatever the bytes are.
func holding(bytes string) literal {
	var spelling strings.Builder
	for i := 0; i < len(bytes); i++ {
		switch b := bytes[i]; {
		case b == '"' || b == '\\':
			spelling.WriteByte('\\')
			spelling.WriteByte(b)
		case b == 0:
			spelling.WriteString(`\0`)
		case b < ' ' || b > '~':
			fmt.Fprintf(&spelling, `\x%02x`, b)
		default:
			spelling.WriteByte(b)
		}
	}
	return literal{spelling: spelling.String(), bytes: bytes}
}

// emitC runs the real frontend and the C backend over one source file.
func emitC(t *testing.T, compilation compiler.Compilation) string {
	t.Helper()
	generated, err := compilation.EmitC().Get()
	if err != nil {
		t.Fatalf("Oak compilation: %v", err)
	}
	if strings.Contains(generated, "OAK_UNSUPPORTED") {
		t.Fatal("unsupported C lowering")
	}
	return generated
}

// compileAndRun compiles generated C in one dialect and runs the result.
// exit is -1 when a signal ended the program, as a trap does.
func compileAndRun(t *testing.T, generated, dialect string) (stdout, stderr []byte, exit int) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Fatal("C compiler required for string literal execution regressions")
	}
	dir := t.TempDir()
	input, binary := filepath.Join(dir, "literals.c"), filepath.Join(dir, "literals")
	if err := os.WriteFile(input, []byte(generated), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()
	if output, err := exec.CommandContext(ctx, cc, dialect, "-O2", input, "-o", binary).CombinedOutput(); err != nil {
		t.Fatalf("C compilation (%s): %v\n%s", dialect, err, output[:min(len(output), 4096)])
	}
	var out, errOut bytes.Buffer
	run := exec.CommandContext(ctx, binary)
	run.Stdout, run.Stderr = &out, &errOut
	err = run.Run()
	if ctx.Err() != nil {
		t.Fatalf("native execution (%s): %v", dialect, ctx.Err())
	}
	if exitErr, failed := err.(*exec.ExitError); failed {
		return out.Bytes(), errOut.Bytes(), exitErr.ExitCode()
	}
	if err != nil {
		t.Fatalf("native execution (%s): %v", dialect, err)
	}
	return out.Bytes(), errOut.Bytes(), 0
}

// firstDifference names the first literal whose bytes on standard output
// are not the bytes it means.
func firstDifference(literals []literal, got []byte) string {
	for i, lit := range literals {
		segment := got[:min(len(lit.bytes), len(got))]
		if string(segment) != lit.bytes {
			at := 0
			for at < len(segment) && segment[at] == lit.bytes[at] {
				at++
			}
			from := max(at-8, 0)
			return fmt.Sprintf("literal %d of %d bytes, \"%.60s\": got %d bytes; from byte %d\n got % x\nwant % x",
				i, len(lit.bytes), lit.spelling, len(segment), from, segment[from:min(at+8, len(segment))], lit.bytes[from:min(at+8, len(lit.bytes))])
		}
		got = got[len(segment):]
	}
	return fmt.Sprintf("%d bytes after the last literal: % x", len(got), got[:min(16, len(got))])
}

// A string literal's bytes reach the running program exactly, whatever
// follows an escaped byte and whatever the C dialect makes of `??`
// (docs/spec/90-backend.md section 8b). Each program writes its literals to
// standard output through write(2), so the comparison is over the length
// and every byte the C array really has.
func TestStringLiteralBytesReachC(t *testing.T) {
	// Every byte value before each hexadecimal digit, as the escape \xHH.
	var beforeHexDigit []literal
	for _, digit := range "0123456789abcdefABCDEF" {
		var spelling, content strings.Builder
		for value := 0; value < 256; value++ {
			fmt.Fprintf(&spelling, `\x%02x%c`, value, digit)
			content.WriteByte(byte(value))
			content.WriteRune(digit)
		}
		beforeHexDigit = append(beforeHexDigit, spelled(spelling.String(), content.String()))
	}
	// Every ordered pair of byte values, one literal per first byte: any
	// byte before any other.
	var pairs []literal
	for first := 0; first < 256; first++ {
		var content strings.Builder
		for second := 0; second < 256; second++ {
			content.WriteByte(byte(first))
			content.WriteByte(byte(second))
		}
		pairs = append(pairs, holding(content.String()))
	}
	// The trigraphs of ISO C that stand for one ordinary character: as a C
	// string literal each lost two bytes of its array.
	trigraphs := []literal{spelled("what??!", "what??!")}
	for _, last := range "=()'<!>-" {
		trigraphs = append(trigraphs, holding("??"+string(last)), holding("x??"+string(last)+"y???"+string(last)+"??"))
	}

	groups := []struct {
		name     string
		literals []literal
	}{
		// "\x012" was the C escape \x012, the one byte 0x12.
		{"control_byte_then_hex_digit", []literal{spelled(`\x012`, "\x012"), spelled(`bell\x07a!`, "bell\x07a!"), spelled(`\x01f\x02F`, "\x01f\x02F")}},
		// "\0001" was \x00001: one byte where its uses said four, so the
		// view ran on into the literal emitted after it.
		{"nul_then_digits", []literal{spelled(`\0001`, "\x00001"), spelled("SECRET-ADJACENT-LITERAL", "SECRET-ADJACENT-LITERAL"), spelled(`\0\0007\0`, "\x00\x00007\x00")}},
		// More digits than a byte holds: an error in one C compiler and a
		// truncated byte in another.
		{"escaped_byte_then_hex_digits", []literal{spelled(`\x00abc`, "\x00abc"), spelled(`\00123456789`, "\x000123456789"), spelled(`\x7f7f`, "\x7f7f"), spelled(`\xff0`, "\xff0")}},
		{"non_ascii_then_hex_letter", []literal{
			spelled("éa", "\xc3\xa9a"), spelled("é1", "\xc3\xa91"), spelled("über", "\xc3\xbcber"),
			spelled("42€ée", "42\xe2\x82\xac\xc3\xa9e"), spelled("日本語abc", "\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9eabc"),
		}},
		{"trigraphs", trigraphs},
		// `??/` is a backslash: it escaped the quote that ended the C literal.
		{"trigraph_backslash", []literal{spelled("??/", "??/"), spelled("a??/", "a??/"), spelled("???/??", "???/??"), spelled(`??/\\??/n`, `??/\??/n`)}},
		{"quotes_and_backslashes", []literal{spelled(`\\`, `\`), spelled(`\"`, `"`), spelled(`a\\\"b\\n`, `a\"b\n`), spelled(`\\x41\\101\\`, `\x41\101\`), spelled(`%s%n/**/`, `%s%n/**/`)}},
		{"every_byte_then_hex_digit", beforeHexDigit},
		{"every_byte_pair", pairs},
	}
	for _, group := range groups {
		t.Run(group.name, func(t *testing.T) {
			var source, want strings.Builder
			source.WriteString("write: (fd: c.Int, data: c.Ptr, count: c.Size): c.Long = c.extern(\"write\")\n\n")
			source.WriteString("emit: (bytes: []u8): () {\n  _ = write(c.Int(1), c.span_of(bytes))\n}\n\nmain: (): i32 {\n")
			for _, lit := range group.literals {
				fmt.Fprintf(&source, "  emit(str_bytes(\"%s\"))\n", lit.spelling)
				want.WriteString(lit.bytes)
			}
			source.WriteString("  42\n}\n")
			generated := emitC(t, compiler.New().WithSource("string_literals.oak", source.String()))
			for _, dialect := range cDialects {
				stdout, stderr, exit := compileAndRun(t, generated, dialect)
				if exit != 42 {
					t.Errorf("%s: exit %d, want 42\n%s", dialect, exit, stderr)
				}
				if string(stdout) != want.String() {
					t.Errorf("%s: %s", dialect, firstDifference(group.literals, stdout))
				}
			}
		})
	}
}

// The same holds wherever a literal stands: a global's initializer, the
// value of a match arm, an operand of ==.
func TestStringLiteralBytesInEveryPosition(t *testing.T) {
	generated := emitC(t, compiler.New().WithSource("literal_positions.oak", `
greeting: string = "what??!\x012é1"

pick: (n: u32): string = n ?
  | 0 -> "bell\x07a!"
  | _ -> "\0001"

main: (): i32 {
  g: []u8 = str_bytes(greeting)
  assert(len(g) == u32(12))
  assert(g[4] == u8(63) && g[5] == u8(63) && g[6] == u8(33) && g[7] == u8(1))
  assert(g[8] == u8(50) && g[9] == u8(195) && g[10] == u8(169) && g[11] == u8(49))
  first: string = pick(u32(0))
  assert(first == "bell\x07a!" && first != "bell\x07a?")
  other: string = pick(u32(1))
  o: []u8 = str_bytes(other)
  assert(len(o) == u32(4) && o[0] == u8(0) && o[1] == u8(48) && o[2] == u8(48) && o[3] == u8(49))
  42
}
`))
	for _, dialect := range cDialects {
		if _, stderr, exit := compileAndRun(t, generated, dialect); exit != 42 {
			t.Errorf("%s: exit %d, want 42\n%s", dialect, exit, stderr)
		}
	}
}

// A literal handed to C as a string is followed by a NUL
// (docs/spec/92-ffi.md section 2.5.3): puts prints each literal's bytes and
// stops there.
func TestStringLiteralIsTerminatedForC(t *testing.T) {
	generated := emitC(t, compiler.New().WithSource("c_strings.oak", `
puts: (s: c.String): c.Int = c.extern("puts")

main: (): i32 {
  _ = puts(c.String("éa"))
  _ = puts(c.String("what??!"))
  _ = puts(c.String("\x012"))
  _ = puts(c.String(""))
  _ = puts(c.cstr("bell\x07a!\0"))
  42
}
`))
	want := "\xc3\xa9a\nwhat??!\n\x012\n\nbell\x07a!\n"
	for _, dialect := range cDialects {
		stdout, stderr, exit := compileAndRun(t, generated, dialect)
		if exit != 42 || string(stdout) != want {
			t.Errorf("%s: exit %d, stdout %q, want exit 42, stdout %q\n%s", dialect, exit, stdout, want, stderr)
		}
	}
}

// A source file's name reaches C as a string literal: the argument a trap
// helper prints and the file of a #line directive. Both name the file
// exactly (docs/spec/90-backend.md section 8b), where Go's %q left a
// trigraph for the C compiler to replace and wrote a control byte as an
// escape that took the next hexadecimal digit with it.
func TestSourceFileNameReachesC(t *testing.T) {
	name := "q??/a\"b\\c??!é1\x01b.oak"
	spelling := `"q\?\?/a\"b\\c\?\?!\303\2511\001b.oak"`
	source := "main: (): i32 {\n  x: i32 = 1\n  assert(x == 2)\n  0\n}\n"
	generated := emitC(t, compiler.New().WithSource(name, source).WithLineDirectives())
	for _, required := range []string{"#line 3 " + spelling + "\n", ", " + spelling + ", 3 )"} {
		if !strings.Contains(generated, required) {
			var named []string
			for _, line := range strings.Split(generated, "\n") {
				if strings.Contains(line, `b.oak"`) {
					named = append(named, line)
				}
			}
			t.Errorf("emitted C lacks %q; it names the file in:\n%s", required, strings.Join(named, "\n"))
		}
	}
	want := "oak: assertion failed at " + name + ":3\n"
	for _, dialect := range cDialects {
		_, stderr, exit := compileAndRun(t, generated, dialect)
		if exit == 0 || string(stderr) != want {
			t.Errorf("%s: exit %d, stderr %q, want a trap after %q", dialect, exit, stderr, want)
		}
	}
}
