package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"testing"
)

// A string literal's bytes reach the running program exactly
// (docs/spec/90-backend.md section 8b), whatever follows an escaped byte and
// whatever the C dialect makes of `??`. These are the acceptance tests of
// the v1 review's items CB-02 and TXT-01
// (docs/notes/v1-review-2026-11/c-backend.md and stdlib-text.md): every byte
// pair, every trigraph and the literals the reviewers reported, by the size
// of the C array, on the C lane under the sanitizers, and on the native
// lane.

// literalBytes is one Oak string literal: the body as the source spells it
// and the bytes it means (docs/spec/10-syntax.md section 2a).
type literalBytes struct {
	spelling string
	bytes    string
}

// literalSpelled is a literal written out by hand, the way a program has it.
func literalSpelled(spelling, bytes string) literalBytes {
	return literalBytes{spelling: spelling, bytes: bytes}
}

// literalHolding is a literal of arbitrary bytes: printable ASCII stands
// for itself, NUL is \0, and every other byte is \xHH, so the Oak source is
// valid UTF-8 whatever the bytes are.
func literalHolding(bytes string) literalBytes {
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
	return literalBytes{spelling: spelling.String(), bytes: bytes}
}

// literalUse matches a use of a literal in the emitted C: the array and the
// length the use carries.
var literalUse = regexp.MustCompile(`\(u8\*\)str_lit_(\d+), \.len = (\d+) \}`)

// requireLiteralObjectSizes asks the C compiler, in the dialect `oak build`
// passes, for the size of every array a literal is used through: it is the
// length the use carries and one NUL. A shorter array is the defect itself,
// a view that reads past its object. The question is a typedef of an array
// whose size is negative when the answer is no, an error in every dialect.
func requireLiteralObjectSizes(t *testing.T, name string, comp Compilation, distinct int) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	generated, err := comp.EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	lengths := map[string]string{}
	for _, use := range literalUse.FindAllStringSubmatch(generated, -1) {
		lengths[use[1]] = use[2]
	}
	if len(lengths) < distinct {
		t.Fatalf("the emitted C uses %d literal arrays, want %d", len(lengths), distinct)
	}
	arrays := make([]string, 0, len(lengths))
	for array := range lengths {
		arrays = append(arrays, array)
	}
	sort.Strings(arrays)
	var checks strings.Builder
	for _, array := range arrays {
		fmt.Fprintf(&checks, "typedef char str_lit_%s_is_its_length_and_a_nul[sizeof(str_lit_%s) == %s + 1 ? 1 : -1];\n", array, array, lengths[array])
	}
	path := filepath.Join(t.TempDir(), name+"_sizes.c")
	if err := os.WriteFile(path, []byte(generated+checks.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	if output, err := exec.Command(cc, "-std=c99", "-fsyntax-only", path).CombinedOutput(); err != nil {
		t.Fatalf("a literal's C array is not its length and a NUL: %v\n%s", err, output[:min(len(output), 4096)])
	}
}

// firstLiteralDifference names the first literal whose bytes on standard
// output are not the bytes it means.
func firstLiteralDifference(literals []literalBytes, got string) string {
	for i, lit := range literals {
		segment := got[:min(len(lit.bytes), len(got))]
		if segment != lit.bytes {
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

// requireLiteralBytes holds a program of literals to the size of each C
// array and, on both lanes, to what the program writes: each literal goes
// to standard output through write(2), one str_bytes view per literal, so
// the comparison is over the length and every byte the array really has.
// The C lane runs under the address and undefined-behavior sanitizers,
// where a view longer than the array it points into is a
// global-buffer-overflow as soon as write(2) reads it. On the native lane
// main is a natively lowered body and the literals stay in the C beside it.
func requireLiteralBytes(t *testing.T, name string, literals []literalBytes) {
	t.Helper()
	var source, calls, want strings.Builder
	source.WriteString("write: (fd: c.Int, data: c.Ptr, count: c.Size): c.Long = c.extern(\"write\")\n\n")
	source.WriteString("emit: (bytes: []u8): () {\n  _ = write(c.Int(1), c.span_of(bytes))\n}\n")
	// A function per 256 literals keeps every body a size the checkers and
	// the C compiler pass over quickly.
	distinct := map[string]bool{}
	for i, lit := range literals {
		if i%256 == 0 {
			fmt.Fprintf(&source, "\npart_%d: (): () {\n", i/256)
			fmt.Fprintf(&calls, "  part_%d()\n", i/256)
		}
		fmt.Fprintf(&source, "  emit(str_bytes(\"%s\"))\n", lit.spelling)
		if i%256 == 255 || i == len(literals)-1 {
			source.WriteString("}\n")
		}
		want.WriteString(lit.bytes)
		distinct[lit.bytes] = true
	}
	source.WriteString("\nmain: (): i32 {\n" + calls.String() + "  42\n}\n")
	comp := New().WithSource(name+".oak", source.String())
	check := func(t *testing.T, stdout string, code int, abnormal bool) {
		t.Helper()
		if abnormal || code != 42 {
			t.Errorf("exit = (%d, abnormal=%v), want 42", code, abnormal)
		}
		if stdout != want.String() {
			t.Error(firstLiteralDifference(literals, stdout))
		}
	}
	t.Run("sizes", func(t *testing.T) {
		requireLiteralObjectSizes(t, name, comp, len(distinct))
	})
	t.Run("C", func(t *testing.T) {
		stdout, code, abnormal := buildAndRunFrom(t, name, comp, "-fsanitize=address,undefined")
		check(t, stdout, code, abnormal)
	})
	t.Run("native", func(t *testing.T) {
		requireArm64Host(t)
		stdout, code, abnormal := buildAndRunFrom(t, name, comp.WithNativeBodies().WithNativeAsm())
		check(t, stdout, code, abnormal)
	})
}

func TestE2EStringLiteralBytes(t *testing.T) {
	// The nine trigraphs of ISO C: `??` and one of `= / ' ( ) ! < > -`.
	// Eight stand for one ordinary character, so as a C string literal each
	// took two bytes off its array. `??/` is a backslash: it escaped the
	// quote that ended the C literal.
	var trigraphs []literalBytes
	for _, last := range "=/'()!<>-" {
		trigraphs = append(trigraphs, literalHolding("??"+string(last)))
	}
	inText := []literalBytes{
		literalSpelled("what??!", "what??!"), literalSpelled("a??/b", "a??/b"), literalSpelled("a??/", "a??/"),
		literalSpelled("???/??", "???/??"), literalSpelled(`??/\\??/n`, `??/\??/n`),
	}
	for _, last := range "=/'()!<>-" {
		inText = append(inText, literalHolding("x??"+string(last)+"y???"+string(last)+"??"))
	}
	// Every byte value before each hexadecimal digit, as the two-byte
	// literal "\xHH" and the digit: the pair an open-ended C escape reads
	// as one byte, or as a value no byte holds.
	var beforeHexDigit []literalBytes
	for value := 0; value < 256; value++ {
		for _, digit := range "0123456789abcdefABCDEF" {
			beforeHexDigit = append(beforeHexDigit, literalSpelled(fmt.Sprintf(`\x%02x%c`, value, digit), string([]byte{byte(value), byte(digit)})))
		}
	}
	// Every ordered pair of byte values, one literal for each first byte,
	// so any byte comes before any other; every byte alone, next to both
	// quotes; and the trigraphs, the three-byte sequences C rewrites.
	var pairs []literalBytes
	for first := 0; first < 256; first++ {
		var content strings.Builder
		for second := 0; second < 256; second++ {
			content.WriteByte(byte(first))
			content.WriteByte(byte(second))
		}
		pairs = append(pairs, literalHolding(content.String()))
	}
	for value := 0; value < 256; value++ {
		pairs = append(pairs, literalHolding(string([]byte{byte(value)})))
	}
	pairs = append(pairs, trigraphs...)

	groups := []struct {
		name     string
		literals []literalBytes
	}{
		// The literals of the review's reports. "\x012" was the C escape
		// \x012, the one byte 0x12; "\0001" was \x00001, one byte where its
		// uses said four, so the view ran on into the literal after it;
		// "éa" was \xc3\xa9a, more digits than a byte holds.
		{"reported", []literalBytes{
			literalSpelled(`\x012`, "\x012"), literalSpelled(`bell\x07a!`, "bell\x07a!"), literalSpelled(`tab\x01done\n`, "tab\x01done\n"),
			literalSpelled(`\0001`, "\x00001"), literalSpelled("SECRET-ADJACENT-LITERAL", "SECRET-ADJACENT-LITERAL"),
			literalSpelled(`\0a`, "\x00a"), literalSpelled(`\x00abc`, "\x00abc"), literalSpelled(`d/a\0d/b\0`, "d/a\x00d/b\x00"),
			literalSpelled("éa", "\xc3\xa9a"), literalSpelled("é1", "\xc3\xa91"), literalSpelled("über", "\xc3\xbcber"),
			literalSpelled("42€ée", "42\xe2\x82\xac\xc3\xa9e"), literalSpelled(`über 1é2 café\n`, "\xc3\xbcber 1\xc3\xa92 caf\xc3\xa9\n"),
			literalSpelled(`\00123456789`, "\x000123456789"), literalSpelled(`\x7f7f`, "\x7f7f"), literalSpelled(`\xff0`, "\xff0"),
		}},
		{"trigraphs", slices.Concat(trigraphs, inText)},
		{"quotes_and_backslashes", []literalBytes{
			literalSpelled(`\\`, `\`), literalSpelled(`\"`, `"`), literalSpelled(`a\\\"b\\n`, `a\"b\n`),
			literalSpelled(`\\x41\\101\\`, `\x41\101\`), literalSpelled(`%s%n/**/`, `%s%n/**/`),
		}},
		{"every_byte_then_hex_digit", beforeHexDigit},
		{"every_byte_pair", pairs},
	}
	for _, group := range groups {
		t.Run(group.name, func(t *testing.T) {
			requireLiteralBytes(t, "string_literal_bytes", group.literals)
		})
	}
}

// The same holds wherever a literal stands: a global's initializer, the
// value of a match arm, an operand of ==. No body of this program is one
// the native lane lowers, so it has the C lane only.
func TestE2EStringLiteralBytesInEveryPosition(t *testing.T) {
	comp := New().WithSource("string_literal_positions.oak", `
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
`)
	t.Run("sizes", func(t *testing.T) {
		requireLiteralObjectSizes(t, "string_literal_positions", comp, 4)
	})
	t.Run("C", func(t *testing.T) {
		if _, code, abnormal := buildAndRunFrom(t, "string_literal_positions", comp, "-fsanitize=address,undefined"); abnormal || code != 42 {
			t.Errorf("exit = (%d, abnormal=%v), want 42", code, abnormal)
		}
	})
}

// A literal handed to C as a string is followed by a NUL
// (docs/spec/92-ffi.md section 2.5.3): puts prints each literal's bytes and
// stops there, and under the sanitizers it may not read past the array to
// find its end. A body that calls puts is left to the C lane.
func TestE2EStringLiteralIsTerminatedForC(t *testing.T) {
	comp := New().WithSource("string_literal_c_strings.oak", `
puts: (s: c.String): c.Int = c.extern("puts")

main: (): i32 {
  _ = puts(c.String("éa"))
  _ = puts(c.String("what??!"))
  _ = puts(c.String("a??/b"))
  _ = puts(c.String("\x012"))
  _ = puts(c.String(""))
  _ = puts(c.cstr("bell\x07a!\0"))
  42
}
`)
	want := "\xc3\xa9a\nwhat??!\na??/b\n\x012\n\nbell\x07a!\n"
	if stdout, code, abnormal := buildAndRunFrom(t, "string_literal_c_strings", comp, "-fsanitize=address,undefined"); abnormal || code != 42 || stdout != want {
		t.Errorf("exit = (%d, abnormal=%v), stdout %q, want exit 42, stdout %q", code, abnormal, stdout, want)
	}
}
