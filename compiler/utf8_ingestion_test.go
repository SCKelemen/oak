package compiler

import (
	"strings"
	"testing"
)

// Source ingestion rejects an ill-formed source file before scanning.
func TestParseRejectsInvalidUTF8Source(t *testing.T) {
	src := "x: string = \"bad\xFFbyte\"\n"
	_, err := New().WithSource("bad.oak", src).Parse().Get()
	if err == nil {
		t.Fatal("source with invalid UTF-8 must be rejected at ingestion")
	}
	if !strings.Contains(err.Error(), "not valid UTF-8") || !strings.Contains(err.Error(), "byte offset") {
		t.Fatalf("rejection must name the problem and byte offset, got: %v", err)
	}
}

func TestParseAcceptsMultiByteUTF8Source(t *testing.T) {
	src := "greeting: string = \"héllo 世界 \U0001F600\"\n"
	tree, err := New().WithSource("ok.oak", src).Parse().Get()
	if err != nil {
		t.Fatalf("valid multi-byte UTF-8 source must parse: %v", err)
	}
	if tree == nil || tree.Root == nil {
		t.Fatal("expected a parsed program")
	}
}

// Source encoding and the decoded bytes of a text literal have separate gates.
// A literal used immediately as a byte view may contain every byte value.
func TestDecodedStringLiterals(t *testing.T) {
	for _, body := range []string{
		`bad: string = "\xff"`,
		`bad: (): string = "\xe2\x82"`,
		`bad: (): u32 = use("a\x80")`,
		`bad: (): u32 { s: Str[Utf8] = "\xed\xa0\x80"
  use(s) }`,
		`bad: (): u32 = use("\xc0" + "\x80")`,
	} {
		comp := New().WithSource("bad.oak", "use: (s: string): u32 = len(str_bytes(s))\n"+body+"\nmain: (): i32 = 0")
		if _, err := comp.Check().Get(); err == nil || !strings.Contains(err.Error(), "invalid UTF-8 at decoded byte offset") {
			t.Errorf("%s: expected invalid decoded text, got %v", body, err)
		}
	}
	code, abnormal := buildAndRun(t, "decoded_string_literals", `
main: (): i32 {
  s: string = "\xc3" + "\xa9"
  raw: []u8 = str_bytes("\xff")
  s == "é" && raw[0] == u8(255) ? i32(42) | i32(0)
}`)
	if code != 42 || abnormal {
		t.Fatalf("well-formed escaped text or binary byte projection failed: %d, abnormal %t", code, abnormal)
	}
}
