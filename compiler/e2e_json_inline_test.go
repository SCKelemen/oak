package compiler

import (
	"strings"
	"testing"
)

// The derived record reader's hot path (docs/spec/71-codecs.md section 20):
// integer and Boolean fields decode in place through the compact scanner
// instead of the per-type reader's Result round trip, the opening brace and
// bracket are one byte after whitespace, an escaped key is decoded once and
// compared byte for byte, and the scanner and its word arithmetic are forced
// inline. The emitted C is asserted for each, and a document with an
// escaped key, reordered fields and whitespace decodes to the same values.
const jsonInlineProgram = `import(std)
Bench: type = struct { id: u64, active: Bool, samples: [4]i32 }
read_bench: (src: []u8): Result[Bench, JsonDecodeError] = decode[Bench, Json](src)
main: (): i32 {
  text: string = " { \"samples\":[-2147483648,2147483647,123456,-123456], \"\\u0061ctive\":true, \"id\":18446744073709551615 } "
  bytes: []u8 = str_bytes(text)
  result: Result[Bench, JsonDecodeError] = read_bench(bytes)
  result ?
  | .Ok(value) => {
    value.id == u64(18446744073709551615) && value.active && value.samples[u32(0)] == i32(0) - i32(2147483647) - i32(1) &&
      value.samples[u32(1)] == i32(2147483647) && value.samples[u32(2)] == i32(123456) && value.samples[u32(3)] == i32(0) - i32(123456) ? 42 | 1
  }
  | .Err(_) => 2
}
`

func TestE2EDerivedJsonReaderDecodesScalarsInline(t *testing.T) {
	output, err := New().WithSource("json_inline.oak", jsonInlineProgram).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	// The reader's parameters are binders the compiler declared, written
	// in C under the spelling it has for them (docs/spec/83-modules.md
	// section 7). The fragments below name them as the generator does.
	if !strings.Contains(output, "oak___oak_json_read_Bench( oak_view_u8 oak_0gen_src, u32 oak_0gen_offset ) {") {
		t.Fatalf("the record reader does not declare its parameters under the compiler's spelling:\n%s", firstLines(output[strings.Index(output, "oak___oak_json_read_Bench("):], 3))
	}
	output = generatedC(output)
	reader := output[strings.Index(output, "oak___oak_json_read_Bench( oak_view_u8 src, u32 offset ) {"):]
	reader = reader[:strings.Index(reader, "\n}\n")]
	for _, want := range []string{
		"oak_json_scan_integer( src, colon.end )",  // the u64 field, in place
		"oak_json_scan_integer( src, at )",         // the array elements, from the element start
		"( src ).base[ open_at ] == ((u8)( 123 ))", // the opening brace by byte
		"( src ).base[ array_at ] == ((u8)( 91 ))", // the opening bracket by byte
		// A key the spellings miss is decoded in one pass when it is plain
		// ASCII (escapes to ASCII included); only other shapes reach the
		// tokenizer (section 20).
		"oak_json_key_ascii( src, at, (oak_span_u8){ keybuf.v, 64 } )",
		"oak___oak_json_keydecoded_Bench( oak_view_subslice_u8( keyview",
		// The fixed integer array: one structural pass over the span, then
		// every element parsed from its own extent (section 21).
		"oak_json_array_index( src, at, (oak_span_u32){ marks.v, 4 } )",
		"oak_json_digits_at( src, digits_at, oak_sub_u32( sep, digits_at ) )",
	} {
		if !strings.Contains(reader, want) {
			t.Fatalf("record reader lacks %q:\n%s", want, reader)
		}
	}
	for _, unwanted := range []string{"oak___oak_json_read_u64( src", "oak___oak_json_read_i32( src", "oak___oak_json_read_Bool( src", "oak_byte_pack_le_u32( src", "oak_byte_pack_le_u64( src", "oak_JsonToken separator"} {
		if strings.Contains(reader, unwanted) {
			t.Fatalf("record reader still calls the per-type reader %q:\n%s", unwanted, reader)
		}
	}
	// The scanner's word loop loads through proven packs: its guard is the
	// wrap-free form the checker recognizes, and no range check remains.
	scanner := output[strings.Index(output, "oak_json_scan_integer( oak_view_u8 src, u32 offset ) {"):]
	scanner = scanner[:strings.Index(scanner, "\n}\n")]
	for _, unwanted := range []string{"oak_byte_pack_le_u64( src", "oak_byte_pack_le_u32( src", "oak_view_index_u8("} {
		if strings.Contains(scanner, unwanted) {
			t.Fatalf("scanner still carries a range check %q:\n%s", unwanted, scanner)
		}
	}
	for _, unwanted := range []string{"oak_view_index_u8("} {
		if strings.Contains(reader, unwanted) {
			t.Fatalf("record reader still carries a range-checked read %q:\n%s", unwanted, reader)
		}
	}
	// The key classifier spells its field names as views of string
	// literals — static storage, no stores per call — and the key decoder
	// stores under its own guard.
	classifier := output[strings.Index(output, "oak___oak_json_key_Bench( oak_view_u8 src, oak_JsonToken key ) {"):]
	classifier = classifier[:strings.Index(classifier, "\n}\n")]
	if strings.Count(classifier, "oak_str_bytes(") != 3 || strings.Contains(classifier, "_data.v[") {
		t.Fatalf("key classifier does not spell its keys as string literals:\n%s", classifier)
	}
	decoder := output[strings.Index(output, "oak_json_key_decode( oak_view_u8 src, oak_JsonToken key, oak_span_u8 dst ) {"):]
	decoder = decoder[:strings.Index(decoder, "\n}\n")]
	for _, unwanted := range []string{"oak_span_store_u8(", "oak_view_index_u8("} {
		if strings.Contains(decoder, unwanted) {
			t.Fatalf("key decoder still carries a range check %q:\n%s", unwanted, decoder)
		}
	}
	for _, want := range []string{
		// Key and Boolean spellings load through packs the checker proved
		// in range under the wrap-free remaining guard: no check.
		"oak_byte_pack_le_u64_proven( src, at )",
		"oak_byte_pack_le_u32_proven( src, value_at )",
		"OAK_INLINE oak_JsonIntegerScan oak_json_scan_integer(",
		"OAK_INLINE u32 oak_json_skip_space(",
		"OAK_INLINE oak_JsonIntegerScan oak_json_digits_at(",
		// The digit words of an indexed element load through proven packs.
		"oak_byte_pack_le_u64_proven( src, oak_add_u32( base, ((u32)( 8 )) ) )",
		"oak_json_key_decode( src, key, (oak_span_u8){ storage.v, 64 } )",
		"oak_json_key_decoded_equal( decoded, key",
	} {
		if !strings.Contains(output, want) {
			t.Fatalf("emitted C lacks %q", want)
		}
	}
	code, abnormal := buildAndRun(t, "json_inline", jsonInlineProgram)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v), want 42", code, abnormal)
	}
}

// generatedC is emitted C with the binders of generated text written as
// their generator names them: in the C a parameter or a local that the
// compiler declared is `oak_0gen_<name>`, a spelling no name of a program
// has (codegen, cVariable). A test that holds the shape of generated code
// reads it this way, so that a fragment it must not find is one it could
// find.
func generatedC(c string) string {
	return strings.ReplaceAll(c, "oak_0gen_", "")
}
