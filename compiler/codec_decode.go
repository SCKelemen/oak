package compiler

import (
	"fmt"
	"strconv"

	"github.com/SCKelemen/oak/ast"
)

// Decoder helpers return concrete values plus offsets, not a token tree or
// borrowed aggregate. Recursive calls follow the statically bounded schema.
// The functions are built as typed syntax (compiler/synth.go):
// __oak_json_key_T classifies an object key, __oak_json_read_T reads one
// value at an offset, __oak_json_locate_T reads a whole document and
// reports failures with their byte offset (Result[T, JsonFault]), and
// __oak_json_decode_T is the same document read with the offset dropped
// (Result[T, JsonDecodeError]). Every error site records the offset of
// the offending token — a value's start after whitespace, an unknown or
// duplicate key's start, the byte where a separator or colon was expected,
// the byte where UTF-8 failed — and nested failures pass theirs up
// (docs/spec/71-codecs.md section 13, "Positions").
func (d *codecDeriver) deriveDecoder(typ string) error {
	if d.decodeGenerated == nil {
		d.decodeGenerated = map[string]bool{}
		d.decodeActive = map[string]bool{}
	}
	if d.decodeGenerated[typ] {
		return nil
	}
	if d.decodeActive[typ] {
		return fmt.Errorf("codec: recursive decoder type %s is unsupported", typ)
	}
	d.decodeActive[typ] = true
	defer delete(d.decodeActive, typ)
	if typ == "string" {
		return fmt.Errorf("codec: borrowed string decoding requires storage and lifetime contracts; use json_string_decode with caller storage")
	}
	for _, operation := range []string{"read", "decode", "locate"} {
		if d.names[codecName(operation, typ)] {
			return fmt.Errorf("codec: generated name %s conflicts with a declaration", codecName(operation, typ))
		}
	}
	readName, decodeName, locateName := codecName("read", typ), codecName("decode", typ), codecName("locate", typ)
	s := d.synth(readName, "the JSON reader", typ)
	var body []ast.Statement
	var keyFn, keyDecodedFn *ast.FunctionStatement
	keyDecodedName := ""
	// A record with View[u8, R] fields decodes as views of its input: the
	// reader and the decoder carry the region (docs/spec/50-borrowing.md
	// section 8c), and the reader's result is a per-type record declared
	// here, since the shared JsonDecoded[T] cannot carry a region.
	region := ""
	var decodedDecl *ast.ADTType
	switch codecPrimitive(typ) {
	case "u64", "i64":
		body = integerReader(s, typ)
	case "bool":
		body = boolReader(s)
	default:
		fields, err := d.fields(typ)
		if err != nil {
			return err
		}
		if region, err = viewRegion(typ, fields); err != nil {
			return err
		}
		for _, field := range fields {
			if field.view {
				continue
			}
			if err := d.deriveDecoder(field.typ); err != nil {
				return fmt.Errorf("codec field %s.%s: %w", typ, field.name, err)
			}
		}
		keyName := codecName("key", typ)
		if d.names[keyName] {
			return fmt.Errorf("codec: generated name %s conflicts with a declaration", keyName)
		}
		keyDecodedName = codecName("keydecoded", typ)
		if d.names[keyDecodedName] {
			return fmt.Errorf("codec: generated name %s conflicts with a declaration", keyDecodedName)
		}
		keyDecodedFn = keyDecodedClassifier(d.synth(keyDecodedName, "the JSON reader", typ), keyDecodedName, fields)
		keyFn = keyClassifier(d.synth(keyName, "the JSON reader", typ), keyName, keyDecodedName, fields)
		decodedName := ""
		if region != "" {
			decodedName = codecName("decoded", typ)
			if d.names[decodedName] {
				return fmt.Errorf("codec: generated name %s conflicts with a declaration", decodedName)
			}
			decodedDecl = s.recordType(decodedName, []string{region},
				s.set("value", s.app(typ, s.id(region))), s.set("next", s.id("u32")))
		}
		body = recordReader(s, typ, keyName, keyDecodedName, fields, decodedName)
	}
	srcType := func(b *synth) ast.Expression {
		if region != "" {
			return b.app("View", b.id("u8"), b.id(region))
		}
		return b.view(b.id("u8"))
	}
	regions := []string{}
	if region != "" {
		regions = []string{region}
	}
	readResult := decodedResult(s, typ)
	if region != "" {
		readResult = s.app("Result", s.app(codecName("decoded", typ), s.id(region)), s.id("JsonFault"))
	}
	readFn := s.fnRegions(readName, regions,
		[]*ast.FunctionParameter{s.param("src", srcType(s)), s.param("offset", s.id("u32"))},
		readResult, body...)

	// For this derivation subset, successful complete parsing establishes
	// UTF-8: scalar values and delimiters are ASCII, and matched keys are
	// validated literals or pass Unicode decoding. On failure, scan the full
	// input to retain InvalidEncoding precedence even beyond the first
	// syntax error — positioned at the first ill-formed byte. A view field's
	// bytes are a string token the tokenizer validated (json_token_full
	// checks every run with a byte above ASCII), so a borrowed record needs
	// no pass on success either. The positioned root does the work; the
	// plain root drops the offset.
	loc := d.synth(locateName, "the JSON reader", typ)
	locateResult := loc.app("Result", loc.id(typ), loc.id("JsonFault"))
	readResultType := decodedResult(loc, typ)
	encodingFault := func(b *synth) ast.Expression {
		return faultVariant(b, "InvalidEncoding", b.callOfMember("json_utf8_first_error", b.id("src")))
	}
	var success ast.Expression = loc.block(loc.expr(loc.variant("Ok", loc.field(loc.id("item"), "value"))))
	if region != "" {
		locateResult = loc.app("Result", loc.app(typ, loc.id(region)), loc.id("JsonFault"))
		readResultType = loc.app("Result", loc.app(codecName("decoded", typ), loc.id(region)), loc.id("JsonFault"))
	}
	locateFn := loc.fnRegions(locateName, regions,
		[]*ast.FunctionParameter{loc.param("src", srcType(loc))},
		locateResult,
		loc.decl("result", readResultType, loc.callOfHelper(readName, loc.id("src"), loc.u32(0))),
		loc.expr(loc.match(loc.id("result"),
			loc.arm("Err", "fault", loc.block(loc.expr(loc.cond(
				loc.callOfMember("json_valid_utf8", loc.id("src")),
				loc.block(loc.expr(loc.variant("Err", loc.id("fault")))),
				loc.block(loc.expr(encodingFault(loc))))))),
			loc.arm("Ok", "item", loc.block(
				loc.decl("trailing", loc.id("u32"), loc.callOfMember("json_skip_space", loc.id("src"), loc.field(loc.id("item"), "next"))),
				loc.expr(loc.cond(
					loc.ne(loc.id("trailing"), loc.callOfBuiltin("len", loc.id("src"))),
					loc.block(loc.expr(loc.cond(
						loc.callOfMember("json_valid_utf8", loc.id("src")),
						loc.block(loc.expr(faultVariant(loc, "InvalidSyntax", loc.id("trailing")))),
						loc.block(loc.expr(encodingFault(loc)))))),
					success)))))))

	dec := d.synth(decodeName, "the JSON reader", typ)
	decodeResult := dec.app("Result", dec.id(typ), dec.id("JsonDecodeError"))
	locatedType := dec.app("Result", dec.id(typ), dec.id("JsonFault"))
	if region != "" {
		decodeResult = dec.app("Result", dec.app(typ, dec.id(region)), dec.id("JsonDecodeError"))
		locatedType = dec.app("Result", dec.app(typ, dec.id(region)), dec.id("JsonFault"))
	}
	decodeFn := dec.fnRegions(decodeName, regions,
		[]*ast.FunctionParameter{dec.param("src", srcType(dec))},
		decodeResult,
		dec.decl("located", locatedType, dec.callOfHelper(locateName, dec.id("src"))),
		dec.expr(dec.match(dec.id("located"),
			dec.arm("Err", "fault", dec.block(dec.expr(dec.variant("Err", dec.field(dec.id("fault"), "error"))))),
			dec.arm("Ok", "value", dec.block(dec.expr(dec.variant("Ok", dec.id("value"))))))))
	if decodedDecl != nil {
		d.output = append(d.output, decodedDecl)
	}
	if keyDecodedFn != nil {
		d.output = append(d.output, keyDecodedFn)
	}
	if keyFn != nil {
		d.output = append(d.output, keyFn)
	}
	d.output = append(d.output, readFn, locateFn, decodeFn)
	d.decodeGenerated[typ] = true
	return nil
}

// decodedResult is Result[JsonDecoded[T], JsonFault].
func decodedResult(s *synth, typ string) ast.Expression {
	return s.app("Result", s.app("JsonDecoded", s.id(typ)), s.id("JsonFault"))
}

// faultVariant is .Err(JsonFault { error: .Name, at: at }).
func faultVariant(s *synth, name string, at ast.Expression) ast.Expression {
	return s.variant("Err", s.record("JsonFault", s.set("error", s.variant(name, nil)), s.set("at", at)))
}

// faultCode is .Err(JsonFault { error: json_decode_error(code), at: at }).
func faultCode(s *synth, code, at ast.Expression) ast.Expression {
	return s.variant("Err", s.record("JsonFault", s.set("error", s.callOfMember("json_decode_error", code)), s.set("at", at)))
}

// errBlock is { .Err(JsonFault { error: .Name, at: at }) }.
func errBlock(s *synth, name string, at ast.Expression) ast.Expression {
	return s.block(s.expr(faultVariant(s, name, at)))
}

// valueStart is json_skip_space(src, from): a value's first byte, the
// position an error about that value reports. Called only on error paths.
func valueStart(s *synth, from ast.Expression) ast.Expression {
	return s.callOfMember("json_skip_space", s.id("src"), from)
}

// setFault records a failure inside a record reader — its code in `status`
// and the offending byte in `fault_at` — as a block expression, the shape
// the conditional branches take.
func setFault(s *synth, code int64, at ast.Expression) ast.Expression {
	return s.block(s.assign("status", s.u32(code)), s.assign("fault_at", at))
}

// decodedItem completes a reader: item: JsonDecoded[T]; item.value = value;
// item.next = next; .Ok(item), after the leading statements.
func decodedItem(s *synth, typ string, value, next ast.Expression, leading ...ast.Statement) ast.Expression {
	statements := append(leading,
		s.decl("item", s.app("JsonDecoded", s.id(typ)), nil),
		s.store(s.field(s.id("item"), "value"), value),
		s.store(s.field(s.id("item"), "next"), next),
		s.expr(s.variant("Ok", s.id("item"))))
	return s.block(statements...)
}

// integerReader scans an integer token and range-checks its magnitude for
// the fixed width: unsigned types reject a sign, signed types accept one
// more magnitude when negative.
func integerReader(s *synth, typ string) []ast.Statement {
	bits, _ := strconv.Atoi(typ[1:])
	magnitude := func() ast.Expression { return s.field(s.id("raw"), "magnitude") }
	var success ast.Expression
	if codecPrimitive(typ) == "u64" {
		maximum := ^uint64(0)
		if bits < 64 {
			maximum = (uint64(1) << bits) - 1
		}
		conversion := magnitude()
		if bits < 64 {
			conversion = s.callOfBuiltin(typ+"_trunc_u64", magnitude())
		}
		success = s.cond(s.id("negative"), errBlock(s, "TypeMismatch", valueStart(s, s.id("offset"))),
			s.cond(s.gt(magnitude(), s.u64(maximum)), errBlock(s, "NumericOverflow", valueStart(s, s.id("offset"))),
				decodedItem(s, typ, conversion, s.field(s.id("raw"), "next"))))
	} else {
		negativeMax := uint64(1) << (bits - 1)
		conversion := ast.Expression(s.id("number"))
		if bits < 64 {
			conversion = s.callOfBuiltin(typ+"_trunc_i64", s.id("number"))
		}
		// number = negative ? -(magnitude - 1) - 1 : magnitude, so the most
		// negative value never overflows the positive range on the way.
		sign := s.expr(s.cond(s.and(s.id("negative"), s.gt(magnitude(), s.u64(0))),
			s.block(s.assign("number", s.sub(s.sub(s.i64(0), s.callOfBuiltin("i64_bits_u64", s.sub(magnitude(), s.u64(1)))), s.i64(1)))),
			s.block(s.assign("number", s.callOfBuiltin("i64_bits_u64", magnitude())))))
		success = s.block(
			s.decl("limit", s.id("u64"), s.cond(s.id("negative"), s.u64(negativeMax), s.u64(negativeMax-1))),
			s.expr(s.cond(s.gt(magnitude(), s.id("limit")), errBlock(s, "NumericOverflow", valueStart(s, s.id("offset"))),
				decodedItem(s, typ, conversion, s.field(s.id("raw"), "next"),
					s.decl("number", s.id("i64"), s.i64(0)),
					sign))))
	}
	// The value's start after whitespace is the position of every error
	// the scanner or the width check reports; it is computed only on that
	// path, since the scanner skips the space itself (the hot path stays
	// one call, docs/spec/71-codecs.md section 19).
	return []ast.Statement{
		s.decl("raw", s.id("JsonIntegerScan"), s.callOfMember("json_scan_integer", s.id("src"), s.id("offset"))),
		// The status's low byte: 0/1 for positive/negative, or the error code
		// plus one; the bits above carry the terminator the scanner saw.
		s.decl("code", s.id("u32"), s.infix(s.field(s.id("raw"), "status"), "&", s.u32(255))),
		s.decl("negative", s.id("Bool"), s.eq(s.id("code"), s.u32(1))),
		s.expr(s.cond(s.gt(s.id("code"), s.u32(1)),
			s.block(s.expr(faultCode(s, s.sub(s.id("code"), s.u32(1)), valueStart(s, s.id("offset"))))),
			success)),
	}
}

// srcWord is the little-endian u32 of src[at+base .. at+base+3], as the
// or of four shifted bytes.
func srcWord(s *synth, at func() ast.Expression, base int) ast.Expression {
	terms := make([]ast.Expression, 0, 4)
	for k := 0; k < 4; k++ {
		terms = append(terms, s.infix(s.conv("u32", s.index(s.id("src"), s.add(at(), s.u32(int64(base+k))))), "<<", s.u32(int64(8*k))))
	}
	return s.chain("|", terms...)
}

// srcWord64 is the little-endian u64 of src[at+base .. at+base+7]; the
// backend coalesces the eight bytes into one checked load.
func srcWord64(s *synth, at func() ast.Expression, base int) ast.Expression {
	terms := make([]ast.Expression, 0, 8)
	for k := 0; k < 8; k++ {
		terms = append(terms, s.infix(s.conv("u64", s.index(s.id("src"), s.add(at(), s.u32(int64(base+k))))), "<<", s.u64(uint64(8*k))))
	}
	return s.chain("|", terms...)
}

// srcRemaining is the wrap-free guard that n bytes remain at `at`:
// `len(src) >= n && at <= len(src) - n`, the spelling the extent facts
// accept (docs/spec/50-borrowing.md), so the byte reads under it are
// proven and the packed loads carry no check.
func srcRemaining(s *synth, at func() ast.Expression, n int) ast.Expression {
	return s.and(s.ge(s.callOfBuiltin("len", s.id("src")), s.u32(int64(n))),
		s.le(at(), s.sub(s.callOfBuiltin("len", s.id("src")), s.u32(int64(n)))))
}

// tokenAt is JsonToken { kind, start: at, end: at + n }.
func tokenAt(s *synth, kind int64, at func() ast.Expression, n int) ast.Expression {
	return s.record("JsonToken", s.set("kind", s.u32(kind)), s.set("start", at()), s.set("end", s.add(at(), s.u32(int64(n)))))
}

// boolReader matches the literals true and false by their packed bytes
// before falling back to the tokenizer.
func boolReader(s *synth) []ast.Statement {
	at := func() ast.Expression { return s.id("at") }
	kind := func() ast.Expression { return s.field(s.id("part"), "kind") }
	return []ast.Statement{
		s.decl("at", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), s.id("offset"))),
		s.decl("part", s.id("JsonToken"), nil),
		s.expr(s.cond(
			s.and(srcRemaining(s, at, 4), s.eq(srcWord(s, at, 0), s.u32(1702195828)), s.callOfMember("json_value_boundary", s.id("src"), s.add(at(), s.u32(4)))),
			s.block(s.assign("part", tokenAt(s, 8, at, 4))),
			s.cond(
				s.and(srcRemaining(s, at, 5), s.eq(srcWord(s, at, 0), s.u32(1936482662)), s.eq(s.index(s.id("src"), s.add(at(), s.u32(4))), s.u8(101)), s.callOfMember("json_value_boundary", s.id("src"), s.add(at(), s.u32(5)))),
				s.block(s.assign("part", tokenAt(s, 9, at, 5))),
				s.block(s.assign("part", s.callOfMember("json_token", s.id("src"), at())))))),
		s.expr(s.cond(s.le(kind(), s.u32(1)), errBlock(s, "InvalidSyntax", at()),
			s.cond(s.and(s.ne(kind(), s.u32(8)), s.ne(kind(), s.u32(9))), errBlock(s, "TypeMismatch", at()),
				decodedItem(s, "Bool", s.eq(kind(), s.u32(8)), s.field(s.id("part"), "end"))))),
	}
}

// scalarDecode decodes an integer or Boolean field in place inside a record
// reader: the scanner's status and the width check set `status`, a success
// stores the value, advances `at`, and runs `done`. Inlining the per-type
// reader saves its Result round trip — the aggregate return and the error
// code mapped to a variant and back — on the decoder's hot path
// (docs/spec/71-codecs.md section 19). Nil for any other type.
func scalarDecode(s *synth, typ string, from ast.Expression, store func(ast.Expression) ast.Statement, done ...ast.Statement) []ast.Statement {
	// Every failure of a scalar is positioned at the value's start after
	// whitespace, computed on the failure path only: the scanner skips the
	// space itself and the hot path stays one call.
	setStatus := func(code int64) ast.Expression { return setFault(s, code, valueStart(s, from)) }
	success := func(value ast.Expression, next ast.Expression, leading ...ast.Statement) ast.Expression {
		statements := append(leading, store(value), s.assign("at", next))
		return s.block(append(statements, done...)...)
	}
	switch codecPrimitive(typ) {
	case "u64", "i64":
		bits, _ := strconv.Atoi(typ[1:])
		magnitude := func() ast.Expression { return s.field(s.id("raw"), "magnitude") }
		next := func() ast.Expression { return s.field(s.id("raw"), "next") }
		code := func() ast.Expression { return s.infix(s.field(s.id("raw"), "status"), "&", s.u32(255)) }
		negative := func() ast.Expression { return s.eq(code(), s.u32(1)) }
		var checked ast.Expression
		if codecPrimitive(typ) == "u64" {
			maximum := ^uint64(0)
			if bits < 64 {
				maximum = (uint64(1) << bits) - 1
			}
			conversion := magnitude()
			if bits < 64 {
				conversion = s.callOfBuiltin(typ+"_trunc_u64", magnitude())
			}
			checked = s.cond(negative(), setStatus(3),
				s.cond(s.gt(magnitude(), s.u64(maximum)), setStatus(4),
					success(conversion, next())))
		} else {
			negativeMax := uint64(1) << (bits - 1)
			conversion := ast.Expression(s.id("number"))
			if bits < 64 {
				conversion = s.callOfBuiltin(typ+"_trunc_i64", s.id("number"))
			}
			sign := s.expr(s.cond(s.and(negative(), s.gt(magnitude(), s.u64(0))),
				s.block(s.assign("number", s.sub(s.sub(s.i64(0), s.callOfBuiltin("i64_bits_u64", s.sub(magnitude(), s.u64(1)))), s.i64(1)))),
				s.block(s.assign("number", s.callOfBuiltin("i64_bits_u64", magnitude())))))
			checked = s.block(
				s.decl("limit", s.id("u64"), s.cond(negative(), s.u64(negativeMax), s.u64(negativeMax-1))),
				s.expr(s.cond(s.gt(magnitude(), s.id("limit")), setStatus(4),
					success(conversion, next(), s.decl("number", s.id("i64"), s.i64(0)), sign))))
		}
		return []ast.Statement{
			s.decl("raw", s.id("JsonIntegerScan"), s.callOfMember("json_scan_integer", s.id("src"), from)),
			// The terminator the scanner saw, for the separator step: bit 0
			// known, the byte above it.
			s.assign("term", s.infix(s.field(s.id("raw"), "status"), ">>", s.u32(9))),
			// The status's low byte above one is json_decode_error_code + 1.
			s.expr(s.cond(s.gt(code(), s.u32(1)),
				s.block(s.assign("status", s.sub(code(), s.u32(1))), s.assign("fault_at", valueStart(s, from))),
				checked)),
		}
	case "bool":
		at := func() ast.Expression { return s.id("value_at") }
		kind := func() ast.Expression { return s.field(s.id("part"), "kind") }
		return []ast.Statement{
			s.decl("value_at", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), from)),
			s.decl("part", s.id("JsonToken"), nil),
			s.expr(s.cond(
				s.and(srcRemaining(s, at, 4), s.eq(srcWord(s, at, 0), s.u32(1702195828)), s.callOfMember("json_value_boundary", s.id("src"), s.add(at(), s.u32(4)))),
				s.block(s.assign("part", tokenAt(s, 8, at, 4))),
				s.cond(
					s.and(srcRemaining(s, at, 5), s.eq(srcWord(s, at, 0), s.u32(1936482662)), s.eq(s.index(s.id("src"), s.add(at(), s.u32(4))), s.u8(101)), s.callOfMember("json_value_boundary", s.id("src"), s.add(at(), s.u32(5)))),
					s.block(s.assign("part", tokenAt(s, 9, at, 5))),
					s.block(s.assign("part", s.callOfMember("json_token", s.id("src"), at())))))),
			s.expr(s.cond(s.le(kind(), s.u32(1)), setStatus(2),
				s.cond(s.and(s.ne(kind(), s.u32(8)), s.ne(kind(), s.u32(9))), setStatus(3),
					success(s.eq(kind(), s.u32(8)), s.field(s.id("part"), "end"))))),
		}
	}
	return nil
}

// arrayIndexPath is the structural-index fast path of a fixed array of
// integers (docs/spec/71-codecs.md section 21), a statement that either
// decodes every element and moves `at` past the closing bracket with
// `index` at the length, or leaves everything for the sequential loop. The
// index gives every element's extent, so each is parsed from its own bytes
// by json_digits_at with no run count and no dependency on the element
// before it. For other element types it is an empty statement.
func arrayIndexPath(s *synth, field codecField, fieldOf func(string) ast.Expression, setStatus func(int64, ast.Expression) ast.Expression) ast.Statement {
	primitive := codecPrimitive(field.typ)
	if primitive != "u64" && primitive != "i64" {
		// No index for other element types: the terminator reset the loop
		// performs anyway stands in for the statement.
		return s.assign("term", s.u32(0))
	}
	length := field.length
	// The last mark is read into a local once: the checker proves a load
	// at a local it has just compared against the length, not one through
	// an array element.
	last := func() ast.Expression { return s.id("last") }
	magnitude := func() ast.Expression { return s.field(s.id("raw"), "magnitude") }
	store := func(value ast.Expression) ast.Statement {
		return s.store(s.index(fieldOf(field.name), s.id("fi")), value)
	}
	fail := s.block(s.assign("fast", s.boolean(false)))
	advance := func() []ast.Statement {
		return []ast.Statement{s.assign("start", s.add(s.index(s.id("marks"), s.id("fi")), s.u32(1))), s.assign("fi", s.add(s.id("fi"), s.u32(1)))}
	}
	bits, _ := strconv.Atoi(field.typ[1:])
	var checked ast.Expression
	if primitive == "u64" {
		maximum := ^uint64(0)
		if bits < 64 {
			maximum = (uint64(1) << bits) - 1
		}
		conversion := magnitude()
		if bits < 64 {
			conversion = s.callOfBuiltin(field.typ+"_trunc_u64", magnitude())
		}
		// An unsigned element takes no sign: the sign byte is left to the
		// sequential loop, which reports TypeMismatch.
		checked = s.cond(s.or(s.id("negative"), s.gt(magnitude(), s.u64(maximum))), fail,
			s.block(append([]ast.Statement{store(conversion)}, advance()...)...))
	} else {
		negativeMax := uint64(1) << (bits - 1)
		conversion := ast.Expression(s.id("number"))
		if bits < 64 {
			conversion = s.callOfBuiltin(field.typ+"_trunc_i64", s.id("number"))
		}
		checked = s.block(
			s.decl("limit", s.id("u64"), s.cond(s.id("negative"), s.u64(negativeMax), s.u64(negativeMax-1))),
			s.expr(s.cond(s.gt(magnitude(), s.id("limit")), fail,
				s.block(append([]ast.Statement{
					s.decl("number", s.id("i64"), s.i64(0)),
					s.expr(s.cond(s.and(s.id("negative"), s.gt(magnitude(), s.u64(0))),
						s.block(s.assign("number", s.sub(s.sub(s.i64(0), s.callOfBuiltin("i64_bits_u64", s.sub(magnitude(), s.u64(1)))), s.i64(1)))),
						s.block(s.assign("number", s.callOfBuiltin("i64_bits_u64", magnitude())))))},
					append([]ast.Statement{store(conversion)}, advance()...)...)...))))
	}
	// One element: its bytes run from `start` to the recorded separator.
	// A space before the number is skipped; a sign is noted; a leading zero
	// on more than one digit, a byte that is not a digit anywhere (a space
	// before the separator included), or an unsupported length leaves the
	// array to the sequential loop and its exact errors.
	element := s.block(
		s.decl("sep", s.id("u32"), s.index(s.id("marks"), s.id("fi"))),
		s.expr(s.cond(s.and(s.lt(s.id("start"), srcLenExpr(s)), s.callOfMember("json_space", s.index(s.id("src"), s.id("start")))),
			s.block(s.assign("start", s.callOfMember("json_skip_space", s.id("src"), s.id("start")))), nil)),
		// The loads are guarded by the input's length, not the separator,
		// so the checker proves them; a start at the separator reads a
		// comma or bracket, never a sign, and then fails below as before.
		s.decl("negative", s.id("Bool"), s.and(s.lt(s.id("start"), srcLenExpr(s)), s.eq(s.index(s.id("src"), s.id("start")), s.u8(45)))),
		s.decl("digits_at", s.id("u32"), s.cond(s.id("negative"), s.add(s.id("start"), s.u32(1)), s.id("start"))),
		s.expr(s.cond(s.or(s.ge(s.id("digits_at"), s.id("sep")),
			s.and(s.and(s.gt(s.sub(s.id("sep"), s.id("digits_at")), s.u32(1)), s.lt(s.id("digits_at"), srcLenExpr(s))), s.eq(s.index(s.id("src"), s.id("digits_at")), s.u8(48)))),
			fail,
			s.block(
				s.decl("raw", s.id("JsonIntegerScan"), s.callOfMember("json_digits_at", s.id("src"), s.id("digits_at"), s.sub(s.id("sep"), s.id("digits_at")))),
				s.expr(s.cond(s.ne(s.field(s.id("raw"), "status"), s.u32(0)), fail, checked))))))
	return s.block(
		s.decl("marks", s.array(length, s.id("u32")), nil),
		s.decl("found", s.id("u32"), s.callOfMember("json_array_index", s.id("src"), s.id("at"), s.callOfBuiltin("span", s.addressOf("marks")))),
		s.decl("last", s.id("u32"), s.index(s.id("marks"), s.u32(length-1))),
		s.decl("fast", s.id("Bool"), s.and(s.eq(s.id("found"), s.u32(length)), s.lt(last(), srcLenExpr(s)), s.eq(s.index(s.id("src"), last()), s.u8(93)))),
		s.expr(s.cond(s.id("fast"), s.block(
			s.decl("start", s.id("u32"), s.id("at")),
			s.decl("fi", s.id("u32"), s.intLit(0)),
			s.loop(s.and(s.lt(s.id("fi"), s.u32(length)), s.id("fast")), element.Block.Statements...),
			s.expr(s.cond(s.id("fast"), s.block(
				s.assign("at", s.add(last(), s.u32(1))),
				s.assign("index", s.u32(length))), nil))), nil))).Block
}

func srcLenExpr(s *synth) ast.Expression { return s.callOfBuiltin("len", s.id("src")) }

// keyClassifier maps an object key token to its 1-based field index, 0 for
// an unknown key. Key storage stays out of the record reader's live state.
// plainSpelling reports whether a wire name is printable ASCII without a
// quote or backslash, so it can be spelled as a string literal.
func plainSpelling(wire string) bool {
	if wire == "" {
		return false
	}
	for i := 0; i < len(wire); i++ {
		b := wire[i]
		if b < 32 || b > 126 || b == '"' || b == '\\' {
			return false
		}
	}
	return true
}

// keyDecodedClassifier maps a decoded key (its bytes, escapes resolved)
// to its 1-based field index, 0 for none: the byte comparison both the
// fused ASCII key path and the general classifier end in.
func keyDecodedClassifier(k *synth, name string, fields []codecField) *ast.FunctionStatement {
	body := keySpellings(k, fields)
	var decoded ast.Expression = k.u32(0)
	for i := len(fields) - 1; i >= 0; i-- {
		decoded = k.cond(k.callOfMember("json_key_decoded_equal", k.id("decoded"), k.id(fmt.Sprintf("key%d", i))), k.u32(int64(i+1)), decoded)
	}
	body = append(body, k.expr(decoded))
	return k.fn(name, []*ast.FunctionParameter{k.param("decoded", k.view(k.id("u8")))}, k.id("u32"), body...)
}

// keySpellings declares key0..keyN, one view per field's wire name.
func keySpellings(k *synth, fields []codecField) []ast.Statement {
	body := []ast.Statement{}
	for i, field := range fields {
		// A spelling of plain printable ASCII is a view of a string literal
		// — static storage in the emitted C, no stores per call. Any other
		// spelling is built byte by byte, which admits every byte.
		if plainSpelling(field.wire) {
			body = append(body, k.decl(fmt.Sprintf("key%d", i), k.view(k.id("u8")), k.callOfBuiltin("str_bytes", k.str(field.wire))))
			continue
		}
		data := fmt.Sprintf("key%d_data", i)
		body = append(body, k.decl(data, k.array(int64(len(field.wire)), k.id("u8")), nil))
		for j, b := range []byte(field.wire) {
			body = append(body, k.store(k.index(k.id(data), k.intLit(int64(j))), k.u8(int64(b))))
		}
		body = append(body, k.decl(fmt.Sprintf("key%d", i), k.view(k.id("u8")), k.callOfBuiltin("view", k.addressOf(data))))
	}
	return body
}

func keyClassifier(k *synth, name, decodedName string, fields []codecField) *ast.FunctionStatement {
	body := keySpellings(k, fields)
	// The tokenizer path is reached for escaped, non-ASCII, and unknown
	// keys. A key that decodes into sixty-four bytes is decoded once and
	// compared byte for byte against each spelling; one that does not fit
	// keeps the per-field Unicode comparison.
	var semantic ast.Expression = k.u32(0)
	for i := len(fields) - 1; i >= 0; i-- {
		semantic = k.cond(k.callOfMember("json_key_equal", k.id("src"), k.id("key"), k.id(fmt.Sprintf("key%d", i))), k.u32(int64(i+1)), semantic)
	}
	body = append(body,
		k.decl("storage", k.array(64, k.id("u8")), nil),
		k.decl("decoded_len", k.id("u32"), k.callOfMember("json_key_decode", k.id("src"), k.id("key"), k.callOfBuiltin("span", k.addressOf("storage")))),
		k.decl("storage_view", k.view(k.id("u8")), k.callOfBuiltin("view", k.addressOf("storage"))),
		k.expr(k.cond(k.eq(k.id("decoded_len"), k.u32(4294967295)), k.block(k.expr(semantic)),
			k.block(k.expr(k.callOfHelper(decodedName, k.callOfBuiltin("subslice", k.id("storage_view"), k.u32(0), k.id("decoded_len"))))))))
	return k.fn(name, []*ast.FunctionParameter{k.param("src", k.view(k.id("u8"))), k.param("key", k.id("JsonToken"))}, k.id("u32"), body...)
}

// recordReader reads an object: braces, keys classified by the fast path
// or the classifier, each field decoded once, separators checked, and
// every field required.
func recordReader(s *synth, typ, keyName, keyDecodedName string, fields []codecField, decodedName string) []ast.Statement {
	at := func() ast.Expression { return s.id("at") }
	status := func() ast.Expression { return s.id("status") }
	srcLen := func() ast.Expression { return s.callOfBuiltin("len", s.id("src")) }
	setStatus := func(code int64, at ast.Expression) ast.Expression { return setFault(s, code, at) }
	// A borrowed record (decodedName set) cannot start from a zero record
	// holding views, so its fields decode into locals — a view's start and
	// length as two words — and the record is built once at the end.
	views := decodedName != ""
	local := func(i int) string { return fmt.Sprintf("field%d", i) }
	fieldIndex := map[string]int{}
	for i, field := range fields {
		fieldIndex[field.name] = i
	}
	fieldOf := func(name string) ast.Expression {
		if views {
			return s.id(local(fieldIndex[name]))
		}
		return s.field(s.id("value"), name)
	}
	storeField := func(name string, value ast.Expression) ast.Statement {
		if views {
			return s.assign(local(fieldIndex[name]), value)
		}
		return s.store(s.field(s.id("value"), name), value)
	}
	readCall := func(field codecField, from ast.Expression) ast.Expression {
		return s.callOfHelper(codecName("read", field.typ), s.id("src"), from)
	}
	// A nested reader's fault passes its code and its position up.
	failArm := func() *ast.MatchArm {
		return s.arm("Err", "reason", s.block(
			s.assign("status", s.callOfMember("json_decode_error_code", s.field(s.id("reason"), "error"))),
			s.assign("fault_at", s.field(s.id("reason"), "at"))))
	}

	inner := []ast.Statement{}
	if views {
		for i, field := range fields {
			switch {
			case field.view:
				inner = append(inner,
					s.decl(local(i)+"_start", s.id("u32"), s.intLit(0)),
					s.decl(local(i)+"_len", s.id("u32"), s.intLit(0)))
			case field.nullable:
				inner = append(inner, s.decl(local(i), s.app("Option", s.id(field.typ)), nil))
			case field.length > 0:
				inner = append(inner, s.decl(local(i), s.array(field.length, s.id(field.typ)), nil))
			default:
				inner = append(inner, s.decl(local(i), s.id(field.typ), nil))
			}
		}
	} else {
		inner = append(inner, s.decl("value", s.id(typ), nil))
	}
	inner = append(inner,
		s.decl("at", s.id("u32"), s.field(s.id("opening"), "end")),
		s.decl("status", s.id("u32"), s.intLit(0)),
		s.decl("fault_at", s.id("u32"), s.intLit(0)),
		s.decl("done", s.id("Bool"), s.boolean(false)),
		// The byte that ended the last scalar, when the scanner saw it:
		// bit 0 known, the byte above. Zero when unknown.
		s.decl("term", s.id("u32"), s.intLit(0)))
	for i := range fields {
		inner = append(inner, s.decl(fmt.Sprintf("seen%d", i), s.id("Bool"), s.boolean(false)))
	}
	// The whitespace after the brace is skipped once: the first key's
	// detection starts at `first`.
	inner = append(inner,
		s.decl("first", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), at())),
		s.assign("at", s.id("first")),
		s.expr(s.cond(s.and(s.lt(s.id("first"), srcLen()), s.eq(s.index(s.id("src"), s.id("first")), s.u8(125))),
			s.block(s.assign("done", s.boolean(true)), s.assign("at", s.add(s.id("first"), s.u32(1)))), nil)))

	// Key detection: match bounded literal spellings directly; escaped and
	// unusual keys retain the full tokenizer and Unicode comparison path.
	// A key the spellings do not match is first decoded in one pass when
	// it is plain ASCII with escapes to ASCII (json_key_ascii); any other
	// shape takes the tokenizer and the general classifier, so the
	// verdicts and fault positions are those of the tokenizer path.
	tokenizerPath := s.block(
		s.assign("key", s.callOfMember("json_token", s.id("src"), at())),
		s.assign("field_index", s.callOfHelper(keyName, s.id("src"), s.id("key"))))
	var detect ast.Expression = s.cond(s.boolean(true), s.block(
		s.decl("keybuf", s.array(64, s.id("u8")), nil),
		s.decl("keyscan", s.id("JsonKeyScan"), s.callOfMember("json_key_ascii", s.id("src"), at(), s.callOfBuiltin("span", s.addressOf("keybuf")))),
		s.expr(s.cond(s.field(s.id("keyscan"), "ok"), s.block(
			s.assign("key", s.record("JsonToken", s.set("kind", s.u32(6)), s.set("start", at()), s.set("end", s.field(s.id("keyscan"), "end")))),
			s.decl("keyview", s.view(s.id("u8")), s.callOfBuiltin("view", s.addressOf("keybuf"))),
			s.assign("field_index", s.callOfHelper(keyDecodedName, s.callOfBuiltin("subslice", s.id("keyview"), s.u32(0), s.field(s.id("keyscan"), "length"))))),
			tokenizerPath))), nil)
	for i := len(fields) - 1; i >= 0; i-- {
		literal := []byte("\"" + fields[i].wire + "\"")
		plain := len(literal) <= 34
		for _, b := range []byte(fields[i].wire) {
			plain = plain && b >= 32 && b < 127 && b != '\\' && b != '"'
		}
		if !plain {
			continue
		}
		terms := []ast.Expression{srcRemaining(s, at, len(literal))}
		for j := 0; j < len(literal); {
			if j == 0 && len(literal) >= 8 {
				var word uint64
				for k := 0; k < 8; k++ {
					word |= uint64(literal[k]) << (8 * k)
				}
				terms = append(terms, s.eq(srcWord64(s, at, 0), s.u64(word)))
				j += 8
			} else if len(literal)-j >= 4 {
				var word uint32
				for k := 0; k < 4; k++ {
					word |= uint32(literal[j+k]) << (8 * k)
				}
				terms = append(terms, s.eq(srcWord(s, at, j), s.u32(int64(word))))
				j += 4
			} else {
				terms = append(terms, s.eq(s.index(s.id("src"), s.add(at(), s.u32(int64(j)))), s.u8(int64(literal[j]))))
				j++
			}
		}
		detect = s.cond(s.and(terms...), s.block(
			s.assign("field_index", s.u32(int64(i+1))),
			s.assign("key", tokenAt(s, 6, at, len(literal)))), detect)
	}

	// Field dispatch on field_index, innermost first.
	keyStart := func() ast.Expression { return s.field(s.id("key"), "start") }
	var dispatch ast.Expression = setStatus(7, keyStart())
	for i := len(fields) - 1; i >= 0; i-- {
		field := fields[i]
		seen := fmt.Sprintf("seen%d", i)
		part := fmt.Sprintf("part%d", i)
		colonEnd := func() ast.Expression { return s.field(s.id("colon"), "end") }
		var decode ast.Expression
		switch {
		case field.view:
			// The string token, quotes included, becomes the view: its
			// start and length are kept until the record is built.
			decode = s.block(
				s.decl("token", s.id("JsonToken"), s.callOfMember("json_token", s.id("src"), colonEnd())),
				s.expr(s.cond(s.eq(s.field(s.id("token"), "kind"), s.u32(6)),
					s.block(
						s.assign(local(i)+"_start", s.field(s.id("token"), "start")),
						s.assign(local(i)+"_len", s.sub(s.field(s.id("token"), "end"), s.field(s.id("token"), "start"))),
						s.assign("at", s.field(s.id("token"), "end")),
						s.assign(seen, s.boolean(true))),
					s.cond(s.le(s.field(s.id("token"), "kind"), s.u32(1)), setStatus(2, s.field(s.id("token"), "start")), setStatus(3, s.field(s.id("token"), "start"))))))
		case field.nullable:
			decode = s.block(
				s.decl("token", s.id("JsonToken"), s.callOfMember("json_token", s.id("src"), colonEnd())),
				s.expr(s.cond(s.eq(s.field(s.id("token"), "kind"), s.u32(10)),
					s.block(
						s.decl("absent", s.app("Option", s.id(field.typ)), s.variant("None", nil)),
						storeField(field.name, s.id("absent")),
						s.assign("at", s.field(s.id("token"), "end")),
						s.assign(seen, s.boolean(true))),
					s.block(
						s.decl(part, decodedResult(s, field.typ), readCall(field, colonEnd())),
						s.expr(s.match(s.id(part), failArm(), s.arm("Ok", "decoded", s.block(
							s.decl("present", s.app("Option", s.id(field.typ)), s.variant("Some", s.field(s.id("decoded"), "value"))),
							storeField(field.name, s.id("present")),
							s.assign("at", s.field(s.id("decoded"), "next")),
							s.assign(seen, s.boolean(true))))))))))
		case field.length == 0:
			if inline := scalarDecode(s, field.typ, colonEnd(), func(value ast.Expression) ast.Statement {
				return storeField(field.name, value)
			}, s.assign(seen, s.boolean(true))); inline != nil {
				decode = s.block(inline...)
				break
			}
			decode = s.block(
				s.decl(part, decodedResult(s, field.typ), readCall(field, colonEnd())),
				s.expr(s.match(s.id(part), failArm(), s.arm("Ok", "decoded", s.block(
					storeField(field.name, s.field(s.id("decoded"), "value")),
					s.assign("at", s.field(s.id("decoded"), "next")),
					s.assign(seen, s.boolean(true)))))))
		default:
			// After an element: at the declared length a closing bracket ends
			// the array and a comma means too many elements (LengthMismatch,
			// unless what follows is malformed); before it a comma continues
			// and a closing bracket means too few. One byte under its guard,
			// no token record; every fault is positioned at the byte read.
			sepEnd := func() ast.Expression { return s.add(s.id("separator_at"), s.u32(1)) }
			termIs := func(b int64) ast.Expression {
				return s.and(s.ne(s.infix(s.id("term"), "&", s.u32(1)), s.u32(0)), s.eq(s.infix(s.id("term"), ">>", s.u32(1)), s.u32(b)))
			}
			// Too many elements after a comma: what follows decides between
			// InvalidSyntax and LengthMismatch.
			extra := func(after ast.Expression) ast.Expression {
				return s.block(
					s.decl("extra", s.id("JsonToken"), s.callOfMember("json_token", s.id("src"), after)),
					s.expr(s.cond(s.or(s.le(s.field(s.id("extra"), "kind"), s.u32(1)), s.eq(s.field(s.id("extra"), "kind"), s.u32(12))),
						setStatus(2, s.field(s.id("extra"), "start")), setStatus(8, s.field(s.id("extra"), "start")))))
			}
			// The separator read from the input, one byte under its guard: at
			// the declared length a closing bracket ends the array and a comma
			// means too many elements; before it a comma continues and a
			// closing bracket means too few.
			atLength := s.cond(s.eq(s.id("unit"), s.u8(93)), s.block(s.assign("at", sepEnd())),
				s.cond(s.eq(s.id("unit"), s.u8(44)), extra(sepEnd()), setStatus(2, s.id("separator_at"))))
			beforeLength := s.cond(s.eq(s.id("unit"), s.u8(93)), setStatus(8, s.id("separator_at")),
				s.cond(s.eq(s.id("unit"), s.u8(44)), s.block(s.assign("at", sepEnd())), setStatus(2, s.id("separator_at"))))
			withUnit := s.block(
				s.decl("unit", s.id("u8"), s.index(s.id("src"), s.id("separator_at"))),
				s.expr(s.cond(s.eq(s.id("index"), s.u32(field.length)), s.block(s.expr(atLength)), beforeLength)))
			skipSeparator := s.block(
				s.assign("direct", s.boolean(false)),
				s.decl("separator_at", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), at())),
				s.expr(s.cond(s.lt(s.id("separator_at"), srcLen()), withUnit, setStatus(2, s.id("separator_at")))))
			// The separator the scanner already saw needs neither skip nor
			// load: a comma continues and the next element scans from the
			// byte after it; a closing bracket ends.
			commaKnown := s.cond(s.eq(s.id("index"), s.u32(field.length)), extra(s.add(at(), s.u32(1))),
				s.block(s.assign("at", s.add(at(), s.u32(1))), s.assign("direct", s.boolean(true))))
			bracketKnown := s.cond(s.eq(s.id("index"), s.u32(field.length)), s.block(s.assign("at", s.add(at(), s.u32(1)))), setStatus(8, at()))
			afterElement := []ast.Statement{
				s.expr(s.cond(termIs(44), commaKnown, s.cond(termIs(93), bracketKnown, skipSeparator))),
			}
			// A scalar element scans from `at`, which the closing-bracket test
			// or the comma the scanner saw has moved to the element.
			var elementDecode ast.Expression
			if inline := scalarDecode(s, field.typ, at(), func(value ast.Expression) ast.Statement {
				return s.store(s.index(fieldOf(field.name), s.id("index")), value)
			}, s.assign("index", s.add(s.id("index"), s.u32(1)))); inline != nil {
				elementDecode = s.block(inline...)
			} else {
				elementDecode = s.block(
					s.decl("part", decodedResult(s, field.typ), readCall(field, at())),
					s.expr(s.match(s.id("part"), failArm(), s.arm("Ok", "decoded", s.block(
						s.store(s.index(fieldOf(field.name), s.id("index")), s.field(s.id("decoded"), "value")),
						s.assign("at", s.field(s.id("decoded"), "next")),
						s.assign("index", s.add(s.id("index"), s.u32(1))))))))
			}
			// A fixed array of integers is indexed first: one vector pass
			// records the separator positions, then every element scans from
			// its own start and ends at its recorded separator, so the scans
			// wait on nothing but their own bytes. Any element that fails, or
			// ends elsewhere, leaves the sequential loop to reparse from the
			// bracket with the errors and positions it always produced.
			fastArray := arrayIndexPath(s, field, fieldOf, setStatus)
			// The opening bracket is one byte after whitespace; anything else
			// is classified by the tokenizer only to pick the error.
			decode = s.block(
				s.decl("array_at", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), colonEnd())),
				s.expr(s.cond(s.not(s.and(s.lt(s.id("array_at"), srcLen()), s.eq(s.index(s.id("src"), s.id("array_at")), s.u8(91)))),
					s.block(
						s.decl("array_start", s.id("JsonToken"), s.callOfMember("json_token", s.id("src"), s.id("array_at"))),
						s.expr(s.cond(s.le(s.field(s.id("array_start"), "kind"), s.u32(1)), setStatus(2, s.id("array_at")), setStatus(3, s.id("array_at"))))),
					s.block(
						s.assign("at", s.add(s.id("array_at"), s.u32(1))),
						s.decl("index", s.id("u32"), s.intLit(0)),
						fastArray,
						// After a comma the scanner saw, the element scans from the
						// byte after it: the scanner skips whitespace itself, and a
						// closing bracket there fails as InvalidSyntax at that byte
						// as before. Otherwise the closing bracket is looked for past
						// the whitespace first.
						s.decl("direct", s.id("Bool"), s.boolean(false)),
						s.loop(s.and(s.lt(s.id("index"), s.u32(field.length)), s.eq(status(), s.u32(0))),
							s.assign("term", s.u32(0)),
							// Straight to the scanner only when the byte after the comma
							// starts a number; a closing bracket or whitespace there takes
							// the lookahead, so `[1,]` stays InvalidSyntax at the bracket.
							s.expr(s.cond(s.or(s.not(s.id("direct")), s.not(s.and(s.lt(at(), srcLen()),
								s.or(s.callOfMember("json_digit", s.index(s.id("src"), at())), s.eq(s.index(s.id("src"), at()), s.u8(45)))))), s.block(
								s.decl("lookahead", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), at())),
								s.expr(s.cond(s.and(s.lt(s.id("lookahead"), srcLen()), s.eq(s.index(s.id("src"), s.id("lookahead")), s.u8(93))),
									s.block(s.assign("status", s.cond(s.eq(s.id("index"), s.u32(0)), s.u32(8), s.u32(2))), s.assign("fault_at", s.id("lookahead"))),
									s.block(s.assign("at", s.id("lookahead")))))), nil)),
							s.expr(s.cond(s.eq(status(), s.u32(0)), elementDecode, nil)),
							s.expr(s.cond(s.eq(status(), s.u32(0)), s.block(afterElement...), nil))),
						s.assign(seen, s.eq(status(), s.u32(0)))))))
		}
		dispatch = s.cond(s.eq(s.id("field_index"), s.u32(int64(i+1))),
			s.block(s.expr(s.cond(s.id(seen), setStatus(6, keyStart()), decode))),
			dispatch)
	}

	// After a value: a comma continues, a closing brace ends, anything else
	// (the end of the input included) is InvalidSyntax at that byte — one
	// byte read under its own guard, no token record.
	termIs := func(b int64) ast.Expression {
		return s.and(s.ne(s.infix(s.id("term"), "&", s.u32(1)), s.u32(0)), s.eq(s.infix(s.id("term"), ">>", s.u32(1)), s.u32(b)))
	}
	afterValueSkip := s.block(
		s.decl("separator_at", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), at())),
		s.expr(s.cond(s.lt(s.id("separator_at"), srcLen()),
			s.block(
				s.decl("unit", s.id("u8"), s.index(s.id("src"), s.id("separator_at"))),
				s.expr(s.cond(s.eq(s.id("unit"), s.u8(44)), s.block(s.assign("at", s.add(s.id("separator_at"), s.u32(1)))),
					s.cond(s.eq(s.id("unit"), s.u8(125)), s.block(s.assign("done", s.boolean(true)), s.assign("at", s.add(s.id("separator_at"), s.u32(1)))),
						setStatus(2, s.id("separator_at")))))),
			setStatus(2, s.id("separator_at")))))
	// The separator a scalar's scanner already saw needs no skip and no load.
	afterValue := []ast.Statement{
		s.expr(s.cond(termIs(44), s.block(s.assign("at", s.add(at(), s.u32(1)))),
			s.cond(termIs(125), s.block(s.assign("done", s.boolean(true)), s.assign("at", s.add(at(), s.u32(1)))),
				afterValueSkip))),
	}

	inner = append(inner, s.loop(s.and(s.not(s.id("done")), s.eq(status(), s.u32(0))),
		s.assign("term", s.u32(0)),
		s.assign("at", s.callOfMember("json_skip_space", s.id("src"), at())),
		s.decl("key", s.id("JsonToken"), nil),
		s.decl("field_index", s.id("u32"), s.intLit(0)),
		s.expr(detect),
		s.expr(s.cond(s.ne(s.field(s.id("key"), "kind"), s.u32(6)), setStatus(2, keyStart()), s.block(
			s.decl("colon_at", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), s.field(s.id("key"), "end"))),
			s.decl("colon", s.id("JsonToken"), s.record("JsonToken", s.set("kind", s.u32(4)), s.set("start", s.id("colon_at")), s.set("end", s.id("colon_at")))),
			// Spelled as the negation of the positive guard, so the colon
			// byte's read is proven under it.
			s.expr(s.cond(s.not(s.and(s.lt(s.id("colon_at"), srcLen()), s.eq(s.index(s.id("src"), s.id("colon_at")), s.u8(58)))), setStatus(2, s.id("colon_at")), s.block(
				s.store(s.field(s.id("colon"), "end"), s.add(s.id("colon_at"), s.u32(1))),
				s.expr(dispatch))))))),
		s.expr(s.cond(s.eq(status(), s.u32(0)), s.block(afterValue...), nil))))

	required := []ast.Expression{s.boolean(true)}
	for i := range fields {
		required = append(required, s.id(fmt.Sprintf("seen%d", i)))
	}
	var completed ast.Expression = decodedItem(s, typ, s.id("value"), at())
	if views {
		var build []ast.Statement
		var inits []recordInit
		for i, field := range fields {
			if field.view {
				build = append(build, s.decl(local(i), s.view(s.id("u8")),
					s.callOfBuiltin("subslice", s.id("src"), s.id(local(i)+"_start"), s.id(local(i)+"_len"))))
			}
			inits = append(inits, s.set(field.name, s.id(local(i))))
		}
		build = append(build,
			s.decl("value", s.id(typ), s.record(typ, inits...)),
			s.decl("item", s.id(decodedName), s.record(decodedName, s.set("value", s.id("value")), s.set("next", at()))),
			s.expr(s.variant("Ok", s.id("item"))))
		completed = s.block(build...)
	}
	inner = append(inner, s.expr(s.cond(s.ne(status(), s.u32(0)),
		s.block(s.expr(faultCode(s, status(), s.id("fault_at")))),
		s.cond(s.not(s.and(required...)), errBlock(s, "MissingField", at()), completed))))

	// The opening brace is one byte after whitespace; anything else is
	// classified by the tokenizer only to pick the error.
	return []ast.Statement{
		s.decl("open_at", s.id("u32"), s.callOfMember("json_skip_space", s.id("src"), s.id("offset"))),
		s.expr(s.cond(s.and(s.lt(s.id("open_at"), srcLen()), s.eq(s.index(s.id("src"), s.id("open_at")), s.u8(123))),
			s.block(append([]ast.Statement{s.decl("opening", s.id("JsonToken"), tokenAt(s, 2, func() ast.Expression { return s.id("open_at") }, 1))}, inner...)...),
			s.block(
				s.decl("opening", s.id("JsonToken"), s.callOfMember("json_token", s.id("src"), s.id("open_at"))),
				s.expr(s.cond(s.le(s.field(s.id("opening"), "kind"), s.u32(1)), errBlock(s, "InvalidSyntax", s.id("open_at")), errBlock(s, "TypeMismatch", s.id("open_at"))))))),
	}
}
