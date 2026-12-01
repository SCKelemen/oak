package codegen_test

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
)

// reservedNamesProgram uses the features that make the backend emit its
// pay-for-use helpers, so the unit the test reads holds as much of the
// runtime as one program can ask for. Every name it declares itself
// carries zq or Zq, which is how the test tells the program's names from
// the backend's. `//@declarations` and `//@calls` are where the test adds
// the declarations under test and the calls that run them.
const reservedNamesProgram = `
Overflow: type = | Overflow

Result[T, E]: type = Ok: T | Err: E

Option[T]: type = Some: T | None

ZqColor: type = ZqRed | ZqGreen

ZqSlot: type = ZqFull: u32 | ZqEmpty

ZqSmall: type = u8 where value < u8(40)

ZqPoint: type = struct {
  zq_x: i32
  zq_y: i32
}

ZqPair: type = struct {
  zq_first: ZqPoint
  zq_mark: u8
}

ZqCell: type = struct { zq_v: u32 }

ZqRing[T, N: u32]: type = struct {
  zq_buffer: [N]T
  zq_head: u32
  zq_count: u32
}

zq_events: ZqRing[u8, 8]
zq_limit: u32 = 40
zq_calls: u32 = 0

zq_norm: (zq_a: f32, zq_b: f32): f32 {
  sqrt(zq_a * zq_a + zq_b * zq_b)
}

zq_fill: (zq_s: [*]u8): u32 {
  zq_n: u32 = len(zq_s)
  zq_i: u32 = 0
  while zq_i < zq_n {
    zq_s[zq_i] = u8(7)
    zq_i = zq_i + 1
  }
  u32(zq_s[0]) + u32(zq_s[3])
}

zq_sum: (zq_v: []u8): u32 {
  zq_total: u32 = 0
  zq_i: u32 = 0
  while zq_i < len(zq_v) {
    zq_total = zq_total + u32(zq_v[zq_i])
    zq_i = zq_i + 1
  }
  zq_total
}

zq_first_even: (zq_a: u32, zq_b: u32): Option[u32] {
  zq_a % u32(2) == u32(0) ? { .Some(zq_a) } | {
    zq_b % u32(2) == u32(0) ? { .Some(zq_b) } | { .None }
  }
}

zq_shift: (zq_p: ZqPoint, zq_dx: i32): ZqPoint = ZqPoint { zq_x: zq_p.zq_x + zq_dx, zq_y: zq_p.zq_y }

zq_fact: (zq_n, zq_acc: i32): i32 = zq_n ?
  | 0 -> zq_acc
  | _ -> zq_fact(zq_n - 1, zq_acc * zq_n)

zq_ping: (zq_n: i32): i32 {
  zq_n > 100 ? { zq_n } | { zq_pong(zq_n + 1) }
}

zq_pong: (zq_n: i32): i32 {
  zq_n > 100 ? { zq_n } | { zq_ping(zq_n * 2) }
}

zq_pick[T]: (zq_a: T, zq_b: T): T = zq_a

zq_tally: (zq_base: i32, zq_rest: ...i32): i32 {
  zq_base + i32_bits_u32(len(zq_rest))
}

zq_push: (zq_v: u8): () {
  zq_events.zq_buffer[(zq_events.zq_head + zq_events.zq_count) % u32(8)] = zq_v
  zq_events.zq_count = zq_events.zq_count + 1
}

zq_paint: (zq_c: ZqColor): u32 = zq_c == .ZqRed ? u32(1) | u32(2)

zq_features: (): u32 {
  zq_bytes: [4]u8 = [7, 0, 9, 1]
  zq_view: []u8 = view(&zq_bytes)
  zq_rest: []u8 = subslice(zq_view, u32(1), u32(3))
  zq_low: []u8 = zq_bytes[0:2]
  assert(zq_sum(zq_view) == u32(17))
  assert(zq_sum(zq_rest) == u32(10))
  assert(zq_sum(zq_low) == u32(7))
  zq_data: [4]u8
  assert(zq_fill(span(&zq_data)) == u32(14))
  assert(zq_data[1] == u8(7))
  zq_wiped: [2]u8 = [5, 6]
  volatile_zero(span(&zq_wiped))
  assert(zq_wiped[1] == u8(0))
  zq_text: string = "oak"
  assert(zq_text == "oak")
  assert(len(str_bytes(zq_text)) == u32(3))
  assert(is_valid_utf8(str_bytes(zq_text)))
  zq_slot: ZqSlot = .ZqFull(u32(5))
  zq_held: u32 = zq_slot ?
    | .ZqFull(zq_w) => zq_w
    | .ZqEmpty => u32(0)
  assert(zq_held == u32(5))
  assert(zq_paint(.ZqGreen) == u32(2))
  zq_p: ZqPoint = ZqPoint { zq_x: 11, zq_y: 31 }
  zq_pair: ZqPair = ZqPair { zq_first: zq_shift(zq_p, 9), zq_mark: u8(3) }
  assert(zq_pair.zq_first.zq_x == 20)
  assert(zq_pair.zq_first == ZqPoint { zq_x: 20, zq_y: 31 })
  assert(size_of[ZqPoint]() == u32(8))
  assert(offset_of[ZqPoint](zq_y) == u32(4))
  zq_found: Option[u32] = zq_first_even(u32(3), u32(8))
  zq_even: u32 = zq_found ?
    | .Some(zq_w) => zq_w
    | .None => u32(0)
  assert(zq_even == u32(8))
  zq_narrow: i32 = u8_checked_u32(u32(300)) ?
    | .Ok(zq_w) => i32(zq_w)
    | .Err(zq_e) => 0 - 1
  assert(zq_narrow == 0 - 1)
  assert(u8_trunc_u32(u32(258)) == u8(2))
  assert(u8_saturating_u32(u32(300)) == u8(255))
  assert(u32_saturating_add(u32(4294967295), u32(9)) == u32(4294967295))
  assert(u32_trapping_add(u32(2), u32(3)) == u32(5))
  assert_eq(u32(1) << u32(4), u32(16))
  assert_ne(u64(9) >> u64(1), u64(9))
  assert(zq_norm(3.0, 4.0) == 5.0)
  assert(u32_bits_f32(zq_norm(3.0, 4.0)) == u32(1084227584))
  assert(zq_fact(5, 1) == 120)
  assert(zq_ping(1) > 100)
  assert(zq_pick[u8](u8(4), u8(9)) == u8(4))
  assert(zq_tally(1, 2, 3) == 3)
  zq_push(u8(7))
  assert(zq_events.zq_buffer[zq_events.zq_head] == u8(7))
  assert(forall (zq_q: u8) { zq_q & u8(0) == u8(0) })
  zq_small: ZqSmall = ZqSmall(u8(3))
  assert(u8(zq_small) == u8(3))
  zq_calls = zq_calls + 1
  zq_limit + zq_calls
}

main: (): i32 {
  assert(zq_features() == u32(41))
  //@calls
  42
}

//@declarations
`

// helperPrograms make the backend emit the helpers the feature program
// above leaves out, because they need a header that is not ISO C or a
// target the test host may not be: the vector and arm64 libraries, the
// atomic cells, and the host boundary's shims; and the container names of
// an element that gave way to another. They are only emitted, not built:
// TestEmitterNamesAreReserved reads the helper names off the C text.
var helperPrograms = map[string]string{
	"simd": `
zq_contains16: (zq_v: []u8, zq_needle: u8): Bool {
  zq_chunk: simd.U8x16 = simd.load_u8x16(zq_v, u32(0))
  zq_hits: simd.U8x16 = simd.eq_u8x16(zq_chunk, simd.splat_u8x16(zq_needle))
  simd.any_u8x16(zq_hits)
}

zq_fill16: (zq_s: [*]u8): () {
  simd.store_u8x16(zq_s, u32(0), simd.splat_u8x16(u8(66)))
}

main: (): i32 {
  zq_out: [16]u8
  zq_fill16(span(&zq_out))
  assert(arm64.uaddlv_u8x16(simd.splat_u8x16(u8(1))) == u32(16))
  assert(arm64.clz32(u32(0)) == u32(32))
  assert(arm64.rev32(arm64.rev32(u32(287454020))) == u32(287454020))
  assert(arm64.rbit64(arm64.rbit64(u64(9))) == u64(9))
  assert(zq_contains16(view(&zq_out), u8(66)))
  i32(zq_out[0]) - 24
}
`,
	"atomics": `
zq_counter: Atomic[u64]

zq_ordered: (): u64 {
  atomic_store_release(zq_counter, u64(1))
  atomic_fence_acq_rel()
  atomic_fetch_add_seq_cst(zq_counter, u64(1))
}

zq_bump: (): u64 = atomic_fetch_add_relaxed(zq_counter, u64(1))

zq_read: (): u64 = atomic_load_acquire(zq_counter)

main: (): i32 {
  zq_before: u64 = zq_ordered()
  zq_again: u64 = zq_bump()
  zq_before + zq_again + zq_read() == u64(6) ? 42 | 1
}
`,
	"host": `
zq_putchar: (zq_ch: c.Int): c.Int = c.extern("putchar")
zq_write: (zq_fd: c.Int64, zq_data: c.Ptr, zq_count: c.Size): c.Int64 = c.extern("oak_host_write_call")
zq_args: (): c.Int32 = c.extern("oak_host_arg_count")

zq_emit: (zq_bytes: []u8): () {
  _ = zq_write(c.Int64(i64(1)), c.span_of(zq_bytes))
}

main: (): i32 {
  zq_text: []u8 = str_bytes("OK\n")
  zq_emit(zq_text)
  _ = zq_putchar(c.Int(10))
  41 + i32(zq_args())
}
`,
	// Two elements with one mangled spelling: the containers of c.Bool are
	// named behind a 0 (oak_arr_0Bool_2, oak_view_index_0Bool). The slice
	// of an owned array and the field of a record in a view have helpers
	// of their own (oak_arr_slice_Bool, oak_view_at_oak_ZqItem).
	"containers": `
ZqItem: type = struct { zq_k: u32 }

zq_same: (zq_v: []ZqItem): []ZqItem = zq_v

main: (): i32 {
  zq_flags: [2]Bool
  zq_raw: [2]c.Bool
  zq_flags[1] = true
  zq_seen: u32 = 0
  {
    zq_a: []Bool = view(&zq_flags)
    zq_seen = zq_a[1] ? u32(1) | u32(0)
    zq_part: []Bool = zq_flags[u32(1):u32(2)]
    zq_seen = zq_seen + len(zq_part) - u32(1)
  }
  zq_got: u32 = 0
  {
    zq_b: []c.Bool = view(&zq_raw)
    zq_got = len(zq_b)
  }
  zq_items: [2]ZqItem
  zq_items[1].zq_k = u32(3)
  {
    zq_w: []ZqItem = view(&zq_items)
    zq_got = zq_got + zq_same(zq_w)[1].zq_k - u32(3)
  }
  i32_bits_u32(zq_got * u32(20) + zq_seen + u32(1))
}
`,
}

// c99Keywords and c11Keywords are the keywords of ISO C99 6.4.1 and the
// ones C11 added, written out here rather than read from the backend's
// table, so the test does not take the implementation's word for them.
var c99Keywords = strings.Fields(`
	auto break case char const continue default do double else enum extern
	float for goto if inline int long register restrict return short signed
	sizeof static struct switch typedef union unsigned void volatile while
	_Bool _Complex _Imaginary`)

var c11Keywords = strings.Fields(`
	_Alignas _Alignof _Atomic _Generic _Noreturn _Static_assert _Thread_local`)

// reviewNames are the names the review reported (compiler-pipeline F4,
// c-backend finding 11), by the position they failed in. The test requires
// each to survive into the program that is built: a front-end rejection
// would otherwise drop it from the test without a word.
var reviewNames = map[string][]string{
	"local":     {"int", "register", "double", "errno", "stdout", "NULL", "EOF", "INT8_MIN", "auto", "short", "u8", "string", "size_t"},
	"global":    {"printf", "remove", "stdout", "stderr", "NULL", "EOF", "INT8_MIN", "int", "size_t", "uint8_t", "FILE", "u8", "i32", "f32", "u128", "string", "Bool", "Comparison", "errno", "exp", "typeof", "asm", "OAK_INLINE", "str_lit_0", "core_slice"},
	"shadowed":  {"printf", "remove", "exp", "time", "int", "stdout", "errno"},
	"binder":    {"int", "register", "errno", "stdout", "u8", "size_t"},
	"parameter": {"int", "register", "double", "errno", "stdout", "NULL", "default", "signed", "volatile", "u32", "Bool"},
	"function":  {"add_u8", "add_u32", "neg_u8", "div_i32", "shl_u8", "assert_eq_u32", "lv_idx", "cstr_len", "eq_string", "pun_i32", "view_index_u8", "index", "store", "report", "view_u8", "Bool_True", "register"},
	"field":     {"int", "register", "short", "double", "default", "NULL", "EOF", "errno", "stdout", "u8", "string"},
	"type":      {"view_u8", "Comparison", "add_u8", "store", "index", "report", "register", "double"},
	"variant":   {"NULL", "EOF", "FILE", "INT8_MIN", "OAK_INLINE"},
	"generic":   {"add", "add_u8", "store", "index", "report", "register", "view_u8"},
	"instance":  {"add", "sub", "mul", "div", "rem", "neg", "shl", "shr", "pun", "view_index", "span_store"},
}

// programNames are the names the feature program declares without the zq
// mark, because the backend looks for them by name (Result, Overflow) or
// the language does (main). Declaring one again is a duplicate declaration,
// which is a different defect from the one under test.
var programNames = map[string]bool{
	"Overflow": true, "Result": true, "Option": true, "Ok": true, "Err": true, "Some": true, "None": true, "main": true,
}

// instanceArguments are the integer types an instance position
// instantiates a generic at.
var instanceArguments = []string{"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"}

// TestReservedNamesBuildAndRun is the acceptance test of compiler-pipeline
// F4 (docs/notes/v1-review-2026-11/compiler-pipeline.md): a program that
// declares every C keyword, every identifier the emitted C defines or uses,
// and every runtime helper name builds and runs, with the names declared
// as locals, top-level bindings, binders (alone and hiding a top-level
// binding of the same name), parameters, functions, record fields, types,
// variants and generic functions, and as generic functions whose instances
// are spelled like a helper. One program is built per position, since Oak
// has one namespace and a local or a parameter may not hide a declaration.
//
// The names are read from the C the backend writes for the feature program
// above, so a helper added to the emitter joins the test by being emitted.
// A name the Oak front end refuses in a position (an Oak keyword, a builtin
// type as a type, a function that would replace an intrinsic the feature
// program calls) is left out of that position: the defect is a program the
// front end accepts and the C compiler does not.
func TestReservedNamesBuildAndRun(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	baseC, err := compiler.New().WithSource("reserved_names.oak", reservedNamesProgram).EmitC().Get()
	if err != nil {
		t.Fatalf("the feature program does not compile: %v", err)
	}
	if status := buildAndRunC(t, cc, dir, "features", baseC); status != 42 {
		t.Fatalf("the feature program exits %d, want 42", status)
	}

	// helpers are the names the backend defines under oak_, without the
	// prefix: the ones the emitted C spells out, and the backend's own list,
	// which also has the names the prelude builds by token pasting
	// (OAK_ARITH_U(u8) defines oak_add_u8 without spelling it).
	helpers := map[string]bool{}
	for _, token := range cIdentifiers(baseC) {
		if name, prefixed := strings.CutPrefix(token, "oak_"); prefixed {
			helpers[name] = true
		}
	}
	for _, name := range codegen.ReservedNameSamples() {
		helpers[name] = true
	}
	candidates := candidateNames(baseC, helpers)
	if len(candidates) < 400 {
		t.Fatalf("only %d candidate names were read from the emitted C; the reading is broken", len(candidates))
	}

	for _, position := range namePositions {
		position := position
		t.Run(position.name, func(t *testing.T) {
			candidates := candidates
			if position.name == "instance" {
				candidates = instanceStems(helpers)
			}
			if position.admits != nil {
				var admitted []string
				for _, name := range candidates {
					if position.admits(name) {
						admitted = append(admitted, name)
					}
				}
				candidates = admitted
			}
			accepted := frontEndAccepts(t, position, candidates, helpers)
			present := map[string]bool{}
			for _, name := range accepted {
				present[name] = true
			}
			for _, name := range reviewNames[position.name] {
				if !present[name] {
					t.Errorf("%s named %q was left out: the front end refused it", position.name, name)
				}
			}
			if len(accepted) < len(candidates)/2 {
				t.Errorf("only %d of %d names were accepted as %s", len(accepted), len(candidates), position.name)
			}
			source, _ := namesProgram(position, accepted, helpers)
			generated, err := compiler.New().WithSource("reserved_names.oak", source).EmitC().Get()
			if err != nil {
				t.Fatalf("Oak compilation of %d names as %s: %v", len(accepted), position.name, err)
			}
			if strings.Contains(generated, "OAK_UNSUPPORTED") {
				t.Fatalf("unsupported C lowering in the %s program", position.name)
			}
			if status := buildAndRunC(t, cc, dir, position.name, generated); status != 42 {
				t.Fatalf("%d names as %s: the program exits %d, want 42; the names that give a wrong result: %q",
					len(accepted), position.name, status, wrongAtRunTime(t, cc, dir, position, accepted, helpers))
			}
			t.Logf("%s: %d of %d names built and ran", position.name, len(accepted), len(candidates))
		})
	}
}

// TestEmitterNamesAreReserved holds the symbol mapping against the C the
// backend writes: every name the emitter spells under oak_ that is not a
// declaration of the program must be one a program's function or type of
// that name is moved away from. A helper the tables of identifiers.go do
// not know fails here by being emitted, on any host, without a C compiler.
func TestEmitterNamesAreReserved(t *testing.T) {
	programs := map[string]string{"features": strings.NewReplacer("//@declarations", "", "//@calls", "").Replace(reservedNamesProgram)}
	for name, source := range helperPrograms {
		programs[name] = source
	}
	spelled := regexp.MustCompile(`\boak_[A-Za-z0-9_]+`)
	for name, source := range programs {
		t.Run(name, func(t *testing.T) {
			generated, err := compiler.New().WithSource(name+".oak", source).EmitC().Get()
			if err != nil {
				t.Fatalf("Oak compilation: %v", err)
			}
			helpers := 0
			seen := map[string]bool{}
			for _, at := range spelled.FindAllStringIndex(generated, -1) {
				symbol := generated[at[0]:at[1]]
				helper := strings.TrimPrefix(symbol, "oak_")
				if seen[helper] {
					continue
				}
				seen[helper] = true
				switch {
				case strings.HasPrefix(generated[at[1]:], "##"):
					continue // oak_add_##T: half of a name a macro pastes together
				case strings.Contains(helper, "__") || strings.HasPrefix(strings.ToLower(helper), "zq"):
					continue // a compiler name, or one of the program's own
				case helper[0] >= '0' && helper[0] <= '9':
					continue // a lifted literal, a method, an escaped spelling
				case helper == "main" || ownedByProgram(helper):
					continue
				}
				helpers++
				if got := codegen.CFunctionName("main", helper); got == symbol {
					t.Errorf("the generated C defines or uses %s, and a function named %s would be emitted as %s too", symbol, helper, got)
				}
			}
			if helpers < 20 {
				t.Fatalf("only %d helper names were read from the generated C; the reading is broken", helpers)
			}
		})
	}
}

// ownedByProgram reports a name the generated C derives from one of the
// feature program's unmarked declarations: Overflow and its constructor,
// an instantiation of Result or Option and its tags.
func ownedByProgram(helper string) bool {
	for name := range programNames {
		if helper == name || strings.HasPrefix(helper, name+"_") {
			return true
		}
	}
	return false
}

// candidateNames is every name the test declares: the C keywords, every
// identifier of the emitted C that is not the feature program's own, the
// helper names without their oak_ prefix (the spelling a user function or
// type takes), the backend's own tables, and the names the review reported.
func candidateNames(emitted string, helpers map[string]bool) []string {
	seen := map[string]bool{}
	add := func(name string) {
		if name == "" || strings.Contains(name, "__") || strings.Contains(strings.ToLower(name), "zq") || programNames[name] {
			// `__` is not an Oak identifier (docs/spec/83-modules.md
			// section 7); zq marks the feature program's own names.
			return
		}
		if name[0] >= '0' && name[0] <= '9' {
			// What follows oak_ in oak_0index or oak_0lit_3 is no
			// identifier: the digit is there so that no program can
			// spell the name.
			return
		}
		seen[name] = true
	}
	for _, name := range c99Keywords {
		add(name)
	}
	for _, name := range c11Keywords {
		add(name)
	}
	for _, name := range codegen.ReservedNameSamples() {
		add(name)
	}
	for _, token := range cIdentifiers(emitted) {
		add(token)
		if name, prefixed := strings.CutPrefix(token, "oak_"); prefixed {
			add(name)
		}
	}
	for _, stem := range instanceStems(helpers) {
		add(stem)
	}
	for _, reported := range reviewNames {
		for _, name := range reported {
			add(name)
		}
	}
	names := make([]string, 0, len(seen))
	for name := range seen {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// instanceStems are the generic names whose instance at an integer type
// is spelled like a helper of the emitted C: `add`, since add[u8] is
// add_u8 and the prelude defines oak_add_u8.
func instanceStems(helpers map[string]bool) []string {
	seen := map[string]bool{}
	for helper := range helpers {
		for _, argument := range instanceArguments {
			stem, isInstance := strings.CutSuffix(helper, "_"+argument)
			if isInstance && stem != "" && !strings.Contains(stem, "__") && !strings.Contains(strings.ToLower(stem), "zq") && !programNames[stem] {
				seen[stem] = true
			}
		}
	}
	stems := make([]string, 0, len(seen))
	for stem := range seen {
		stems = append(stems, stem)
	}
	sort.Strings(stems)
	return stems
}

// cIdentifiers lists the identifiers of C source text: comments, string
// and character literals and numbers are skipped.
func cIdentifiers(source string) []string {
	seen := map[string]bool{}
	identStart := func(c byte) bool { return c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') }
	identPart := func(c byte) bool { return identStart(c) || (c >= '0' && c <= '9') }
	for i := 0; i < len(source); {
		c := source[i]
		switch {
		case strings.HasPrefix(source[i:], "/*"):
			end := strings.Index(source[i+2:], "*/")
			if end < 0 {
				i = len(source)
			} else {
				i += end + 4
			}
		case strings.HasPrefix(source[i:], "//"):
			end := strings.IndexByte(source[i:], '\n')
			if end < 0 {
				i = len(source)
			} else {
				i += end
			}
		case c == '"' || c == '\'':
			i++
			for i < len(source) && source[i] != c {
				if source[i] == '\\' {
					i++
				}
				i++
			}
			i++
		case c >= '0' && c <= '9':
			for i < len(source) && (identPart(source[i]) || source[i] == '.') {
				i++
			}
		case identStart(c):
			start := i
			for i < len(source) && identPart(source[i]) {
				i++
			}
			seen[source[start:i]] = true
		default:
			i++
		}
	}
	tokens := make([]string, 0, len(seen))
	for token := range seen {
		tokens = append(tokens, token)
	}
	sort.Strings(tokens)
	return tokens
}

// namePosition is one way a program declares a name. declare gives the
// top-level lines for a name and use the lines of the checking function's
// body; value is what the lines add to zq_total when they run. The lines
// spell their numbers as bare literals: a declaration named like a
// conversion (`u32`) must not change what the test's own lines mean.
type namePosition struct {
	name    string
	declare func(name string, n int, helpers map[string]bool) []string
	use     func(name string, n int, helpers map[string]bool) []string
	value   func(n int) int
	// admits, when set, says which names the position's syntax can hold at
	// all, so the others are not offered to the front end one by one.
	admits func(name string) bool
}

var namePositions = []namePosition{
	{
		name: "local",
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{
				fmt.Sprintf("  %s: u32 = %d", name, n),
				fmt.Sprintf("  zq_total = zq_total + %s", name),
			}
		},
		value: func(n int) int { return n },
	},
	{
		// A top-level binding is a file-scope C variable, where it also
		// meets every declaration of the headers the unit includes.
		name: "global",
		declare: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("%s: u32 = %d", name, n)}
		},
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{
				fmt.Sprintf("  %s = %s + 1", name, name),
				fmt.Sprintf("  zq_total = zq_total + %s", name),
			}
		},
		value: func(n int) int { return n + 1 },
	},
	{
		// A payload binder, a quantifier binder and the binder of a
		// catch-all arm may be spelled like a top-level binding of their
		// package and hide it: the binding is read before them, inside
		// them the binder is, and after them the binding again.
		name: "shadowed",
		declare: func(name string, n int, _ map[string]bool) []string {
			return []string{
				fmt.Sprintf("%s: u32 = %d", name, n),
				fmt.Sprintf("zq_h%d: (zq_s: ZqSlot): u32 {", n),
				fmt.Sprintf("  zq_base: u32 = %s", name),
				fmt.Sprintf("  assert(forall (%s: Bool) { %s || !%s })", name, name, name),
				"  zq_s ?",
				fmt.Sprintf("    | .ZqFull(%s) => %s + zq_base", name, name),
				"    | .ZqEmpty => zq_base",
				"}",
				fmt.Sprintf("zq_k%d: (zq_x: u32): u32 {", n),
				"  zq_x ?",
				fmt.Sprintf("    | 0 => %s", name),
				fmt.Sprintf("    | %s => %s + 1", name, name),
				"}",
			}
		},
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("  zq_total = zq_total + zq_h%d(.ZqFull(1)) + %s + zq_k%d(0) + zq_k%d(5)", n, name, n, n)}
		},
		// (1 + n) + n + n + (5 + 1)
		value: func(n int) int { return 3*n + 7 },
	},
	{
		// The binder of a match arm and of a quantifier.
		name: "binder",
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{
				fmt.Sprintf("  zq_s%d: ZqSlot = .ZqFull(%d)", n, n),
				fmt.Sprintf("  zq_b%d: u32 = zq_s%d ?", n, n),
				fmt.Sprintf("    | .ZqFull(%s) => %s", name, name),
				"    | .ZqEmpty => 0",
				fmt.Sprintf("  assert(forall (%s: Bool) { %s || !%s })", name, name, name),
				fmt.Sprintf("  zq_total = zq_total + zq_b%d", n),
			}
		},
		value: func(n int) int { return n },
	},
	{
		name: "parameter",
		declare: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("zq_p%d: (%s: u32, zq_scale: u32): u32 { %s * zq_scale + zq_scale }", n, name, name)}
		},
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("  zq_total = zq_total + zq_p%d(%d, 1)", n, n)}
		},
		value: func(n int) int { return n + 1 },
	},
	{
		name: "function",
		declare: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("%s: (zq_x: u32, zq_scale: u32): u32 { zq_x * zq_scale + %d }", name, n)}
		},
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("  zq_total = zq_total + %s(1, 1)", name)}
		},
		value: func(n int) int { return n + 1 },
	},
	{
		name: "field",
		declare: func(name string, n int, _ map[string]bool) []string {
			return []string{
				fmt.Sprintf("ZqRecord%d: type = struct {", n),
				fmt.Sprintf("  %s: u32", name),
				"  zq_other: u32",
				"}",
			}
		},
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{
				fmt.Sprintf("  zq_r%d: ZqRecord%d", n, n),
				fmt.Sprintf("  zq_r%d.%s = %d", n, name, n),
				fmt.Sprintf("  zq_l%d: ZqRecord%d = ZqRecord%d { %s: %d, zq_other: 0 }", n, n, n, name, n),
				fmt.Sprintf("  assert(zq_r%d == zq_l%d)", n, n),
				fmt.Sprintf("  assert(offset_of[ZqRecord%d](%s) == 0)", n, name),
				fmt.Sprintf("  zq_total = zq_total + zq_l%d.%s", n, name),
			}
		},
		value: func(n int) int { return n },
	},
	{
		// Half the names are records and half sum types, which also define
		// a tag enumeration, a constructor and a tag per variant under the
		// name. The choice depends on the name alone, so a name is declared
		// the same way whichever other names stand beside it. Each type is
		// asked its size, which Oak answers and the generated C asserts
		// under a typedef named after the type
		// (oak_layout_models_disagree_size_of_<name>).
		name: "type",
		declare: func(name string, n int, _ map[string]bool) []string {
			if len(name)%2 == 0 {
				return []string{fmt.Sprintf("%s: type = struct { zq_v: u32 }", name)}
			}
			return []string{fmt.Sprintf("%s: type = ZqSome%d: u32 | ZqNone%d", name, n, n)}
		},
		use: func(name string, n int, _ map[string]bool) []string {
			if len(name)%2 == 0 {
				return []string{
					fmt.Sprintf("  zq_t%d: %s", n, name),
					fmt.Sprintf("  zq_t%d.zq_v = %d", n, n),
					fmt.Sprintf("  assert(size_of[%s]() == 4)", name),
					fmt.Sprintf("  zq_total = zq_total + zq_t%d.zq_v", n),
				}
			}
			return []string{
				fmt.Sprintf("  zq_t%d: %s = .ZqSome%d(%d)", n, name, n, n),
				fmt.Sprintf("  zq_m%d: u32 = zq_t%d ?", n, n),
				fmt.Sprintf("    | .ZqSome%d(zq_w) => zq_w", n),
				fmt.Sprintf("    | .ZqNone%d => 0", n),
				fmt.Sprintf("  assert(size_of[%s]() == 8)", name),
				fmt.Sprintf("  zq_total = zq_total + zq_m%d", n),
			}
		},
		value: func(n int) int { return n },
	},
	{
		// A variant names a constructor, a tag and the member of the
		// payload union. Only a name that starts with a capital or an
		// underscore is one: `.red(x)` is a field accessor. The payload
		// member is read by a binder and by a literal pattern, which wrote
		// the variant's name where the member is declared under its C
		// spelling: `.NULL(7)` read `.payload.NULL`.
		name:   "variant",
		admits: func(name string) bool { return name[0] == '_' || (name[0] >= 'A' && name[0] <= 'Z') },
		declare: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("ZqChoice%d: type = %s: u32 | ZqOther%d", n, name, n)}
		},
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{
				fmt.Sprintf("  zq_c%d: ZqChoice%d = .%s(%d)", n, n, name, n),
				fmt.Sprintf("  assert(zq_c%d == zq_c%d)", n, n),
				fmt.Sprintf("  zq_m%d: u32 = zq_c%d ?", n, n),
				fmt.Sprintf("    | .%s(zq_w) => zq_w", name),
				fmt.Sprintf("    | .ZqOther%d => 0", n),
				fmt.Sprintf("  zq_l%d: u32 = zq_c%d ?", n, n),
				fmt.Sprintf("    | .%s(%d) => 1", name, n),
				fmt.Sprintf("    | .%s(zq_w) => 0", name),
				fmt.Sprintf("    | .ZqOther%d => 0", n),
				fmt.Sprintf("  assert(zq_l%d == 1)", n),
				fmt.Sprintf("  zq_total = zq_total + zq_m%d", n),
			}
		},
		value: func(n int) int { return n },
	},
	{
		// A generic function named by the candidate, instantiated at a type
		// of the feature program so that the instance's name is new. Five
		// parameters: a generic named like a builtin the feature program
		// calls (`assert_eq`) must not fit that call and quietly replace it.
		name: "generic",
		declare: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("%s[T]: (zq_x: T, zq_a: T, zq_b: T, zq_c: T, zq_d: T): T { zq_x }", name)}
		},
		use: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("  zq_total = zq_total + %s[ZqCell](ZqCell { zq_v: %d }, zq_none, zq_none, zq_none, zq_none).zq_v", name, n)}
		},
		value: func(n int) int { return n },
	},
	{
		// The review's reproduction: an instance is named
		// <generic>_<argument>, so `add[u8]` is add_u8 and met the prelude's
		// oak_add_u8. Each stem is instantiated at every integer type whose
		// instance is spelled like a helper.
		name: "instance",
		declare: func(name string, n int, _ map[string]bool) []string {
			return []string{fmt.Sprintf("%s[T]: (zq_x: T, zq_a: T, zq_b: T, zq_c: T, zq_d: T): T { zq_x }", name)}
		},
		use: func(name string, n int, helpers map[string]bool) []string {
			var lines []string
			for _, argument := range instanceArguments {
				if helpers[name+"_"+argument] {
					lines = append(lines, fmt.Sprintf("  assert(%s[%s](1, 0, 0, 0, 0) == 1)", name, argument))
				}
			}
			return append(lines, fmt.Sprintf("  zq_total = zq_total + %d", n))
		},
		value: func(n int) int { return n },
	},
}

// namesProgram writes the feature program with names declared in one
// position, and reports which name each line of the program belongs to.
// The uses run from main in checking functions of at most namesPerFunction
// names; main compares their sum with the sum the declarations must give.
func namesProgram(position namePosition, names []string, helpers map[string]bool) (string, map[int]string) {
	const namesPerFunction = 60
	var declarations, owners, calls []string
	emit := func(owner string, lines ...string) {
		for _, line := range lines {
			declarations = append(declarations, line)
			owners = append(owners, owner)
		}
	}
	expected := 0
	for start := 0; start < len(names); start += namesPerFunction {
		end := min(start+namesPerFunction, len(names))
		if position.declare != nil {
			for i := start; i < end; i++ {
				emit(names[i], position.declare(names[i], i+1, helpers)...)
			}
		}
		check := fmt.Sprintf("zq_check%d", start/namesPerFunction)
		emit("", fmt.Sprintf("%s: (): u32 {", check), "  zq_total: u32 = 0", "  zq_none: ZqCell")
		for i := start; i < end; i++ {
			emit(names[i], position.use(names[i], i+1, helpers)...)
			expected += position.value(i + 1)
		}
		emit("", "  zq_total", "}")
		calls = append(calls, fmt.Sprintf("  zq_sum_of_names = zq_sum_of_names + %s()", check))
	}
	body := append([]string{"  zq_sum_of_names: u32 = 0"}, calls...)
	body = append(body, fmt.Sprintf("  assert_eq(zq_sum_of_names, u32(%d))", expected))

	owner := map[int]string{}
	var out []string
	for _, line := range strings.Split(reservedNamesProgram, "\n") {
		switch strings.TrimSpace(line) {
		case "//@declarations":
			for i, declaration := range declarations {
				if owners[i] != "" {
					owner[len(out)+1] = owners[i]
				}
				out = append(out, declaration)
			}
		case "//@calls":
			out = append(out, body...)
		default:
			out = append(out, line)
		}
	}
	return strings.Join(out, "\n"), owner
}

// frontEndAccepts returns the names Oak accepts in a position, in three
// steps. The parser sees each name alone, which removes the spellings
// that are Oak syntax. Then the whole front end, up to the C text, sees
// the names in groups beside the feature program, halving a group it
// refuses until the names it refuses are alone: a function named `sqrt`
// is legal by itself and changes what the feature program's `sqrt(x)`
// means, so the diagnostic is not on its own line. Last, the accepted
// names go through together, and a name the diagnostics then point at
// (two names that only clash with each other) is dropped.
func frontEndAccepts(t *testing.T, position namePosition, candidates []string, helpers map[string]bool) []string {
	t.Helper()
	emit := func(names []string) (map[int]string, error) {
		source, owner := namesProgram(position, names, helpers)
		_, err := compiler.New().WithSource("reserved_names.oak", source).EmitC().Get()
		return owner, err
	}
	var parsed []string
	for _, name := range candidates {
		source, _ := namesProgram(position, []string{name}, helpers)
		if _, err := compiler.New().WithSource("reserved_names.oak", source).Parse().Get(); err == nil {
			parsed = append(parsed, name)
		}
	}
	var names []string
	var sift func(group []string)
	sift = func(group []string) {
		if len(group) == 0 {
			return
		}
		if _, err := emit(group); err == nil {
			names = append(names, group...)
			return
		}
		if len(group) > 1 {
			sift(group[:len(group)/2])
			sift(group[len(group)/2:])
		}
	}
	const groupSize = 64
	for start := 0; start < len(parsed); start += groupSize {
		sift(parsed[start:min(start+groupSize, len(parsed))])
	}
	for round := 0; round < 20; round++ {
		owner, err := emit(names)
		if err == nil {
			return names
		}
		var diagnostics *compiler.DiagnosticError
		if !errors.As(err, &diagnostics) {
			t.Fatalf("%s: Oak failed without diagnostics: %v", position.name, err)
		}
		refused := map[string]bool{}
		for _, d := range diagnostics.Diagnostics {
			if d == nil {
				continue
			}
			// A diagnostic's line is zero-based; owner's is one-based.
			if name, owned := owner[int(d.Range.Start.Line)+1]; owned {
				refused[name] = true
			}
		}
		if len(refused) == 0 {
			t.Fatalf("%s: Oak reports errors no declared name owns:\n%s", position.name, firstLines(err.Error(), 12))
		}
		kept := names[:0:0]
		for _, name := range names {
			if !refused[name] {
				kept = append(kept, name)
			}
		}
		names = kept
	}
	t.Fatalf("%s: Oak still refuses names after 20 rounds", position.name)
	return nil
}

// buildAndRunC compiles generated C the way `oak build` does (strict C99),
// checks that it is also valid in the GNU dialect `oak test` uses, where
// `asm` and `typeof` are keywords, and runs it.
func buildAndRunC(t *testing.T, cc, dir, name, generated string) int {
	t.Helper()
	input, binary := filepath.Join(dir, name+".c"), filepath.Join(dir, name)
	if err := os.WriteFile(input, []byte(generated), 0o600); err != nil {
		t.Fatal(err)
	}
	compile := func(args ...string) {
		ctx, cancel := context.WithTimeout(context.Background(), 10*time.Minute)
		defer cancel()
		output, err := exec.CommandContext(ctx, cc, args...).CombinedOutput()
		if err != nil {
			t.Fatalf("C compilation of %s (%s): %v\n%s", name, strings.Join(args, " "), err, firstLines(string(output), 60))
		}
	}
	compile("-std=c99", "-O0", "-w", input, "-o", binary, "-lm")
	compile("-std=gnu11", "-fsyntax-only", "-w", input)
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	output, err := exec.CommandContext(ctx, binary).CombinedOutput()
	if ctx.Err() != nil {
		t.Fatalf("%s did not finish: %v", name, ctx.Err())
	}
	var exit *exec.ExitError
	if errors.As(err, &exit) {
		if exit.ExitCode() != 42 {
			t.Logf("%s output:\n%s", name, firstLines(string(output), 20))
		}
		return exit.ExitCode()
	}
	if err != nil {
		t.Fatalf("running %s: %v", name, err)
	}
	return 0
}

// wrongAtRunTime narrows the names of a program that built and did not
// exit 42 to the ones that do so in a program of their own, halving the
// set as frontEndAccepts does. A set that fails only together is returned
// whole.
func wrongAtRunTime(t *testing.T, cc, dir string, position namePosition, names []string, helpers map[string]bool) []string {
	t.Helper()
	runs := func(group []string) bool {
		source, _ := namesProgram(position, group, helpers)
		generated, err := compiler.New().WithSource("reserved_names.oak", source).EmitC().Get()
		if err != nil {
			return false
		}
		return buildAndRunC(t, cc, dir, position.name+"_narrowed", generated) == 42
	}
	var narrow func(group []string) []string
	narrow = func(group []string) []string {
		if len(group) == 0 || runs(group) {
			return nil
		}
		if len(group) == 1 {
			return group
		}
		half := len(group) / 2
		wrong := append(narrow(group[:half]), narrow(group[half:])...)
		if len(wrong) == 0 {
			return group
		}
		return wrong
	}
	return narrow(names)
}

func firstLines(text string, n int) string {
	lines := strings.Split(text, "\n")
	if len(lines) > n {
		lines = append(lines[:n], fmt.Sprintf("... (%d more lines)", len(lines)-n))
	}
	return strings.Join(lines, "\n")
}
