package compiler

import (
	"fmt"
	"reflect"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
)

// The table of library request D83: a declaration of the program under
// the name a generator has for a binder of its text (docs/spec/83-modules.md
// section 7; compiler/own_binders.go).
//
// A base is a program that asks for generated text. The table reads the
// binders of that text from the checked tree: the parameters, locals and
// arm binders of every function a generator made for the base. Each is one
// of two things. It carries the compiler's spelling (ast.CompilerBinder),
// and then the name its generator has for it, `src` or `oak_done`, is a
// name of this table. Or the base's own text holds its name: the payload
// of a step, `data`, the element of a quantifier, a parameter the program
// wrote on the function it derives. A binder that is neither is a
// generator's that a program can meet, and the table says so before any
// row runs, so a generator that declares a binder tomorrow has its rows,
// or its refusal here, without anyone adding them.
//
// A row is a base and a way to declare: the program declares every name of
// the table at once, as a binding, a function, a type that is another
// type, a struct, a sum type or a refinement. The twin declares the same
// under names of its own. Nothing in either program reads the
// declarations, so the two are one program but for names nothing reads:
// checked alike, with one value in the interpreter, and with one emitted C
// but for the declarations' own names. Before the binders took their
// spelling a global `src` beside a codec, a function `state` beside a
// protocol and a global `oak_done` beside one were refused in text no
// reader could open ("parameter 'src' already declared in outer scope ...
// in the code the compiler generated"), and a type under a parameter's
// name gave another value in the interpreter.
//
// A second kind of row declares nothing new: it takes a declaration of the
// base that the generated text names (the type a derive is asked for, the
// record a codec reads, a type of a protocol's payload) and spells it,
// wherever the base spells it, as a name of the table. The generated text
// then names a declaration of the program that is spelled like one of its
// own binders, in a type position, before the dot of a variant, as the
// type of a record literal or as a callee, and means the declaration. A
// declaration the base cannot spell another way (a protocol, whose
// projections are named after it) has no such rows: its twin says so.
//
// A base that imports the standard library has two of the six ways and no
// comparison of its C, because the library's own text, which no generator
// wrote, is read by spelling too: a type of the program under `dst` is
// refused at a parameter `dst` of the library, and beside a binding under
// `dst` the source inliner leaves a call of the library in place and the
// binding is no longer emitted as a constant, for one value. Those are the
// import's rows (library request D94; road map decision Q74), the same
// with no generated text in the program, and
// TestALibrarysOwnTextIsReadBySpelling holds them, so
// that the day they are repaired these bases take the other ways. For
// the same reason they have none of the second kind of row: those of the
// typed commands are in
// TestADeclarationGeneratedTextNamesIsNotTakenForABinder, under the names
// the library's text does not use.
var ownBinderBases = []struct {
	name, text string
	// binders are names the base's generated text is known to declare: the
	// table fails if the tree does not show them, so that a base cannot
	// stop exercising its generator without a word.
	binders []string
}{
	{"the derives of a record under parameter names of the program's own", `Ordering: type = Less | Equal | Greater
Pair: type = struct { left: u32, right: u8, reserved: u8 }
Kind: type = Plain | Tagged: u16
pair_eq: (p: Pair, q: Pair): Bool = derive.equal
pair_hash: (p: Pair): u64 = derive.hash
pair_cmp: (p: Pair, q: Pair): Ordering = derive.compare
pair_clean: (p: Pair): Bool = derive.reserved_zero
kind_eq: (p: Kind, q: Kind): Bool = derive.equal
kind_hash: (p: Kind): u64 = derive.hash
is_less: (o: Ordering): Bool = o ? .Less => true | .Equal => false | .Greater => false
main: (): i32 = {
  one := Pair { left: 7, right: 1, reserved: 0 }
  two := Pair { left: 7, right: 2, reserved: 0 }
  same := pair_eq(one, one) && !pair_eq(one, two) && pair_hash(one) != pair_hash(two)
  ordered := is_less(pair_cmp(one, two)) && !is_less(pair_cmp(two, one))
  kinds := kind_eq(Kind.Tagged(3), Kind.Tagged(3)) && !kind_eq(Kind.Plain, Kind.Tagged(1)) && kind_hash(Kind.Plain) != kind_hash(Kind.Tagged(1))
  same && ordered && kinds && pair_clean(one) ? 42 | 1
}
`, []string{"a", "b", "h", "v", "x", "y", "c0", "ok"}},
	{"the JSON reader of a record", `import(std)
Bench: type = struct { id: u64, active: Bool, samples: [4]i32 }
read_bench: (text: []u8): Result[Bench, JsonDecodeError] = decode[Bench, Json](text)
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
`, []string{"src", "offset", "key", "decoded", "marks"}},
	{"the JSON writer of a record", `import(std)
Point: type = struct { x: u32, y: u32 }
main: (): i32 {
  buffer: [64]u8
  room: [*]u8 = span(&buffer)
  written: Result[u32, JsonError] = encode[Point, Json](Point { x: 4, y: 2 }, room)
  json_result_ok(written) && json_result_value(written) == u32(13) ? 42 | 1
}
`, []string{"dst", "out", "offset", "total"}},
	{"the binary codec of a record", `import(std)
bin: tag = { endian: string }
Ids: type = struct {
  checksum: u128
  id(bin: "be"): u128
  tail: u8
}
main: (): i32 {
  v: Ids
  v.checksum = (u128(u64(0x0102030405060708)) << u128(64)) | u128(u64(0x090A0B0C0D0E0F10))
  v.id = (u128(u64(1)) << u128(120)) | u128(u64(2))
  v.tail = u8(9)
  store: [33]u8
  ok: Bool = binary_result_value(encoded_size[Ids, Binary](v)) == u32(33)
  true ? {
    room: [*]u8 = span(&store)
    ok = ok && binary_result_value(encode[Ids, Binary](v, room)) == u32(33)
    ok = ok && room[0] == u8(0x10) && room[7] == u8(0x09) && room[8] == u8(0x08) && room[15] == u8(0x01)
    ok = ok && room[16] == u8(1) && room[30] == u8(0) && room[31] == u8(2) && room[32] == u8(9)
  } | { ok = false }
  back: Result[Ids, BinaryDecodeError] = decode[Ids, Binary](view(&store))
  back ? | .Ok(w) => { ok = ok && w.checksum == v.checksum && w.id == v.id && w.tail == v.tail } | .Err(e) => { ok = false }
  ok ? 42 | 1
}
`, []string{"dst", "src", "value", "fault"}},
	{"derive.format", `import(std)
Point: type = struct { x: i32, y: u8, on: Bool }
Shape: type = Dot | Line: i32 | At: Point
point_format: (p: Point, room: [*]u8): Result[u32, TextError] = derive.format
shape_format: (p: Shape, room: [*]u8): Result[u32, TextError] = derive.format
check: (room: [*]u8, written: Result[u32, TextError], expected: []u8): Bool = {
  ok: Bool = text_result_ok(written) && text_result_value(written) == len(expected)
  i: u32 = 0
  while i < len(expected) && ok {
    ok = room[i] == expected[i]
    i = i + 1
  }
  ok
}
main: (): i32 = {
  buffer: [96]u8
  room: [*]u8 = span(&buffer)
  first: Bool = check(room, point_format(Point { x: -3, y: 42, on: true }, room), text_literal("Point { x: -3, y: 42, on: true }"))
  second: Bool = check(room, shape_format(Shape.At(Point { x: 7, y: 1, on: false }), room), text_literal("At(Point { x: 7, y: 1, on: false })"))
  third: Bool = check(room, shape_format(Shape.Dot, room), text_literal("Dot"))
  first && second && third ? 42 | 1
}
`, []string{"dst", "v", "s0"}},
	{"the typed commands of a test", `import(std)
import(testing)
Cmd: type = Put: u8 | Wide: u16 | Flag: Bool | Word: u32
cmd_generate: (draws: [*]TestChoices, bytes: []u8): Cmd = derive.test_generate
cmd_encode: (c: Cmd): TestCommand = derive.test_encode
cmd_decode: (encoded: TestCommand): Option[Cmd] = derive.test_decode
put_back: (): u32 = cmd_decode(cmd_encode(.Put(200))) ? | .Some(c) => (c ? | .Put(n) => u32_trunc_u64(u64(n)) | _ => 1000) | .None => 2000
wide_back: (): u32 = cmd_decode(cmd_encode(.Wide(300))) ? | .Some(c) => (c ? | .Wide(n) => u32_trunc_u64(u64(n)) | _ => 1000) | .None => 2000
main: (): i32 = put_back() == 200 && wide_back() == 300 ? 42 | 7
`, []string{"choices", "command", "data", "field0", "variant"}},
	{"a protocol whose guard and effect read a payload", `Gate: protocol = {
  data { seen: Bool }
  init { seen: false }
  initial Idle
  set(to: u32): Idle -> Idle when to < 9 then { data.seen = to == 3 }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  n: u32 = 3
  !gate_legal(s, data[0], .Set(n)) ? { return 1 }
  s = gate_next(s, data, .Set(n))
  data[0].seen ? 42 | 7
}
`, []string{"state", "step", "oak_record", "oak_done", "oak_result", "oak_from_0_0", "handle", "m"}},
	{"the static projection of a protocol", `Door: protocol = {
  data { locked: Bool, uses: u8 }
  init { locked: false, uses: u8(0) }
  initial Closed
  open: Closed -> Open when !data.locked then { data.uses = data.uses + u8(1) }
  close: Open -> Closed
  lock: Closed -> Closed then { data.locked = true }
}
main: (): i32 {
  shut: Door[DoorClosed] = door_handle()
  opened: DoorOpenOutcome = door_open(shut)
  opened ?
  | .Refused(_) => { 1 }
  | .ToOpen(ajar) => {
    back: Door[DoorClosed] = door_close(ajar)
    locked: Door[DoorClosed] = door_lock(back)
    refused: DoorOpenOutcome = door_open(locked)
    refused ?
    | .ToOpen(_) => { 2 }
    | .Refused(still) => {
      store: [1]DoorData = [door_initial_data()]
      at: DoorState = door_initial()
      at = door_next(at, span(&store), .Open)
      at = door_next(at, span(&store), .Close)
      at = door_next(at, span(&store), .Lock)
      legal: Bool = door_legal(at, store[0], .Open)
      still.data.uses == u8(1) && still.data.locked && store[0].uses == u8(1) && store[0].locked && !legal ? { 42 } | { 3 }
    }
  }
}
`, []string{"state", "step", "handle", "oak_record"}},
	{"a protocol of a resource", `Handle: type = struct { id: u32 }
Access: protocol = {
  resource Handle
  initial Closed
  open: Closed -> Open via open_handle
  close: Open -> Closed via close_handle
}
open_handle: (h: Handle): () = {}
close_handle: (h: Handle): () = {}
main: (): i32 {
  h: Handle = Handle { id: u32(1) }
  open_handle(h)
  close_handle(h)
  s: AccessState = access_initial()
  ok: Bool = access_legal(s, .Open)
  ok ? { 42 } | { 0 }
}
`, []string{"state", "step", "m"}},
	{"a protocol with payload domains", `import(std)
Request: type = struct { k: u8, v: u8 }
Reply: type = struct { ok: Bool }
Rpc: protocol = {
  data { last: u32 }
  init { last: u32(0) }
  initial Idle
  send(c: Request): Idle -> Busy when u32(c.k) < u32(4) then { data.last = u32(c.v) }
  recv(c: Reply): Busy -> Idle when c.ok
  tick(n: u8): Idle -> Idle when u32(n) < u32(2)
  tock(n: u32): Idle -> Idle when n < u32(2)
}
main: (): i32 = 0
`, []string{"state", "step", "oak_from_3_0"}},
	{"the monitor of a protocol", `import(std)
Cmd: type = struct { slot: u8, value: u8 }
Log: protocol = {
  data { cells: [2]u8, writes: u32 }
  init { cells: [2]u8{ 0, 0 }, writes: u32(0) }
  initial Open
  write(cmd: Cmd): Open -> Open when u32(cmd.slot) < u32(2) && data.writes < u32(3) then { data.cells[u32(cmd.slot)] = cmd.value; data.writes = data.writes + u32(1) }
  seal: Open -> Sealed when data.writes > u32(0)
}
main: (): i32 {
  store: [1]LogData
  data: [*]LogData = span(&store)
  data[0] = log_initial_data()
  mon_store: [1]LogMonitor
  mon: [*]LogMonitor = span(&mon_store)
  mon[0] = log_monitor()
  ok: Bool = log_observe(mon, data, .Write(Cmd { slot: u8(1), value: u8(7) }))
  ok = ok && log_observe(mon, data, .Write(Cmd { slot: u8(0), value: u8(3) }))
  ok = ok && log_observe(mon, data, .Seal)
  ok = ok && log_conforms(mon) && data[0].writes == u32(2) && data[0].cells[u32(1)] == u8(7)
  ok = ok && !log_observe(mon, data, .Write(Cmd { slot: u8(0), value: u8(9) }))
  ok = ok && !log_conforms(mon) && mon[0].violations == u32(1) && data[0].cells[u32(0)] == u8(3)
  ok ? 42 | 1
}
`, []string{"state", "step", "m", "oak_record"}},
	{"a protocol whose guard counts over its data", `Peer: type = struct { acked: Bool, view: u8 }
Quorum: protocol = {
  data { peers: [3]Peer, view: u32, committed: Bool }
  init { peers: [3]Peer{ Peer { acked: false, view: u8(0) }, Peer { acked: false, view: u8(0) }, Peer { acked: false, view: u8(0) } }, view: u32(1), committed: false }
  initial Open
  ack(who: u8): Open -> Open when u32(who) < u32(3) then { data.peers[u32(who)].acked = true; data.peers[u32(who)].view = u8(1) }
  commit: Open -> Done when count(data.peers, p, p.acked && u32(p.view) == data.view) >= u32(2) && !any(data.peers, p, p.acked && u32(p.view) > data.view) then { data.committed = true }
}
is_done: (s: QuorumState): Bool = s ? | .Done => true | _ => false
main: (): i32 {
  store: [1]QuorumData
  data: [*]QuorumData = span(&store)
  data[0] = quorum_initial_data()
  s: QuorumState = quorum_initial()
  s = quorum_next(s, data, .Ack(u8(0)))
  s = quorum_next(s, data, .Ack(u8(2)))
  !quorum_legal(s, data[0], .Commit) ? { return 1 }
  s = quorum_next(s, data, .Commit)
  is_done(s) && data[0].committed ? 42 | 1
}
`, []string{"state", "step", "i", "n", "found"}},
	{"a protocol with fairness and goals", `Quantum: protocol = {
  data { budget: u32 }
  init { budget: u32(2) }
  initial Running
  tick: Running -> Running when data.budget > u32(1) then { data.budget = data.budget - u32(1) }
  tick: Running -> Yielded when data.budget <= u32(1) then { data.budget = u32(2) }
  resume: Yielded -> Running
  signal(on: Bool): Running -> Running
  fair tick
  strongly fair resume
  fair signal
  eventually Yielded
  eventually Running -> Yielded
  eventually Yielded -> Running
  eventually Running -> data.budget == u32(1)
}
main: (): i32 = 0
`, []string{"state", "step", "oak_from_0_1"}},
}

// ownBinderWays are the ways a row declares a name. i tells the
// declarations of one program apart where they hold names of their own.
var ownBinderWays = []struct {
	name string
	text func(name string, i int) string
}{
	{"a binding", func(name string, _ int) string { return name + ": u32 = 7\n" }},
	{"a function", func(name string, _ int) string { return name + ": (): u32 = 7\n" }},
	{"a type that is another type", func(name string, _ int) string { return name + ": type = u32\n" }},
	{"a struct", func(name string, i int) string { return fmt.Sprintf("%s: type = struct { zqfield%d: u32 }\n", name, i) }},
	{"a sum type", func(name string, i int) string { return fmt.Sprintf("%s: type = ZqLeft%d | ZqRight%d\n", name, i, i) }},
	{"a refinement", func(name string, _ int) string { return name + ": type = u32 where value > 5\n" }},
}

// ownBinderValueWays counts the ways that declare a value: the first two.
const ownBinderValueWays = 2

// ownBinderOwnName is the name the twin of a row gives its i-th
// declaration.
func ownBinderOwnName(i int) string { return fmt.Sprintf("zqown%dx", i) }

var ownBinderOwnNamed = regexp.MustCompile(`zqown[0-9]+x`)

// generatedBinders reads the binders of the functions that a generator
// made for the root package of a checked tree, given the text of the
// program: the names the compiler has for those that carry its spelling,
// and those that are spelled as a program spells a name, each with the
// function that declares it. A function of the root package that the
// text does not declare is a generator's. (Not every generator records on
// its tokens that it made them: the helper of a quantifier form is
// parsed text and carries no record.)
func generatedBinders(root *ast.Program, text string) (own []string, plain map[string]string) {
	seen := map[string]bool{}
	plain = map[string]string{}
	for _, statement := range root.Statements {
		fn, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction || fn.Name == nil {
			continue
		}
		pkg, _ := diagnostic.NodeOrigin(fn)
		if generated := fn.Name.Token.Generated; generated != nil {
			pkg = generated.Package
		}
		if pkg != "" || declaredInText(text, fn.Name.Value) {
			continue
		}
		walkSyntax(reflect.ValueOf(fn), func(node any) bool {
			var id *ast.Identifier
			switch binder := node.(type) {
			case *ast.FunctionParameter:
				id = binder.Name
			case *ast.VariableDeclaration:
				id = binder.Name
			case *ast.BindingPattern:
				id = binder.Name
			}
			if id == nil || id.Value == "" || id.Value == "_" {
				return true
			}
			if name, made := ast.CompilerBinderNamed(id.Value); made {
				seen[name] = true
			} else if _, known := plain[id.Value]; !known {
				plain[id.Value] = fn.Name.Value
			}
			return true
		})
	}
	for name := range seen {
		own = append(own, name)
	}
	sort.Strings(own)
	return own, plain
}

// namedByGeneratedText are the declarations of a program's text that the
// generated functions of its checked tree name: a type or a function the
// text declares, under whose spelling an identifier stands in a function
// a generator made for the root package. Where it stands there is the
// generator's choice: the type of a parameter, the type before the dot of
// a variant, the type of a record literal, the callee of a call.
func namedByGeneratedText(root *ast.Program, text string) []string {
	spelled := map[string]bool{}
	for _, statement := range root.Statements {
		fn, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction || fn.Name == nil {
			continue
		}
		pkg, _ := diagnostic.NodeOrigin(fn)
		if generated := fn.Name.Token.Generated; generated != nil {
			pkg = generated.Package
		}
		if pkg != "" || declaredInText(text, fn.Name.Value) {
			continue
		}
		walkSyntax(reflect.ValueOf(fn), func(node any) bool {
			if id, isName := node.(*ast.Identifier); isName {
				spelled[id.Value] = true
			}
			return true
		})
	}
	var named []string
	for _, declaration := range regexp.MustCompile(`(?m)^(?:pub )?([A-Za-z_][A-Za-z0-9_]*)(?:\[[^\]]*\])?:`).FindAllStringSubmatch(text, -1) {
		if name := declaration[1]; spelled[name] && name != "main" {
			named = append(named, name)
		}
	}
	sort.Strings(named)
	return named
}

// declaredInText reports whether a program's text declares name at its top
// level.
func declaredInText(text, name string) bool {
	return regexp.MustCompile(`(?m)^(pub )?` + regexp.QuoteMeta(name) + `(\[[^\]]*\])?:`).MatchString(text)
}

// holdsWord reports whether text holds name as a word.
func holdsWord(text, name string) bool {
	return regexp.MustCompile(`(^|[^A-Za-z0-9_])` + regexp.QuoteMeta(name) + `($|[^A-Za-z0-9_])`).MatchString(text)
}

func TestADeclarationUnderAGeneratedBindersNameIsTheTwins(t *testing.T) {
	type base struct {
		name, text string
		binders    []string
	}
	var bases []base
	for _, b := range generatedCallBases {
		bases = append(bases, base{b.name, b.text, nil})
	}
	for _, b := range ownBinderBases {
		bases = append(bases, base{b.name, b.text, b.binders})
	}
	rows, reading, generators := 0, 0, map[string]bool{}
	for _, base := range bases {
		t.Run(base.name, func(t *testing.T) {
			model, err := New().WithSource("generated.oak", base.text).Check().Get()
			if err != nil {
				t.Fatalf("the base is refused: %v", err)
			}
			want := mainInTheInterpreter(model)
			if want != "42" && want != "0" {
				t.Fatalf("the base gives %s, want 42 (or 0 for a base that only declares)", want)
			}
			own, plain := generatedBinders(model.Tree.Root, base.text)
			for name, fn := range plain {
				if !holdsWord(base.text, name) {
					t.Errorf("%s declares the binder %s under a spelling a program can write, and the base does not hold that name: a binder a generator makes up takes ast.CompilerBinder (compiler/own_binders.go)", fn, name)
				}
			}
			for _, binder := range base.binders {
				if i := sort.SearchStrings(own, binder); i == len(own) || own[i] != binder {
					t.Errorf("the generated text of the base declares no binder %s under the compiler's spelling (it declares %v): the base no longer holds that binder", binder, own)
				}
			}
			var names []string
			for _, name := range own {
				// A name the base holds is one its own text declares or
				// reads: beside a second declaration of it the base
				// would name it twice itself. And a name the checker
				// knows in the base is a member of a package the base
				// imports, which the declaration would meet by itself.
				if holdsWord(base.text, name) {
					continue
				}
				if _, known := model.TypeChecker.Env().Get(name); known {
					continue
				}
				names = append(names, name)
				generators[name] = true
			}
			if len(names) == 0 {
				t.Fatalf("the base shows no binder of generated text to declare a name under (it declares %v)", own)
			}
			program := func(way int, names []string, twin bool) string {
				var text strings.Builder
				text.WriteString(base.text)
				for i, name := range names {
					if twin {
						name = ownBinderOwnName(i)
					}
					text.WriteString(ownBinderWays[way].text(name, i))
				}
				return text.String()
			}
			// refusal checks the named program of a way over some names
			// and says how it differs from the base, or nothing.
			differs := func(way int, names []string) string {
				named, err := New().WithSource("generated.oak", program(way, names, false)).Check().Get()
				if err != nil {
					return fmt.Sprintf("refused where the twin is accepted:\n%v", err)
				}
				if got := mainInTheInterpreter(named); got != want {
					return fmt.Sprintf("main gives %s in the interpreter, and %s with the declarations under names of their own", got, want)
				}
				return ""
			}
			imports := strings.Contains(base.text, "import(")
			for way := range ownBinderWays {
				if imports && way >= ownBinderValueWays {
					break
				}
				rows += len(names)
				what := differs(way, names)
				if what == "" {
					continue
				}
				// The twin says whether the row is one: declarations
				// that are refused under names of their own, or that
				// change what main gives, are no row of this table.
				twin, err := New().WithSource("generated.oak", program(way, names, true)).Check().Get()
				if err != nil {
					t.Errorf("%s under names of their own: the twin is refused, so the row shows nothing: %v", ownBinderWays[way].name, err)
					continue
				}
				if got := mainInTheInterpreter(twin); got != want {
					t.Errorf("%s under names of their own: the twin gives %s and the base %s, so the row shows nothing", ownBinderWays[way].name, got, want)
					continue
				}
				// Which names: one at a time, found by halving, a few.
				left := append([]string(nil), names...)
				for found := 0; found < 4 && len(left) > 0 && differs(way, left) != ""; found++ {
					some := left
					for len(some) > 1 {
						if half := some[:len(some)/2]; differs(way, half) != "" {
							some = half
						} else {
							some = some[len(some)/2:]
						}
					}
					alone := differs(way, some)
					if alone == "" {
						t.Errorf("%s under %v at once: %s", ownBinderWays[way].name, left, firstLines(what, 4))
						break
					}
					t.Errorf("%s under the name %s: %s", ownBinderWays[way].name, some[0], firstLines(alone, 4))
					for i, name := range left {
						if name == some[0] {
							left = append(left[:i:i], left[i+1:]...)
							break
						}
					}
				}
			}
			if imports {
				return
			}
			// The emitted C, for the way that is a value of the program
			// in every lane: a binding.
			namedC, err := New().WithSource("generated.oak", program(0, names, false)).EmitC().Get()
			if err != nil {
				t.Errorf("no C is emitted beside the bindings: %v", err)
				return
			}
			twinC, err := New().WithSource("generated.oak", program(0, names, true)).EmitC().Get()
			if err != nil {
				t.Errorf("no C is emitted for the twin: %v", err)
				return
			}
			if where := differsButForOwnNames(cTokens(namedC), cTokens(twinC), names); where != "" {
				t.Errorf("the emitted C beside the bindings is not the twin's but for the declarations' names: %s", where)
			}
			// The rows whose declaration the generated text reads: each
			// declaration of the base that a generated function names,
			// under each name of the table, wherever the base spells it.
			for _, declared := range namedByGeneratedText(model.Tree.Root, base.text) {
				spelled := regexp.MustCompile(`(^|[^A-Za-z0-9_])` + regexp.QuoteMeta(declared) + `($|[^A-Za-z0-9_])`)
				under := func(name string) string {
					text := base.text
					for spelled.MatchString(text) {
						text = spelled.ReplaceAllString(text, "${1}"+name+"${2}")
					}
					return text
				}
				// The twin says whether the declaration can be renamed at
				// all: the projections of a protocol are named after it,
				// and a base that calls them by those names is another
				// program under any other name.
				twin, err := New().WithSource("generated.oak", under(ownBinderOwnName(0))).Check().Get()
				if err != nil || mainInTheInterpreter(twin) != want {
					continue
				}
				twinC, err := New().WithSource("generated.oak", under(ownBinderOwnName(0))).EmitC().Get()
				if err != nil {
					t.Errorf("%s under a name of its own: no C is emitted: %v", declared, err)
					continue
				}
				t.Logf("%s, which the generated text names, under each of %d names", declared, len(names))
				for _, name := range names {
					reading++
					named, err := New().WithSource("generated.oak", under(name)).Check().Get()
					if err != nil {
						t.Errorf("%s under the name %s, which the generated text has for a binder: refused where it is accepted under a name of its own:\n%s", declared, name, firstLines(err.Error(), 4))
						continue
					}
					if got := mainInTheInterpreter(named); got != want {
						t.Errorf("%s under the name %s: main gives %s in the interpreter, and %s under a name of its own", declared, name, got, want)
					}
					namedC, err := New().WithSource("generated.oak", under(name)).EmitC().Get()
					if err != nil {
						t.Errorf("%s under the name %s: no C is emitted: %v", declared, name, err)
						continue
					}
					if where := differsButForOwnNames(cTokens(namedC), cTokens(twinC), []string{name}); where != "" {
						t.Errorf("%s under the name %s: the emitted C is not the twin's but for the name: %s", declared, name, where)
					}
				}
			}
		})
	}
	t.Logf("%d rows whose declaration nothing reads, %d whose declaration the generated text names", rows, reading)
	if reading < 40 {
		t.Errorf("the table has %d rows whose declaration the generated text names: the bases show too few", reading)
	}
	if rows < 1000 {
		t.Errorf("the table has %d rows: the bases show too few binders of generated text", rows)
	}
	for _, name := range []string{"src", "dst", "state", "step", "oak_done", "oak_record", "bytes", "v", "a", "h"} {
		if !generators[name] {
			t.Errorf("no base has a row under %s", name)
		}
	}
}

// differsButForOwnNames compares the C of a row with its twin's, token by
// token: a token that differs is one that holds the own name of a
// declaration in the twin, and holds the declaration's name in the row.
// The C spells a name of the program by a rule of its own (a name that
// begins like one of the emitter's is written apart), so the two tokens
// are not held to more than that. It says where the first other
// difference is, or nothing.
func differsButForOwnNames(named, twin []string, names []string) string {
	if len(named) != len(twin) {
		return fmt.Sprintf("%d tokens, and %d for the twin", len(named), len(twin))
	}
	for i := range named {
		if named[i] == twin[i] {
			continue
		}
		holds := false
		if own := ownBinderOwnNamed.FindString(twin[i]); own != "" {
			for n, name := range names {
				if ownBinderOwnName(n) == own {
					holds = strings.Contains(named[i], name)
				}
			}
		}
		if !holds {
			from := i - 6
			if from < 0 {
				from = 0
			}
			return fmt.Sprintf("%s for %s after %s", named[i], twin[i], strings.Join(named[from:i], " "))
		}
	}
	return ""
}

// TestALibrarysOwnTextIsReadBySpelling holds the rows the table above
// leaves out for a base that imports the standard library, in a program
// that asks for no generated text: they are rows of the library's own
// text, which a declaration of the root is seen from (library request
// D94). When one of them is repaired this test fails, and the bases that
// import then take the ways and the comparison they are left without.
func TestALibrarysOwnTextIsReadBySpelling(t *testing.T) {
	const program = "import(std)\nmain: (): i32 = 0\n"
	if _, err := New().WithSource("library.oak", program+"zqown0x: type = struct { zqfield0: u32 }\n").Check().Get(); err != nil {
		t.Fatalf("a struct under a name of its own beside the library is refused: %v", err)
	}
	_, err := New().WithSource("library.oak", program+"dst: type = struct { zqfield0: u32 }\n").Check().Get()
	if err == nil {
		t.Fatalf("a struct under `dst` beside the library is accepted: the library's parameters are no longer met by a type of the program, and the bases of TestADeclarationUnderAGeneratedBindersNameIsTheTwins that import can take every way")
	}
	if !strings.Contains(err.Error(), "<stdlib>/") || !strings.Contains(err.Error(), "'dst' already declared in outer scope") {
		t.Errorf("a struct under `dst` beside the library is refused, and not at a parameter of the library:\n%s", firstLines(err.Error(), 4))
	}
}
