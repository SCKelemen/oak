package compiler

import (
	"fmt"
	"strings"
	"testing"
)

func TestE2EStdlibValues(t *testing.T) {
	src := `
import(std)
main: (): i32 {
 a: Option[i32] = .Some(19)
 b: Option[u8] = .None
 assert(option_or[i32](a, 0) == 19)
 assert(option_or[u8](b, u8(7)) == u8(7))
 good: Result[u8, Overflow] = u8_checked_u32(u32(255))
 bad: Result[u8, Overflow] = u8_checked_u32(u32(256))
 x: i32 = good ? | .Ok(v) => i32(v) | .Err(e) => 0
 y: i32 = bad ? | .Ok(v) => 0 | .Err(e) => 1
 assert(x == 255 && y == 1)
 42
}
`
	code, abnormal := buildAndRun(t, "stdvalues", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestE2EStdlibRing(t *testing.T) {
	// Independent cursors and capacities; storage and state are borrowed, not
	// copied into a function. Full insertion must not change either.
	src := `
import(std)
main: (): i32 {
 a: [3]u8
 b: [1]u32
 ca: [1]RingCursor
 cb: [1]RingCursor
 sa: [*]u8 = span(&a)
 sb: [*]u32 = span(&b)
 qa: [*]RingCursor = span(&ca)
 qb: [*]RingCursor = span(&cb)
 empty: Option[u8] = ring_pop[u8](qa, sa)
 assert(option_or[u8](empty, u8(99)) == u8(99))
 first: RingPush = ring_push[u8](qa, sa, u8(10))
 second: RingPush = ring_push[u8](qa, sa, u8(20))
 third: RingPush = ring_push[u8](qa, sa, u8(30))
 wide: RingPush = ring_push[u32](qb, sb, u32(123456))
 full: RingPush = ring_push[u8](qa, sa, u8(90))
 status: i32 = full ? | .Inserted => 0 | .Full => 1
 assert(status == 1 && qa[0].head == u32(0) && qa[0].count == u32(3))
 assert(sa[0] == u8(10) && sa[1] == u8(20) && sa[2] == u8(30))
 assert(option_or[u8](ring_pop[u8](qa, sa), u8(0)) == u8(10))
 wrapped: RingPush = ring_push[u8](qa, sa, u8(40))
 assert(option_or[u8](ring_pop[u8](qa, sa), u8(0)) == u8(20))
 assert(option_or[u8](ring_pop[u8](qa, sa), u8(0)) == u8(30))
 assert(option_or[u8](ring_pop[u8](qa, sa), u8(0)) == u8(40))
 assert(qa[0].count == u32(0))
 assert(option_or[u32](ring_pop[u32](qb, sb), u32(0)) == u32(123456))
 again: RingPush = ring_push[u32](qb, sb, u32(77))
 assert(option_or[u32](ring_pop[u32](qb, sb), u32(0)) == u32(77))
 42
}
`
	output, err := New().WithSource("ring.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, forbidden := range []string{"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED"} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("unexpected %s in generated C", forbidden)
		}
	}
	code, abnormal := buildAndRun(t, "stdring", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestE2EStdlibBytes(t *testing.T) {
	src := `
import(std)
main: (): i32 {
 input: [3]u8
 output: [3]u8
 tiny: [1]u8
 v: []u8 = view(&input)
 d: [*]u8 = span(&output)
 small: [*]u8 = span(&tiny)
 small[0] = u8(77)
 d[0] = u8(9)
 copied: Result[u32, CopyError] = bytes_copy_into(d, v)
 count: u32 = copied ? | .Ok(n) => n | .Err(e) => u32(99)
 assert(count == u32(3) && d[0] == u8(0) && d[2] == u8(0))
 failed: Result[u32, CopyError] = bytes_copy_into(small, v)
 rejected: Bool = failed ? | .Ok(n) => false | .Err(e) => true
 assert(rejected && small[0] == u8(77))
 assert(bytes_equal(v, v))
 assert(option_or[u32](bytes_find(v, u8(0)), u32(99)) == u32(0))
 assert(option_or[u32](bytes_find(v, u8(1)), u32(99)) == u32(99))
 42
}
`
	code, abnormal := buildAndRun(t, "stdbytes", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestStdlibImportsFailClosed(t *testing.T) {
	for _, src := range []string{
		"import(missing)\nmain: (): i32 = 0",
		"import(std) as other\nmain: (): i32 = 0",
		"import(std)\nOption[T]: type = Some: T | None\nmain: (): i32 = 0",
	} {
		if _, err := New().WithSource("bad.oak", src).EmitC().Get(); err == nil {
			t.Fatalf("accepted %s", src)
		}
	}
	if _, err := New().WithSource("twice.oak", "import(std)\nimport(std)\nmain: (): i32 = 0").EmitC().Get(); err != nil {
		t.Fatal(err)
	}
}

func TestE2EExplicitGenericFunctions(t *testing.T) {
	src := `
identity[T]: (arg: T): T = arg
forward[T]: (arg: T): T = identity[T](arg)
main: (): i32 {
 assert(forward[u8](u8(7)) == u8(7))
 assert(identity[i32](42) == 42)
 42
}
`
	code, abnormal := buildAndRun(t, "genericfn", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestExplicitGenericsRejectUnsupportedAndUnsoundCalls(t *testing.T) {
	for i, src := range []string{
		"identity[T]: (x: T): T = x\nmain: (): i32 = identity[u8](i32(7))",
		"identity[T]: (x: T): T = x\nmain: (): i32 = identity(7)",
		"identity[T]: (x: T): T = x\nmain: (): i32 = identity[Missing](7)",
		"identity[T]: (T: T): T = T\nmain: (): i32 = identity[i32](7)",
		"identity[T]: (x: T): T = x\nmain: (): i32 = identity[u8,i32](7)",
		"bad[T]: (x: T): T = true\nmain: (): i32 = bad[i32](7)",
	} {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			if _, err := New().WithSource("bad.oak", src).EmitC().Get(); err == nil {
				t.Fatal("accepted unsupported or unsound specialization")
			}
		})
	}
}

// A user declaration spelled like an instance (identity_i32 beside
// identity[T] at i32) keeps its name, and the instance takes its generated
// spelling: the two stay distinct functions (type-system review F13).
func TestExplicitGenericBesideItsInstanceSpelling(t *testing.T) {
	src := `identity[T]: (x: T): T = x
identity_i32: (): i32 = 0
main: (): i32 {
  instance: i32 = identity[i32](7)
  user: i32 = identity_i32()
  instance == i32(7) && user == i32(0) ? 42 | 1
}
`
	emitted, err := New().WithSource("names.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(emitted, "__oak_spec__identity__i32__") {
		t.Fatalf("the instance did not take its generated spelling:\n%s", emitted)
	}
	if code, abnormal := buildAndRun(t, "instance_spelling", src); abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestE2EStdlibRingAgainstSequence(t *testing.T) {
	for _, capacity := range []int{1, 3, 8} {
		t.Run(fmt.Sprint(capacity), func(t *testing.T) {
			var src strings.Builder
			fmt.Fprintf(&src, "import(std)\nmain: (): i32 {\ndata: [%d]u32\nstate: [1]RingCursor\ns: [*]u32 = span(&data)\nq: [*]RingCursor = span(&state)\n", capacity)
			var model []uint32
			seed := uint32(12345)
			for i := 0; i < 128; i++ {
				seed = seed*1664525 + 1013904223
				if seed>>29 < 5 {
					value := seed >> 8
					full := len(model) == capacity
					fmt.Fprintf(&src, "r%d: RingPush = ring_push[u32](q, s, u32(%d))\nf%d: Bool = r%d ? | .Full => true | .Inserted => false\nassert(f%d == %t)\n", i, value, i, i, i, full)
					if !full {
						model = append(model, value)
					}
				} else {
					expected := uint32(4294967295)
					if len(model) > 0 {
						expected = model[0]
						model = model[1:]
					}
					fmt.Fprintf(&src, "assert(option_or[u32](ring_pop[u32](q, s), u32(4294967295)) == u32(%d))\n", expected)
				}
				fmt.Fprintf(&src, "assert(q[0].count == u32(%d))\n", len(model))
			}
			for _, expected := range model {
				fmt.Fprintf(&src, "assert(option_or[u32](ring_pop[u32](q, s), u32(4294967295)) == u32(%d))\n", expected)
			}
			src.WriteString("assert(q[0].count == u32(0))\n42\n}\n")
			code, abnormal := buildAndRun(t, "ringtrace", src.String())
			if abnormal || code != 42 {
				t.Fatalf("exit=(%d,%v)", code, abnormal)
			}
		})
	}
}

func TestE2EStdlibRingRejectsInvalidCursor(t *testing.T) {
	for _, field := range []string{"head", "count"} {
		t.Run(field, func(t *testing.T) {
			src := fmt.Sprintf(`
import(std)
main: (): i32 {
 data: [2]u8
 state: [1]RingCursor
 s: [*]u8 = span(&data)
 q: [*]RingCursor = span(&state)
 q[0].%s = u32(3)
 r: RingPush = ring_push[u8](q, s, u8(1))
 0
}
`, field)
			_, abnormal := buildAndRun(t, "ringinvalid", src)
			if !abnormal {
				t.Fatal("invalid cursor must trap")
			}
		})
	}
}

func TestE2EGenericShiftWidthsRemainDistinct(t *testing.T) {
	src := `
shift[T]: (value: T, amount: T): T = value << amount
main: (): i32 {
  narrow: u8 = shift[u8](u8(1), u8(7))
  wide: u64 = shift[u64](u64(1), u64(40))
  assert(narrow == u8(128))
  assert(wide == u64(1099511627776))
  42
}
`
	code, abnormal := buildAndRun(t, "genericshift", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
	// Both instantiations share source coordinates. A width record keyed only
	// by those coordinates would let the u8 call use the u64 shift bound.
	bad := strings.Replace(src, "u8(7)", "u8(8)", 1)
	_, abnormal = buildAndRun(t, "genericshifttrap", bad)
	if !abnormal {
		t.Fatal("u8 shift by 8 must trap even when the u64 specialization is emitted later")
	}
}
