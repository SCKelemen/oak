package zerovalues

// rows are the programs of the table as they were run on the commands,
// without the theorem and the main every one of them ends with (Tail),
// each with what the tip's `oak vet` and the provers' check said of it.
var rows = []Row{
	{
		Name:  "array-of-the-record",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }

probe: (): u32 {
  x: [2]Table[41]
  u32(x[1].n)
}
`,
	},
	{
		Name:  "element-left-out-of-a-literal",
		Group: First,
		Bare: `probe: (): u32 {
  x: [4]u8 = [0, 0]
  u32(x[0]) + u32(x[3])
}
`,
		Twin: `probe: (): u32 {
  x: [4]u8 = [0, 0, 0, 0]
  u32(x[0]) + u32(x[3])
}
`,
		TwinKind: Written,
		Vet:      "OAK-T1502",
		Front:    "OAK-T1502",
	},
	{
		Name:  "field-left-out-of-a-literal",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: P = P { a: 0 }
  u32(x.a) + x.b
}
`,
		Twin: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: P = P { a: 0, b: 0 }
  u32(x.a) + x.b
}
`,
		TwinKind: Written,
		Vet:      "OAK-T1302",
		Front:    "OAK-T1302",
	},
	{
		Name:  "generic-sum-of-the-record-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Maybe[T]: type =
  | Just: T
  | Nothing

probe: (): u32 {
  x: Maybe[Table[41]]
  x ? | .Just(t) => u32(0) | _ => u32(1)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Maybe[T]: type =
  | Just: T
  | Nothing

probe: (): u32 {
  x: Maybe[Table[41]] = .Just(Table { slot: Under[41](u64(0)), n: 0 })
  x ? | .Just(t) => u32(0) | _ => u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "global-array",
		Group: First,
		Bare: `x: [4]u8

probe: (): u32 = u32(x[0]) + u32(x[3])
`,
		Twin: `x: [4]u8 = [0, 0, 0, 0]

probe: (): u32 = u32(x[0]) + u32(x[3])
`,
		TwinKind: Written,
	},
	{
		Name:  "global-array-of-records",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
x: [2]P

probe: (): u32 = u32(x[1].a) + x[1].b
`,
		Twin: `P: type = struct { a: u8, b: u32 }
x: [2]P = [P { a: 0, b: 0 }, P { a: 0, b: 0 }]

probe: (): u32 = u32(x[1].a) + x[1].b
`,
		TwinKind: Written,
	},
	{
		Name:  "global-bool",
		Group: First,
		Bare: `x: Bool

probe: (): u32 = x ? u32(1) | u32(0)
`,
		Twin: `x: Bool = false

probe: (): u32 = x ? u32(1) | u32(0)
`,
		TwinKind: Written,
	},
	{
		Name:  "global-generic-record",
		Group: First,
		Bare: `Box[T]: type = struct { v: T, n: u8 }
x: Box[u32]

probe: (): u32 = x.v + u32(x.n)
`,
		Twin: `Box[T]: type = struct { v: T, n: u8 }
x: Box[u32] = Box { v: 0, n: 0 }

probe: (): u32 = x.v + u32(x.n)
`,
		TwinKind: Written,
	},
	{
		Name:  "global-generic-record-with-a-generic-refinement",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
x: Table[41]

probe: (): u32 = u32(u8_trunc_u64(x.slot)) + u32(x.n)
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
x: Table[41] = Table { slot: Under[41](u64(0)), n: 0 }

probe: (): u32 = u32(u8_trunc_u64(x.slot)) + u32(x.n)
`,
		TwinKind: Written,
	},
	{
		Name:  "global-option",
		Group: First,
		Bare: `x: Option[u8]

probe: (): u32 = x ? | .Some(v) => u32(v) | .None => u32(9)
`,
		Twin: `x: Option[u8] = .Some(0)

probe: (): u32 = x ? | .Some(v) => u32(v) | .None => u32(9)
`,
		TwinKind: Written,
		Vet:      "OAK-T1002",
		Front:    "OAK-T1002",
	},
	{
		Name:  "global-record",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
x: P

probe: (): u32 = u32(x.a) + x.b
`,
		Twin: `P: type = struct { a: u8, b: u32 }
x: P = P { a: 0, b: 0 }

probe: (): u32 = u32(x.a) + x.b
`,
		TwinKind: Written,
	},
	{
		Name:  "global-record-with-a-refinement",
		Group: First,
		Bare: `Small: type = u8 where value < 10
R: type = struct { s: Small, n: u8 }
x: R

probe: (): u32 = u32(x.s) + u32(x.n)
`,
		Twin: `Small: type = u8 where value < 10
R: type = struct { s: Small, n: u8 }
x: R = R { s: Small(u8(0)), n: 0 }

probe: (): u32 = u32(x.s) + u32(x.n)
`,
		TwinKind: Written,
	},
	{
		Name:  "global-sum",
		Group: First,
		Bare: `Color: type =
  | Red
  | Green
x: Color

probe: (): u32 = x ? | .Red => u32(0) | .Green => u32(1)
`,
		Twin: `Color: type =
  | Red
  | Green
x: Color = .Red

probe: (): u32 = x ? | .Red => u32(0) | .Green => u32(1)
`,
		TwinKind: Written,
	},
	{
		Name:  "global-sum-of-a-holder-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
x: Either

probe: (): u32 = x ? | .Left(h) => u32(0) | _ => u32(1)
`,
	},
	{
		Name:  "global-sum-with-a-payload",
		Group: First,
		Bare: `Shape: type =
  | Dot: u8
  | Line
x: Shape

probe: (): u32 = x ? | .Dot(v) => u32(v) | .Line => u32(9)
`,
		Twin: `Shape: type =
  | Dot: u8
  | Line
x: Shape = .Dot(0)

probe: (): u32 = x ? | .Dot(v) => u32(v) | .Line => u32(9)
`,
		TwinKind: Written,
	},
	{
		Name:  "global-u8",
		Group: First,
		Bare: `x: u8

probe: (): u32 = u32(x)
`,
		Twin: `x: u8 = 0

probe: (): u32 = u32(x)
`,
		TwinKind: Written,
	},
	{
		Name:  "global-view",
		Group: First,
		Bare: `x: []u8

probe: (): u32 = len(x)
`,
	},
	{
		Name:  "local-alias",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
Named: type = P
probe: (): u32 {
  x: Named
  u32(7) - u32(7)
}
`,
	},
	{
		Name:  "local-array",
		Group: First,
		Bare: `probe: (): u32 {
  x: [4]u8
  u32(x[0]) + u32(x[3])
}
`,
		Twin: `probe: (): u32 {
  x: [4]u8 = [0, 0, 0, 0]
  u32(x[0]) + u32(x[3])
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-a-named-length",
		Group: First,
		Bare: `K: u32 = 4
probe: (): u32 {
  x: [K]u8
  u32(x[3])
}
`,
		Vet:   "OAK-T1002 OAK-T1104",
		Front: "OAK-T1104",
	},
	{
		Name:  "local-array-of-arrays",
		Group: First,
		Bare: `probe: (): u32 {
  x: [2][2]u8
  u32(x[1][1])
}
`,
		Twin: `probe: (): u32 {
  x: [2][2]u8 = [[0, 0], [0, 0]]
  u32(x[1][1])
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-atomics",
		Group: First,
		Bare: `probe: (): u32 {
  x: [2]Atomic[u32]
  atomic_load_relaxed(x[1])
}
`,
	},
	{
		Name:  "local-array-of-bools",
		Group: First,
		Bare: `probe: (): u32 {
  x: [2]Bool
  x[1] ? u32(1) | u32(0)
}
`,
		Twin: `probe: (): u32 {
  x: [2]Bool = [false, false]
  x[1] ? u32(1) | u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-generic-records",
		Group: First,
		Bare: `Box[T]: type = struct { v: T }
probe: (): u32 {
  x: [2]Box[u8]
  u32(x[1].v)
}
`,
		Twin: `Box[T]: type = struct { v: T }
probe: (): u32 {
  x: [2]Box[u8] = [Box { v: 0 }, Box { v: 0 }]
  u32(x[1].v)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-generic-refinements",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
probe: (): u32 {
  x: [2]Under[41]
  u32(u8_trunc_u64(x[1]))
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
probe: (): u32 {
  x: [2]Under[41] = [Under[41](u64(0)), Under[41](u64(0))]
  u32(u8_trunc_u64(x[1]))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-options",
		Group: First,
		Bare: `probe: (): u32 {
  x: [2]Option[u8]
  x[1] ? | .Some(v) => u32(v) | .None => u32(9)
}
`,
		Twin: `probe: (): u32 {
  x: [2]Option[u8] = [.Some(0), .Some(0)]
  x[1] ? | .Some(v) => u32(v) | .None => u32(9)
}
`,
		TwinKind: Written,
		Vet:      "OAK-T1002",
		Front:    "OAK-T1002",
	},
	{
		Name:  "local-array-of-records",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: [2]P
  u32(x[1].a) + x[1].b
}
`,
		Twin: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: [2]P = [P { a: 0, b: 0 }, P { a: 0, b: 0 }]
  u32(x[1].a) + x[1].b
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-refinements",
		Group: First,
		Bare: `Small: type = u8 where value < 10
probe: (): u32 {
  x: [2]Small
  u32(x[1])
}
`,
		Twin: `Small: type = u8 where value < 10
probe: (): u32 {
  x: [2]Small = [Small(u8(0)), Small(u8(0))]
  u32(x[1])
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-sums",
		Group: First,
		Bare: `Color: type =
  | Red
  | Green
probe: (): u32 {
  x: [2]Color
  x[1] ? | .Red => u32(0) | .Green => u32(1)
}
`,
		Twin: `Color: type =
  | Red
  | Green
probe: (): u32 {
  x: [2]Color = [.Red, .Red]
  x[1] ? | .Red => u32(0) | .Green => u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-assigned-before-read",
		Group: First,
		Bare: `probe: (): u32 {
  x: []u8
  a: [2]u8
  x = view(&a)
  len(x) - 2
}
`,
		Twin: `probe: (): u32 {
  a: [2]u8
  x: []u8 = view(&a)
  len(x) - 2
}
`,
		TwinKind: Written,
		Vet:      "OAK-B0101",
		Front:    "OAK-B0101",
	},
	{
		Name:  "local-atomic",
		Group: First,
		Bare: `probe: (): u32 {
  x: Atomic[u32]
  atomic_load_relaxed(x)
}
`,
	},
	{
		Name:  "local-bool",
		Group: First,
		Bare: `probe: (): u32 {
  x: Bool
  x ? u32(1) | u32(0)
}
`,
		Twin: `probe: (): u32 {
  x: Bool = false
  x ? u32(1) | u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-f16",
		Group: First,
		Bare: `probe: (): u32 {
  x: f16
  f32(x) == 0.0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: f16 = 0.0
  f32(x) == 0.0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-f32",
		Group: First,
		Bare: `probe: (): u32 {
  x: f32
  x == 0.0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: f32 = 0.0
  x == 0.0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-f64",
		Group: First,
		Bare: `probe: (): u32 {
  x: f64
  x == 0.0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: f64 = 0.0
  x == 0.0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-function",
		Group: First,
		Bare: `probe: (): u32 {
  x: (u8) -> u8
  u32(7) - u32(7)
}
`,
		Vet:   "OAK-T0801",
		Front: "OAK-T0801",
	},
	{
		Name:  "local-generic-record",
		Group: First,
		Bare: `Box[T]: type = struct { v: T, n: u8 }
probe: (): u32 {
  x: Box[u32]
  x.v + u32(x.n)
}
`,
		Twin: `Box[T]: type = struct { v: T, n: u8 }
probe: (): u32 {
  x: Box[u32] = Box { v: 0, n: 0 }
  x.v + u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-record-of-a-generic-record",
		Group: First,
		Bare: `Box[T]: type = struct { v: T }
Pair[T]: type = struct { left: Box[T], right: Box[T] }
probe: (): u32 {
  x: Pair[u8]
  u32(x.left.v) + u32(x.right.v)
}
`,
		Twin: `Box[T]: type = struct { v: T }
Pair[T]: type = struct { left: Box[T], right: Box[T] }
probe: (): u32 {
  x: Pair[u8] = Pair { left: Box { v: 0 }, right: Box { v: 0 } }
  u32(x.left.v) + u32(x.right.v)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-record-of-a-generic-record-handing-on",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M] }
Outer[M: u8]: type = struct { t: Table[M], n: u8 }
probe: (): u32 {
  x: Outer[41]
  u32(u8_trunc_u64(x.t.slot)) + u32(x.n)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M] }
Outer[M: u8]: type = struct { t: Table[M], n: u8 }
probe: (): u32 {
  x: Outer[41] = Outer { t: Table { slot: Under[41](u64(0)) }, n: 0 }
  u32(u8_trunc_u64(x.t.slot)) + u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-record-read-beside-the-refinement",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
probe: (): u32 {
  x: Table[41]
  u32(x.n)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
probe: (): u32 {
  x: Table[41] = Table { slot: Under[41](u64(0)), n: 0 }
  u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-record-with-a-generic-refinement",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
probe: (): u32 {
  x: Table[41]
  u32(u8_trunc_u64(x.slot)) + u32(x.n)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
probe: (): u32 {
  x: Table[41] = Table { slot: Under[41](u64(0)), n: 0 }
  u32(u8_trunc_u64(x.slot)) + u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-record-with-a-length",
		Group: First,
		Bare: `Ring[T, N: u32]: type = struct { cells: [N]T, head: u32 }
probe: (): u32 {
  x: Ring[u8, 4]
  u32(x.cells[3]) + x.head
}
`,
		Twin: `Ring[T, N: u32]: type = struct { cells: [N]T, head: u32 }
probe: (): u32 {
  x: Ring[u8, 4] = Ring { cells: [0, 0, 0, 0], head: 0 }
  u32(x.cells[3]) + x.head
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-record-with-a-refinement",
		Group: First,
		Bare: `Small: type = u8 where value < 10
Box[T]: type = struct { s: Small, v: T }
probe: (): u32 {
  x: Box[u8]
  u32(x.s) + u32(x.v)
}
`,
		Twin: `Small: type = u8 where value < 10
Box[T]: type = struct { s: Small, v: T }
probe: (): u32 {
  x: Box[u8] = Box { s: Small(u8(0)), v: 0 }
  u32(x.s) + u32(x.v)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-record-with-a-written-generic-refinement",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[T]: type = struct { slot: Under[41], v: T }
probe: (): u32 {
  x: Table[u8]
  u32(u8_trunc_u64(x.slot)) + u32(x.v)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[T]: type = struct { slot: Under[41], v: T }
probe: (): u32 {
  x: Table[u8] = Table { slot: Under[41](u64(0)), v: 0 }
  u32(u8_trunc_u64(x.slot)) + u32(x.v)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-record-with-an-array-of-handed-on-refinements",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slots: [2]Under[M], n: u8 }
probe: (): u32 {
  x: Table[41]
  u32(u8_trunc_u64(x.slots[1])) + u32(x.n)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slots: [2]Under[M], n: u8 }
probe: (): u32 {
  x: Table[41] = Table { slots: [Under[41](u64(0)), Under[41](u64(0))], n: 0 }
  u32(u8_trunc_u64(x.slots[1])) + u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-refinement",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
probe: (): u32 {
  x: Under[41]
  u32(u8_trunc_u64(x))
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
probe: (): u32 {
  x: Under[41] = Under[41](u64(0))
  u32(u8_trunc_u64(x))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-sum",
		Group: First,
		Bare: `Maybe[T]: type =
  | Just: T
  | Nothing
probe: (): u32 {
  x: Maybe[u32]
  x ? | .Just(v) => v | .Nothing => u32(9)
}
`,
		Twin: `Maybe[T]: type =
  | Just: T
  | Nothing
probe: (): u32 {
  x: Maybe[u32] = .Just(0)
  x ? | .Just(v) => v | .Nothing => u32(9)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-generic-sum-of-a-generic-record",
		Group: First,
		Bare: `Box[T]: type = struct { v: T }
Maybe[T]: type =
  | Just: Box[T]
  | Nothing
probe: (): u32 {
  x: Maybe[u8]
  x ? | .Just(b) => u32(b.v) | .Nothing => u32(9)
}
`,
		Twin: `Box[T]: type = struct { v: T }
Maybe[T]: type =
  | Just: Box[T]
  | Nothing
probe: (): u32 {
  x: Maybe[u8] = .Just(Box { v: 0 })
  x ? | .Just(b) => u32(b.v) | .Nothing => u32(9)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-i64",
		Group: First,
		Bare: `probe: (): u32 {
  x: i64
  x == i64(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: i64 = 0
  x == i64(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-in-a-generic-function",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
zero_of[N: u8]: (): u64 {
  x: Under[N]
  x
}
probe: (): u32 = u32(u8_trunc_u64(zero_of[41]()))
`,
		Twin: `Under[L: u8]: type = u64 where value != L
zero_of[N: u8]: (): u64 {
  x: Under[N] = Under[N](u64(0))
  x
}
probe: (): u32 = u32(u8_trunc_u64(zero_of[41]()))
`,
		TwinKind: Written,
	},
	{
		Name:  "local-int",
		Group: First,
		Bare: `probe: (): u32 {
  x: int
  x == 0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: int = 0
  x == 0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-library-buffer",
		Group: First,
		Bare: `stream := import("stream")

probe: (): u32 {
  x: stream.CopyBuffer[4]
  u32(x.data[3])
}
`,
	},
	{
		Name:  "local-library-reader",
		Group: First,
		Bare: `bufio := import("bufio")

probe: (): u32 {
  x: bufio.LineReader[8]
  u32(x.data[7])
}
`,
	},
	{
		Name:  "local-library-record",
		Group: First,
		Bare: `stream := import("stream")

probe: (): u32 {
  x: stream.CopyBuffer[4]
  u32(x.data[3])
}
`,
	},
	{
		Name:  "local-of-a-loop",
		Group: First,
		Bare: `probe: (): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < 3 {
    x: u32
    x = x + 1
    total = total + x
    i = i + 1
  }
  total - 3
}
`,
		Twin: `probe: (): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < 3 {
    x: u32 = 0
    x = x + 1
    total = total + x
    i = i + 1
  }
  total - 3
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-of-a-type-parameter",
		Group: First,
		Bare: `zero_of[T]: (seed: T): T {
  x: T
  x
}
probe: (): u32 = zero_of[u32](u32(7))
`,
		Twin: `zero_of[T]: (seed: T): T {
  x: T = seed - seed
  x
}
probe: (): u32 = zero_of[u32](u32(7))
`,
		TwinKind: Written,
	},
	{
		Name:  "local-option",
		Group: First,
		Bare: `import(std)

probe: (): u32 {
  x: Option[u8]
  x ? | .Some(v) => u32(v) | .None => u32(9)
}
`,
		Twin: `import(std)

probe: (): u32 {
  x: Option[u8] = .Some(0)
  x ? | .Some(v) => u32(v) | .None => u32(9)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-ptr",
		Group: First,
		Bare: `probe: (): u32 {
  x: ptr
  x == 0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: ptr = 0
  x == 0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
		Vet:      "OAK-T1103",
		Front:    "OAK-T1103",
	},
	{
		Name:  "local-record",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: P
  u32(x.a) + x.b
}
`,
		Twin: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: P = P { a: 0, b: 0 }
  u32(x.a) + x.b
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-equal-to-zero",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: P
  y: P = P { a: 0, b: 0 }
  x == y ? u32(0) | u32(1)
}
`,
		Twin: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: P = P { a: 0, b: 0 }
  y: P = P { a: 0, b: 0 }
  x == y ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-of-a-loop",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < 3 {
    x: P
    x.b = x.b + 1
    total = total + x.b
    i = i + 1
  }
  total - 3
}
`,
		Twin: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < 3 {
    x: P = P { a: 0, b: 0 }
    x.b = x.b + 1
    total = total + x.b
    i = i + 1
  }
  total - 3
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-of-a-record",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
Q: type = struct { p: P, n: u8 }
probe: (): u32 {
  x: Q
  u32(x.p.a) + x.p.b + u32(x.n)
}
`,
		Twin: `P: type = struct { a: u8, b: u32 }
Q: type = struct { p: P, n: u8 }
probe: (): u32 {
  x: Q = Q { p: P { a: 0, b: 0 }, n: 0 }
  u32(x.p.a) + x.p.b + u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-of-atomics",
		Group: First,
		Bare: `R: type = struct { c: Atomic[u32], n: u8 }

probe: (): u32 {
  x: R
  u32(x.n) + atomic_load_relaxed(x.c)
}
`,
	},
	{
		Name:  "local-record-with-a-bool",
		Group: First,
		Bare: `R: type = struct { on: Bool, n: u8 }
probe: (): u32 {
  x: R
  u32(x.n) + (x.on ? u32(1) | u32(0))
}
`,
		Twin: `R: type = struct { on: Bool, n: u8 }
probe: (): u32 {
  x: R = R { on: false, n: 0 }
  u32(x.n) + (x.on ? u32(1) | u32(0))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-with-a-float",
		Group: First,
		Bare: `R: type = struct { f: f64, n: u8 }
probe: (): u32 {
  x: R
  u32(x.n) + (x.f == 0.0 ? u32(0) | u32(1))
}
`,
		Twin: `R: type = struct { f: f64, n: u8 }
probe: (): u32 {
  x: R = R { f: 0.0, n: 0 }
  u32(x.n) + (x.f == 0.0 ? u32(0) | u32(1))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-with-a-function",
		Group: First,
		Bare: `R: type = struct { f: (u8) -> u8, n: u8 }
probe: (): u32 {
  x: R
  u32(x.n)
}
`,
		Vet:   "OAK-T0801",
		Front: "OAK-T0801",
	},
	{
		Name:  "local-record-with-a-generic-refinement",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
R: type = struct { s: Under[41], n: u8 }
probe: (): u32 {
  x: R
  u32(u8_trunc_u64(x.s)) + u32(x.n)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
R: type = struct { s: Under[41], n: u8 }
probe: (): u32 {
  x: R = R { s: Under[41](u64(0)), n: 0 }
  u32(u8_trunc_u64(x.s)) + u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-with-a-refinement",
		Group: First,
		Bare: `Small: type = u8 where value < 10
R: type = struct { s: Small, n: u8 }
probe: (): u32 {
  x: R
  u32(x.s) + u32(x.n)
}
`,
		Twin: `Small: type = u8 where value < 10
R: type = struct { s: Small, n: u8 }
probe: (): u32 {
  x: R = R { s: Small(u8(0)), n: 0 }
  u32(x.s) + u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-with-a-string",
		Group: First,
		Bare: `R: type = struct { s: string, n: u8 }
probe: (): u32 {
  x: R
  u32(x.n)
}
`,
		Twin: `R: type = struct { s: string, n: u8 }
probe: (): u32 {
  x: R = R { s: "", n: 0 }
  u32(x.n)
}
`,
		TwinKind: Written,
		Vet:      "OAK-R0305",
		Front:    "OAK-B0109",
	},
	{
		Name:  "local-record-with-a-string-compared",
		Group: First,
		Bare: `R: type = struct { s: string, n: u8 }
probe: (): u32 {
  x: R
  x.s == "" ? u32(0) | u32(1)
}
`,
		Twin: `R: type = struct { s: string, n: u8 }
probe: (): u32 {
  x: R = R { s: "", n: 0 }
  x.s == "" ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
		Vet:      "OAK-R0305",
		Front:    "OAK-B0109",
	},
	{
		Name:  "local-record-with-a-sum",
		Group: First,
		Bare: `Color: type =
  | Red
  | Green
R: type = struct { c: Color, n: u8 }
probe: (): u32 {
  x: R
  u32(x.n) + (x.c ? | .Red => u32(0) | .Green => u32(1))
}
`,
		Twin: `Color: type =
  | Red
  | Green
R: type = struct { c: Color, n: u8 }
probe: (): u32 {
  x: R = R { c: .Red, n: 0 }
  u32(x.n) + (x.c ? | .Red => u32(0) | .Green => u32(1))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-with-a-view",
		Group: First,
		Bare: `R: type = struct { v: []u8, n: u8 }
probe: (): u32 {
  x: R
  u32(x.n)
}
`,
		Vet:   "OAK-B0109",
		Front: "OAK-B0109",
	},
	{
		Name:  "local-record-with-an-array",
		Group: First,
		Bare: `R: type = struct { cells: [4]u8, n: u8 }
probe: (): u32 {
  x: R
  u32(x.cells[3]) + u32(x.n)
}
`,
		Twin: `R: type = struct { cells: [4]u8, n: u8 }
probe: (): u32 {
  x: R = R { cells: [0, 0, 0, 0], n: 0 }
  u32(x.cells[3]) + u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-with-an-atomic",
		Group: First,
		Bare: `R: type = struct { c: Atomic[u32], n: u8 }
probe: (): u32 {
  x: R
  atomic_load_relaxed(x.c) + u32(x.n)
}
`,
	},
	{
		Name:  "local-record-with-an-option",
		Group: First,
		Bare: `import(std)

R: type = struct { o: Option[u8], n: u8 }
probe: (): u32 {
  x: R
  u32(x.n) + (x.o ? | .Some(v) => u32(v) | .None => u32(9))
}
`,
		Twin: `import(std)

R: type = struct { o: Option[u8], n: u8 }
probe: (): u32 {
  x: R = R { o: .Some(0), n: 0 }
  u32(x.n) + (x.o ? | .Some(v) => u32(v) | .None => u32(9))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-refinement",
		Group: First,
		Bare: `Small: type = u8 where value < 10
probe: (): u32 {
  x: Small
  u32(x)
}
`,
		Twin: `Small: type = u8 where value < 10
probe: (): u32 {
  x: Small = Small(u8(0))
  u32(x)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-refinement-of-a-record",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
Ok: type = P where value.a < 10

probe: (): u32 {
  x: Ok
  u32(x.a) + x.b
}
`,
		Vet:   "OAK-T0602 OAK-T1002 OAK-T1104",
		Front: "OAK-T0602 OAK-T1002 OAK-T1104",
	},
	{
		Name:  "local-rune",
		Group: First,
		Bare: `probe: (): u32 {
  x: rune
  u32(x)
}
`,
		Twin: `probe: (): u32 {
  x: rune = 0
  u32(x)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-floats",
		Group: First,
		Bare: `probe: (): u32 {
  x: simd.F32x4
  simd.extract_f32x4(x, u32(0)) == 0.0 ? u32(0) | u32(1)
}
`,
	},
	{
		Name:  "local-simd-words",
		Group: First,
		Bare: `probe: (): u32 {
  x: simd.U32x4
  simd.extract_u32x4(x, u32(3))
}
`,
		Vet:   "OAK-T0000",
		Front: "OAK-T0000",
	},
	{
		Name:  "local-span",
		Group: First,
		Bare: `probe: (): u32 {
  x: [*]u8
  len(x)
}
`,
	},
	{
		Name:  "local-string",
		Group: First,
		Bare: `probe: (): u32 {
  x: string
  len(x)
}
`,
		Twin: `probe: (): u32 {
  x: string = ""
  len(x)
}
`,
		TwinKind: Written,
		Vet:      "OAK-B0109",
		Front:    "OAK-B0109",
	},
	{
		Name:  "local-string-compared",
		Group: First,
		Bare: `probe: (): u32 {
  x: string
  x == "" ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: string = ""
  x == "" ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
		Vet:      "OAK-B0109",
		Front:    "OAK-B0109",
	},
	{
		Name:  "local-sum",
		Group: First,
		Bare: `Color: type =
  | Red
  | Green
probe: (): u32 {
  x: Color
  x ? | .Red => u32(0) | .Green => u32(1)
}
`,
		Twin: `Color: type =
  | Red
  | Green
probe: (): u32 {
  x: Color = .Red
  x ? | .Red => u32(0) | .Green => u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-sum-equal-to-its-first",
		Group: First,
		Bare: `Color: type =
  | Red
  | Green
probe: (): u32 {
  x: Color
  y: Color = .Red
  x == y ? u32(0) | u32(1)
}
`,
		Twin: `Color: type =
  | Red
  | Green
probe: (): u32 {
  x: Color = .Red
  y: Color = .Red
  x == y ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-sum-of-three",
		Group: First,
		Bare: `Tri: type =
  | A
  | B
  | C
probe: (): u32 {
  x: Tri
  x ? | .A => u32(0) | .B => u32(1) | .C => u32(2)
}
`,
		Twin: `Tri: type =
  | A
  | B
  | C
probe: (): u32 {
  x: Tri = .A
  x ? | .A => u32(0) | .B => u32(1) | .C => u32(2)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-sum-with-a-function-payload",
		Group: First,
		Bare: `Either: type =
  | Call: (u8) -> u8
  | No
probe: (): u32 {
  x: Either
  x ? | .Call(f) => u32(0) | .No => u32(9)
}
`,
		Vet:   "OAK-T0801",
		Front: "OAK-T0801",
	},
	{
		Name:  "local-sum-with-a-generic-refinement-payload",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Either: type =
  | Left: Under[41]
  | Right
probe: (): u32 {
  x: Either
  x ? | .Left(v) => u32(u8_trunc_u64(v)) | .Right => u32(9)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Either: type =
  | Left: Under[41]
  | Right
probe: (): u32 {
  x: Either = .Left(Under[41](u64(0)))
  x ? | .Left(v) => u32(u8_trunc_u64(v)) | .Right => u32(9)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-sum-with-a-payload",
		Group: First,
		Bare: `Shape: type =
  | Dot: u8
  | Line
probe: (): u32 {
  x: Shape
  x ? | .Dot(v) => u32(v) | .Line => u32(9)
}
`,
		Twin: `Shape: type =
  | Dot: u8
  | Line
probe: (): u32 {
  x: Shape = .Dot(0)
  x ? | .Dot(v) => u32(v) | .Line => u32(9)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-sum-with-a-record-payload",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
Either: type =
  | Left: P
  | Right
probe: (): u32 {
  x: Either
  x ? | .Left(p) => u32(p.a) + p.b | .Right => u32(9)
}
`,
		Twin: `P: type = struct { a: u8, b: u32 }
Either: type =
  | Left: P
  | Right
probe: (): u32 {
  x: Either = .Left(P { a: 0, b: 0 })
  x ? | .Left(p) => u32(p.a) + p.b | .Right => u32(9)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-sum-with-a-string-payload",
		Group: First,
		Bare: `Either: type =
  | Name: string
  | No
probe: (): u32 {
  x: Either
  x ? | .Name(s) => u32(0) | .No => u32(9)
}
`,
		Twin: `Either: type =
  | Name: string
  | No
probe: (): u32 {
  x: Either = .Name("")
  x ? | .Name(s) => u32(0) | .No => u32(9)
}
`,
		TwinKind: Written,
		Vet:      "OAK-B0109",
		Front:    "OAK-B0109",
	},
	{
		Name:  "local-sum-with-a-view-payload",
		Group: First,
		Bare: `Either: type =
  | Bytes: []u8
  | No
probe: (): u32 {
  x: Either
  x ? | .Bytes(v) => u32(0) | .No => u32(9)
}
`,
		Vet:   "OAK-B0109",
		Front: "OAK-B0109",
	},
	{
		Name:  "local-type-declared-in-a-body",
		Group: First,
		Bare: `probe: (): u32 {
  Q: type = struct { a: u8, b: u32 }
  x: Q
  u32(x.a) + x.b
}
`,
		Twin: `probe: (): u32 {
  Q: type = struct { a: u8, b: u32 }
  x: Q = Q { a: 0, b: 0 }
  u32(x.a) + x.b
}
`,
		TwinKind: Written,
		Vet:      "OAK-C0303",
	},
	{
		Name:  "local-u128",
		Group: First,
		Bare: `probe: (): u32 {
  x: u128
  x == u128(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: u128 = u128(0)
  x == u128(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-u128-in-a-record",
		Group: First,
		Bare: `R: type = struct { w: u128, n: u8 }

probe: (): u32 {
  x: R
  u32(x.n) + (x.w == u128(0) ? u32(0) | u32(1))
}
`,
	},
	{
		Name:  "local-u64",
		Group: First,
		Bare: `probe: (): u32 {
  x: u64
  x == u64(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: u64 = 0
  x == u64(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-u8",
		Group: First,
		Bare: `probe: (): u32 {
  x: u8
  u32(x)
}
`,
		Twin: `probe: (): u32 {
  x: u8 = 0
  u32(x)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-unit",
		Group: First,
		Bare: `probe: (): u32 {
  x: ()
  u32(7) - u32(7)
}
`,
		Vet: "OAK-C0302",
	},
	{
		Name:  "local-uptr",
		Group: First,
		Bare: `probe: (): u32 {
  x: uptr
  x == 0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: uptr = 0
  x == 0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-view",
		Group: First,
		Bare: `probe: (): u32 {
  x: []u8
  len(x)
}
`,
	},
	{
		Name:  "local-view-compared-by-length",
		Group: First,
		Bare: `probe: (): u32 {
  x: []u8
  len(x) == u32(0) ? u32(0) | u32(1)
}
`,
	},
	{
		Name:  "local-view-of-records",
		Group: First,
		Bare: `P: type = struct { a: u8, b: u32 }
probe: (): u32 {
  x: []P
  len(x)
}
`,
	},
	{
		Name:  "local-view-walked",
		Group: First,
		Bare: `total: (v: []u8): u32 {
  sum: u32 = 0
  i: u32 = 0
  while i < len(v) {
    sum = sum + u32(v[i])
    i = i + 1
  }
  sum
}
probe: (): u32 {
  x: []u8
  total(x)
}
`,
		Twin: `total: (v: []u8): u32 {
  sum: u32 = 0
  i: u32 = 0
  while i < len(v) {
    sum = sum + u32(v[i])
    i = i + 1
  }
  sum
}
probe: (): u32 {
  a: [1]u8
  total(view(&a)[0:0])
}
`,
		TwinKind: Written,
	},
	{
		Name:  "option-of-the-record-matched-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }

probe: (): u32 {
  x: Option[Table[41]]
  x ? | .Some(t) => u32(0) | _ => u32(1)
}
`,
		Vet:   "OAK-T1002",
		Front: "OAK-T1002",
	},
	{
		Name:  "record-assigned-after",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }

probe: (): u32 {
  x: Table[41]
  x.n = 5
  u32(x.n) - 5
}
`,
	},
	{
		Name:  "record-compared",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }

probe: (): u32 {
  x: Table[41]
  y: Table[41] = Table { slot: Under[41](u64(0)), n: 0 }
  x == y ? u32(0) | u32(1)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }

probe: (): u32 {
  x: Table[41] = Table { slot: Under[41](u64(0)), n: 0 }
  y: Table[41] = Table { slot: Under[41](u64(0)), n: 0 }
  x == y ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
		Vet:      "OAK-T0601",
		Front:    "OAK-T0601",
	},
	{
		Name:  "record-holding-the-record",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }

probe: (): u32 {
  x: Holder
  u32(x.n)
}
`,
	},
	{
		Name:  "record-passed",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }

same: (a: Table[41], b: Table[41]): Bool = a == b

probe: (): u32 {
  x: Table[41]
  same(x, Table { slot: Under[41](u64(0)), n: 0 }) ? u32(0) | u32(1)
}
`,
		Vet:   "OAK-T0601",
		Front: "OAK-T0601",
	},
	{
		Name:  "record-unequal",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }

probe: (): u32 {
  x: Table[41]
  y: Table[41] = Table { slot: Under[41](u64(0)), n: 0 }
  x != y ? u32(1) | u32(0)
}
`,
		Vet:   "OAK-T0601",
		Front: "OAK-T0601",
	},
	{
		Name:  "sum-of-a-holder-in-a-record-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
R: type = struct { e: Either, n: u8 }

probe: (): u32 {
  x: R
  x.e ? | .Left(h) => u32(0) | _ => u32(1)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
R: type = struct { e: Either, n: u8 }

probe: (): u32 {
  x: R = R { e: .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 }), n: 0 }
  x.e ? | .Left(h) => u32(0) | _ => u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-holder-in-an-array-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
probe: (): u32 {
  x: [2]Either
  x[1] ? | .Left(h) => u32(0) | _ => u32(1)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
probe: (): u32 {
  x: [2]Either = [.Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 }), .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })]
  x[1] ? | .Left(h) => u32(0) | _ => u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-holder-matched-in-full",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right

probe: (): u32 {
  x: Either
  x ? | .Left(h) => u32(0) | .Right => u32(1)
}
`,
	},
	{
		Name:  "sum-of-a-holder-matched-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right

probe: (): u32 {
  x: Either
  x ? | .Left(h) => u32(0) | _ => u32(1)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right

probe: (): u32 {
  x: Either = .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })
  x ? | .Left(h) => u32(0) | _ => u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-holder-never-read",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
ignore: (e: Either): u32 = u32(0)

probe: (): u32 {
  x: Either
  ignore(x)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
ignore: (e: Either): u32 = u32(0)

probe: (): u32 {
  x: Either = .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })
  ignore(x)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-holder-passed-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
side: (e: Either): u32 = e ? | .Left(h) => u32(0) | _ => u32(1)

probe: (): u32 {
  x: Either
  side(x)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
side: (e: Either): u32 = e ? | .Left(h) => u32(0) | _ => u32(1)

probe: (): u32 {
  x: Either = .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })
  side(x)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-holder-returned-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
make: (): Either {
  x: Either
  x
}

probe: (): u32 = make() ? | .Left(h) => u32(0) | _ => u32(1)
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
make: (): Either {
  x: Either = .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })
  x
}

probe: (): u32 = make() ? | .Left(h) => u32(0) | _ => u32(1)
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-holder-stored-then-matched",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
probe: (): u32 {
  x: Either
  x = .Right
  x ? | .Left(h) => u32(1) | _ => u32(0)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
probe: (): u32 {
  x: Either = .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })
  x = .Right
  x ? | .Left(h) => u32(1) | _ => u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-holder-with-a-binder-arm",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
probe: (): u32 {
  x: Either
  x ? | .Right => u32(1) | other => u32(0)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right
probe: (): u32 {
  x: Either = .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })
  x ? | .Right => u32(1) | other => u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-sum-of-a-holder-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Inner: type =
  | A: Holder
  | B
Outer: type =
  | Left: Inner
  | Right

probe: (): u32 {
  x: Outer
  x ? | .Left(i) => u32(0) | _ => u32(1)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Inner: type =
  | A: Holder
  | B
Outer: type =
  | Left: Inner
  | Right

probe: (): u32 {
  x: Outer = .Left(.A(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 }))
  x ? | .Left(i) => u32(0) | _ => u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-a-sum-of-the-record-with-a-nested-pattern",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Inner: type =
  | A: Table[41]
  | B
Outer: type =
  | Left: Inner
  | Right

probe: (): u32 {
  x: Outer
  x ? | .Left(.A(t)) => u32(0) | _ => u32(1)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Inner: type =
  | A: Table[41]
  | B
Outer: type =
  | Left: Inner
  | Right

probe: (): u32 {
  x: Outer = .Left(.A(Table { slot: Under[41](u64(0)), n: 0 }))
  x ? | .Left(.A(t)) => u32(0) | _ => u32(1)
}
`,
		TwinKind: Written,
		Vet:      "OAK-C0301",
	},
	{
		Name:  "sum-of-a-view-holder-matched-with-a-wildcard",
		Group: First,
		Bare: `Color: type =
  | Red
  | Green
Holder: type = struct { t: [2]Color, n: u8 }
Either: type =
  | Left: Holder
  | Right

probe: (): u32 {
  x: Either
  x ? | .Left(h) => u32(0) | _ => u32(1)
}
`,
	},
	{
		Name:  "sum-of-a-view-holder-payload-read",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Either: type =
  | Left: Table[41]
  | Right

count: (e: Either): u32 = e ? | .Left(t) => u32(1) | .Right => u32(0)

probe: (): u32 {
  x: Either
  y: Either = .Right
  count(x) + count(y) - 1
}
`,
	},
	{
		Name:  "sum-of-the-record-compared",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Either: type =
  | Left: Table[41]
  | Right

probe: (): u32 {
  x: Either
  y: Either = .Right
  x == y ? u32(1) | u32(0)
}
`,
		Vet:   "OAK-T0601",
		Front: "OAK-T0601",
	},
	{
		Name:  "sum-of-the-record-matched-in-full",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Either: type =
  | Left: Table[41]
  | Right

probe: (): u32 {
  x: Either
  x ? | .Left(t) => u32(0) | .Right => u32(1)
}
`,
	},
	{
		Name:  "sum-of-the-record-matched-with-a-wildcard",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Either: type =
  | Left: Table[41]
  | Right

probe: (): u32 {
  x: Either
  x ? | .Left(t) => u32(0) | _ => u32(1)
}
`,
		Twin: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Either: type =
  | Left: Table[41]
  | Right

probe: (): u32 {
  x: Either = .Left(Table { slot: Under[41](u64(0)), n: 0 })
  x ? | .Left(t) => u32(0) | _ => u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "sum-of-the-record-payload-read",
		Group: First,
		Bare: `Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Either: type =
  | Left: Table[41]
  | Right

probe: (): u32 {
  x: Either
  x ? | .Left(t) => u32(t.n) | .Right => u32(9)
}
`,
	},
	{
		Name:  "global-array-before-its-record",
		Group: Order,
		Bare: `x: [2]Pair

Pair: type = struct { a: u8, b: u8 }

probe: (): u32 = u32(x[1].a) + u32(x[0].b)
`,
		Twin: `Pair: type = struct { a: u8, b: u8 }

x: [2]Pair

probe: (): u32 = u32(x[1].a) + u32(x[0].b)
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-generic-record",
		Group: Order,
		Bare: `x: Box[u8]

Box[T]: type = struct { v: T, n: u8 }

probe: (): u32 = u32(x.v) + u32(x.n)
`,
		Twin: `Box[T]: type = struct { v: T, n: u8 }

x: Box[u8]

probe: (): u32 = u32(x.v) + u32(x.n)
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-generic-sum-with-a-wildcard",
		Group: Order,
		Bare: `x: Maybe[u8]

Maybe[T]: type =
  | Just: T
  | Nothing

probe: (): u32 {
  x ? | .Just(h) => u32(h) | _ => u32(1)
}
`,
		Twin: `Maybe[T]: type =
  | Just: T
  | Nothing

x: Maybe[u8]

probe: (): u32 {
  x ? | .Just(h) => u32(h) | _ => u32(1)
}
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-record",
		Group: Order,
		Bare: `x: Pair

Pair: type = struct { a: u8, b: u8 }

probe: (): u32 = u32(x.a) + u32(x.b)
`,
		Twin: `Pair: type = struct { a: u8, b: u8 }

x: Pair

probe: (): u32 = u32(x.a) + u32(x.b)
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-refinement",
		Group: Order,
		Bare: `x: Small

Small: type = u8 where value < 10

probe: (): u32 = u32(x)
`,
		Twin: `Small: type = u8 where value < 10

x: Small

probe: (): u32 = u32(x)
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-sum-compared",
		Group: Order,
		Bare: `x: Color

Color: type =
  | Red
  | Green

probe: (): u32 = x == .Red ? u32(0) | u32(1)
`,
		Twin: `Color: type =
  | Red
  | Green

x: Color

probe: (): u32 = x == .Red ? u32(0) | u32(1)
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-sum-matched-in-full",
		Group: Order,
		Bare: `x: Color

Color: type =
  | Red
  | Green

probe: (): u32 {
  x ? | .Red => u32(0) | .Green => u32(1)
}
`,
		Twin: `Color: type =
  | Red
  | Green

x: Color

probe: (): u32 {
  x ? | .Red => u32(0) | .Green => u32(1)
}
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-sum-never-matched",
		Group: Order,
		Bare: `x: Color

Color: type =
  | Red
  | Green

held: (c: Color): u32 = u32(0)

probe: (): u32 = held(x)
`,
		Twin: `Color: type =
  | Red
  | Green

x: Color

held: (c: Color): u32 = u32(0)

probe: (): u32 = held(x)
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-sum-unequal",
		Group: Order,
		Bare: `x: Color

Color: type =
  | Red
  | Green

probe: (): u32 = x != .Red ? u32(1) | u32(0)
`,
		Twin: `Color: type =
  | Red
  | Green

x: Color

probe: (): u32 = x != .Red ? u32(1) | u32(0)
`,
		TwinKind: Below,
	},
	{
		Name:  "global-before-its-sum-with-a-wildcard",
		Group: Order,
		Bare: `x: Either

Either: type =
  | Left: u8
  | Right

probe: (): u32 {
  x ? | .Left(h) => u32(h) | _ => u32(1)
}
`,
		Twin: `Either: type =
  | Left: u8
  | Right

x: Either

probe: (): u32 {
  x ? | .Left(h) => u32(h) | _ => u32(1)
}
`,
		TwinKind: Below,
	},
	{
		Name:  "global-record-before-a-field-s-record",
		Group: Order,
		Bare: `Outer: type = struct { p: Pair, n: u8 }

x: Outer

Pair: type = struct { a: u8, b: u8 }

probe: (): u32 = u32(x.p.a) + u32(x.n)
`,
		Twin: `Outer: type = struct { p: Pair, n: u8 }

Pair: type = struct { a: u8, b: u8 }

x: Outer

probe: (): u32 = u32(x.p.a) + u32(x.n)
`,
		TwinKind: Below,
	},
	{
		Name:  "local-before-its-record",
		Group: Order,
		Bare: `probe: (): u32 {
  x: Pair
  u32(x.a) + u32(x.b)
}

Pair: type = struct { a: u8, b: u8 }
`,
	},
	{
		Name:  "local-before-its-sum-with-a-wildcard",
		Group: Order,
		Bare: `probe: (): u32 {
  x: Either
  x ? | .Left(h) => u32(h) | _ => u32(1)
}

Either: type =
  | Left: u8
  | Right
`,
	},
	{
		Name:  "global-c-int32",
		Group: Kinds,
		Bare: `x: c.Int32

probe: (): u32 = i32(x) == i32(0) ? u32(0) | u32(1)
`,
		Twin: `x: c.Int32 = c.Int32(i32(0))

probe: (): u32 = i32(x) == i32(0) ? u32(0) | u32(1)
`,
		TwinKind: Written,
	},
	{
		Name:  "global-simd-vector",
		Group: Kinds,
		Bare: `x: simd.U32x4

probe: (): u32 = simd.any_u32x4(x) ? u32(1) | u32(0)
`,
	},
	{
		Name:  "global-span",
		Group: Kinds,
		Bare: `x: [*]u8

probe: (): u32 = u32(len(x))
`,
	},
	{
		Name:  "global-view-of-records",
		Group: Kinds,
		Bare: `P: type = struct { a: u8, b: u32 }
x: []P

probe: (): u32 = u32(len(x))
`,
	},
	{
		Name:  "local-anonymous-record",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: { a: u8, b: u8 }
  u32(x.a) + u32(x.b)
}
`,
		Twin: `probe: (): u32 {
  x: { a: u8, b: u8 } = { a: u8(0), b: u8(0) }
  u32(x.a) + u32(x.b)
}
`,
		TwinKind: Written,
		Vet:      "OAK-T0901",
	},
	{
		Name:  "local-any",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: any
  u32(0)
}
`,
		Vet:   "OAK-T0901",
		Front: "OAK-T0901",
	},
	{
		Name:  "local-array-of-c-uint8",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: [3]c.UInt8
  u32(u8(x[2]))
}
`,
		Twin: `probe: (): u32 {
  x: [3]c.UInt8 = [c.UInt8(u8(0)), c.UInt8(u8(0)), c.UInt8(u8(0))]
  u32(u8(x[2]))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-empty-structs",
		Group: Kinds,
		Bare: `E: type = struct { }
probe: (): u32 {
  x: [3]E
  u32(len(x)) - u32(3)
}
`,
		Vet: "OAK-T0901",
	},
	{
		Name:  "local-array-of-simd-vectors",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: [2]simd.U32x4
  simd.any_u32x4(x[1]) ? u32(1) | u32(0)
}
`,
		Twin: `probe: (): u32 {
  x: [2]simd.U32x4 = [simd.splat_u32x4(u32(0)), simd.splat_u32x4(u32(0))]
  simd.any_u32x4(x[1]) ? u32(1) | u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-array-of-units",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: [3]()
  u32(len(x)) - u32(3)
}
`,
		Vet: "OAK-C0302",
	},
	{
		Name:  "local-array-of-views",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: [2][]u8
  u32(len(x[1]))
}
`,
		Vet:   "OAK-B0109",
		Front: "OAK-B0109",
	},
	{
		Name:  "local-bf16",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: bf16
  f32(x) == 0.0 ? u32(0) | u32(1)
}
`,
	},
	{
		Name:  "local-byte",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: byte
  u32(u8(x))
}
`,
		Twin: `probe: (): u32 {
  x: byte = 0
  u32(u8(x))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-bool",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Bool
  u32(0)
}
`,
	},
	{
		Name:  "local-c-char",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Char
  u32(u8(x))
}
`,
		Twin: `probe: (): u32 {
  x: c.Char = c.Char(u8(0))
  u32(u8(x))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-double",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Double
  f64(x) == 0.0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: c.Double = c.Double(f64(0.0))
  f64(x) == 0.0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-float",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Float
  f32(x) == 0.0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: c.Float = c.Float(f32(0.0))
  f32(x) == 0.0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-int",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Int
  i32(x) == i32(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: c.Int = c.Int(i32(0))
  i32(x) == i32(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-int32",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Int32
  i32(x) == i32(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: c.Int32 = c.Int32(i32(0))
  i32(x) == i32(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-int32-compared",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Int32
  y: c.Int32
  x == y ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: c.Int32 = c.Int32(i32(0))
  y: c.Int32 = c.Int32(i32(0))
  x == y ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-int64",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Int64
  i64(x) == i64(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: c.Int64 = c.Int64(i64(0))
  i64(x) == i64(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-int8",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Int8
  i8(x) == i8(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: c.Int8 = c.Int8(i8(0))
  i8(x) == i8(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-long",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Long
  u32(0)
}
`,
	},
	{
		Name:  "local-c-ptr",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Ptr
  u32(0)
}
`,
	},
	{
		Name:  "local-c-ptr-compared",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Ptr
  y: c.Ptr
  x == y ? u32(0) | u32(1)
}
`,
	},
	{
		Name:  "local-c-size",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.Size
  u32(0)
}
`,
		Twin: `probe: (): u32 {
  x: c.Size = c.Size(u32(0))
  u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-string",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.String
  u32(0)
}
`,
	},
	{
		Name:  "local-c-uint",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.UInt
  u32(x)
}
`,
		Twin: `probe: (): u32 {
  x: c.UInt = c.UInt(u32(0))
  u32(x)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-uint64",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.UInt64
  u64(x) == u64(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: c.UInt64 = c.UInt64(u64(0))
  u64(x) == u64(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-uint8",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.UInt8
  u32(u8(x))
}
`,
		Twin: `probe: (): u32 {
  x: c.UInt8 = c.UInt8(u8(0))
  u32(u8(x))
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-c-ulong",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: c.ULong
  u32(0)
}
`,
	},
	{
		Name:  "local-composed-record",
		Group: Kinds,
		Bare: `Point2: type = { x: i32, y: i32 }
Point3: type = Point2 & { z: i32 }
probe: (): u32 {
  p: Point3
  p.x + p.y + p.z == i32(0) ? u32(0) | u32(1)
}
`,
		Twin: `Point2: type = { x: i32, y: i32 }
Point3: type = Point2 & { z: i32 }
probe: (): u32 {
  p: Point3 = Point3 { x: 0, y: 0, z: 0 }
  p.x + p.y + p.z == i32(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
		Vet:      "OAK-T0901",
	},
	{
		Name:  "local-composed-record-of-structs",
		Group: Kinds,
		Bare: `A: type = struct { x: u8 }
B: type = struct { y: u8 }
AB: type = A & B
probe: (): u32 {
  p: AB
  u32(p.x) + u32(p.y)
}
`,
		Twin: `A: type = struct { x: u8 }
B: type = struct { y: u8 }
AB: type = A & B
probe: (): u32 {
  p: AB = AB { x: 0, y: 0 }
  u32(p.x) + u32(p.y)
}
`,
		TwinKind: Written,
		Vet:      "OAK-T0901",
	},
	{
		Name:  "local-declared-shape",
		Group: Kinds,
		Bare: `P: type = { a: u8, b: u8 }
probe: (): u32 {
  x: P
  u32(x.a) + u32(x.b)
}
`,
		Twin: `P: type = { a: u8, b: u8 }
probe: (): u32 {
  x: P = P { a: u8(0), b: u8(0) }
  u32(x.a) + u32(x.b)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-empty-struct",
		Group: Kinds,
		Bare: `E: type = struct { }
probe: (): u32 {
  x: E
  u32(0)
}
`,
		Twin: `E: type = struct { }
probe: (): u32 {
  x: E = E { }
  u32(0)
}
`,
		TwinKind: Written,
		Vet:      "OAK-T0901",
	},
	{
		Name:  "local-extensible-record",
		Group: Kinds,
		Bare: `probe: (): u32 {
  p: { r | a: u8 }
  u32(0)
}
`,
		Vet: "OAK-T0901",
	},
	{
		Name:  "local-f8e4m3",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: f8e4m3
  f32(x) == 0.0 ? u32(0) | u32(1)
}
`,
	},
	{
		Name:  "local-f8e5m2",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: f8e5m2
  f32(x) == 0.0 ? u32(0) | u32(1)
}
`,
	},
	{
		Name:  "local-i16",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: i16
  x == i16(0) ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: i16 = 0
  x == i16(0) ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-in-a-match-arm",
		Group: Kinds,
		Bare: `Maybe[T]: type =
  | Just: T
  | Nothing
Pair: type = struct { a: u8, b: u8 }
pick: (o: Maybe[u8]): u32 {
  o ? | .Just(v) => u32(v) | .Nothing => {
    y: Pair
    u32(y.a) + u32(y.b)
  }
}
probe: (): u32 = pick(.Nothing)
`,
	},
	{
		Name:  "local-indexed-sum",
		Group: Kinds,
		Bare: `Expr[T]: type =
  | IntLit: i32 => Expr[i32]
  | BoolLit: Bool => Expr[Bool]
probe: (): u32 {
  x: Expr[i32]
  x ? | .IntLit(n) => (n == i32(0) ? u32(0) | u32(1))
}
`,
	},
	{
		Name:  "local-indexed-sum-with-a-wildcard",
		Group: Kinds,
		Bare: `Expr[T]: type =
  | IntLit: i32 => Expr[i32]
  | BoolLit: Bool => Expr[Bool]
probe: (): u32 {
  x: Expr[i32]
  x ? | .IntLit(n) => (n == i32(0) ? u32(0) | u32(1)) | _ => u32(2)
}
`,
	},
	{
		Name:  "local-phantom-instance",
		Group: Kinds,
		Bare: `Fresh: type = struct { }
Segment[S]: type = struct { id: u32 }
probe: (): u32 {
  x: Segment[Fresh]
  x.id
}
`,
		Twin: `Fresh: type = struct { }
Segment[S]: type = struct { id: u32 }
probe: (): u32 {
  x: Segment[Fresh] = Segment[Fresh] { id: u32(0) }
  x.id
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-record-with-a-c-int32",
		Group: Kinds,
		Bare: `R: type = struct { n: c.Int32, k: u8 }
probe: (): u32 {
  x: R
  u32(x.k) + (i32(x.n) == i32(0) ? u32(0) | u32(1))
}
`,
		Twin: `R: type = struct { n: c.Int32, k: u8 }
probe: (): u32 {
  x: R = R { n: c.Int32(i32(0)), k: u8(0) }
  u32(x.k) + (i32(x.n) == i32(0) ? u32(0) | u32(1))
}
`,
		TwinKind: Written,
		Vet:      "OAK-R0305",
	},
	{
		Name:  "local-record-with-a-simd-vector",
		Group: Kinds,
		Bare: `R: type = struct { v: simd.U32x4, n: u8 }
probe: (): u32 {
  x: R
  simd.any_u32x4(x.v) ? u32(1) | u32(x.n)
}
`,
		Twin: `R: type = struct { v: simd.U32x4, n: u8 }
probe: (): u32 {
  x: R = R { v: simd.splat_u32x4(u32(0)), n: u8(0) }
  simd.any_u32x4(x.v) ? u32(1) | u32(x.n)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-active",
		Group: Kinds,
		Bare: `probe: (): u32 {
  a: simd.Active
  simd.count(a)
}
`,
		Twin: `probe: (): u32 {
  a: simd.Active = simd.active_u8(u32(0))
  simd.count(a)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-f32x4",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: simd.F32x4
  simd.extract_f32x4(x, u32(0)) == 0.0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: simd.F32x4 = simd.splat_f32x4(f32(0.0))
  simd.extract_f32x4(x, u32(0)) == 0.0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-f64x2",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: simd.F64x2
  simd.extract_f64x2(x, u32(1)) == 0.0 ? u32(0) | u32(1)
}
`,
		Twin: `probe: (): u32 {
  x: simd.F64x2 = simd.splat_f64x2(f64(0.0))
  simd.extract_f64x2(x, u32(1)) == 0.0 ? u32(0) | u32(1)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-scalable-u32",
		Group: Kinds,
		Bare: `probe: (): u32 {
  a := simd.active_u32(u32(4))
  x: simd.ScalableU32
  simd.reduce_add_active_u32(x, a)
}
`,
		Twin: `probe: (): u32 {
  a := simd.active_u32(u32(4))
  x: simd.ScalableU32 = simd.splat_active_u32(u32(0), a)
  simd.reduce_add_active_u32(x, a)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-scalable-u8",
		Group: Kinds,
		Bare: `probe: (): u32 {
  a := simd.active_u8(u32(4))
  x: simd.ScalableU8
  simd.any_active_u8(x, a) ? u32(1) | u32(0)
}
`,
		Twin: `probe: (): u32 {
  a := simd.active_u8(u32(4))
  x: simd.ScalableU8 = simd.splat_active_u8(u8(0), a)
  simd.any_active_u8(x, a) ? u32(1) | u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-u16x8",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: simd.U16x8
  simd.any_u16x8(x) ? u32(1) | u32(0)
}
`,
		Twin: `probe: (): u32 {
  x: simd.U16x8 = simd.splat_u16x8(u16(0))
  simd.any_u16x8(x) ? u32(1) | u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-u32x4",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: simd.U32x4
  simd.any_u32x4(x) ? u32(1) | u32(0)
}
`,
		Twin: `probe: (): u32 {
  x: simd.U32x4 = simd.splat_u32x4(u32(0))
  simd.any_u32x4(x) ? u32(1) | u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-u64x2",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: simd.U64x2
  simd.all_u64x2(x) ? u32(1) | u32(0)
}
`,
		Twin: `probe: (): u32 {
  x: simd.U64x2 = simd.splat_u64x2(u64(0))
  simd.all_u64x2(x) ? u32(1) | u32(0)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-simd-u8x16",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: simd.U8x16
  simd.movemask_u8x16(x)
}
`,
		Twin: `probe: (): u32 {
  x: simd.U8x16 = simd.splat_u8x16(u8(0))
  simd.movemask_u8x16(x)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-span-stored-through",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: [*]u8
  u32(len(x))
}
`,
	},
	{
		Name:  "local-string-of-an-encoding",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: Str[Utf8]
  u32(0)
}
`,
		Vet:   "OAK-B0109",
		Front: "OAK-B0109",
	},
	{
		Name:  "local-sum-with-a-c-int32-payload",
		Group: Kinds,
		Bare: `S: type =
  | V: c.Int32
  | E
probe: (): u32 {
  x: S
  x ? | .V(v) => (i32(v) == i32(0) ? u32(0) | u32(1)) | _ => u32(2)
}
`,
		Twin: `S: type =
  | V: c.Int32
  | E
probe: (): u32 {
  x: S = S.V(c.Int32(i32(0)))
  x ? | .V(v) => (i32(v) == i32(0) ? u32(0) | u32(1)) | _ => u32(2)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-sum-with-a-simd-payload",
		Group: Kinds,
		Bare: `S: type =
  | V: simd.U32x4
  | E
probe: (): u32 {
  x: S
  x ? | .V(v) => (simd.any_u32x4(v) ? u32(1) | u32(0)) | _ => u32(2)
}
`,
		Twin: `S: type =
  | V: simd.U32x4
  | E
probe: (): u32 {
  x: S = S.V(simd.splat_u32x4(u32(0)))
  x ? | .V(v) => (simd.any_u32x4(v) ? u32(1) | u32(0)) | _ => u32(2)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-uint",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: uint
  u32(x)
}
`,
		Twin: `probe: (): u32 {
  x: uint = 0
  u32(x)
}
`,
		TwinKind: Written,
	},
	{
		Name:  "local-view-in-a-match-arm",
		Group: Kinds,
		Bare: `Maybe[T]: type =
  | Just: T
  | Nothing
pick: (o: Maybe[u8]): u32 {
  o ? | .Just(v) => u32(v) | .Nothing => {
    y: []u8
    len(y)
  }
}
probe: (): u32 = pick(.Nothing)
`,
	},
	{
		Name:  "local-view-indexed",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: []u8
  len(x) == 0 ? u32(0) | u32(x[0])
}
`,
	},
	{
		Name:  "local-view-of-views",
		Group: Kinds,
		Bare: `probe: (): u32 {
  x: [][]u8
  u32(len(x))
}
`,
		Vet:   "OAK-B0109",
		Front: "OAK-B0109",
	},
	{
		Name:  "sealed-element",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  pub probe: (): u32 {
    ks: [3]h.Key
    u32(u8_trunc_u64(h.hash(ks[1])))
  }
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h := import("main/fnv")
  pub probe: (): u32 {
    ks: [3]h.Key
    u32(u8_trunc_u64(h.hash(ks[1])))
  }
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
	},
	{
		Name:  "sealed-field-of-the-importing-record",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  Pair: type = struct { k: h.Key, n: u8 }
  pub probe: (): u32 {
    p: Pair
    u32(p.n)
  }
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h := import("main/fnv")
  Pair: type = struct { k: h.Key, n: u8 }
  pub probe: (): u32 {
    p: Pair
    u32(p.n)
  }
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
		Vet:      "OAK-R0305",
		Waits:    "the layout places no record of the importing package that holds a sealed import's type in a field, and whether such a record may be declared is a question for the owner (docs/spec/83-modules.md section 6.3)",
	},
	{
		Name:  "sealed-global",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  x: h.Key
  pub probe: (): u32 = u32(u8_trunc_u64(h.hash(x)))
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h := import("main/fnv")
  x: h.Key
  pub probe: (): u32 = u32(u8_trunc_u64(h.hash(x)))
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
	},
	{
		Name:  "sealed-local",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  pub probe: (): u32 {
    x: h.Key
    u32(u8_trunc_u64(h.hash(x)))
  }
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h := import("main/fnv")
  pub probe: (): u32 {
    x: h.Key
    u32(u8_trunc_u64(h.hash(x)))
  }
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
	},
	{
		Name:  "sealed-local-of-a-loop",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  pub probe: (): u32 {
    total: u32 = 0
    i: u32 = 0
    while i < 3 {
      x: h.Key
      total = total + u32(u8_trunc_u64(h.hash(x)))
      i = i + 1
    }
    total
  }
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h := import("main/fnv")
  pub probe: (): u32 {
    total: u32 = 0
    i: u32 = 0
    while i < 3 {
      x: h.Key
      total = total + u32(u8_trunc_u64(h.hash(x)))
      i = i + 1
    }
    total
  }
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
	},
	{
		Name:  "sealed-parameter",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  read_it: (k: h.Key): u32 = u32(u8_trunc_u64(h.hash(k)))
  pub probe: (): u32 {
    x: h.Key
    read_it(x)
  }
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h := import("main/fnv")
  read_it: (k: h.Key): u32 = u32(u8_trunc_u64(h.hash(k)))
  pub probe: (): u32 {
    x: h.Key
    read_it(x)
  }
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
	},
	{
		Name:  "sealed-payload-of-the-importing-sum",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  Either: type =
    | Left: h.Key
    | Right
  pub probe: (): u32 {
    e: Either
    e ? | .Left(k) => u32(0) | _ => u32(1)
  }
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h := import("main/fnv")
  Either: type =
    | Left: h.Key
    | Right
  pub probe: (): u32 {
    e: Either
    e ? | .Left(k) => u32(0) | _ => u32(1)
  }
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
		Waits:    "D112: `oak vet` accepts a sum of the importing package whose variant carries a sealed import's type, and the C compiler stops every build of it",
	},
	{
		Name:  "sealed-result",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  make_it: (): h.Key {
    x: h.Key
    x
  }
  pub probe: (): u32 {
    y := make_it()
    u32(u8_trunc_u64(h.hash(y)))
  }
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h := import("main/fnv")
  make_it: (): h.Key {
    x: h.Key
    x
  }
  pub probe: (): u32 {
    y := make_it()
    u32(u8_trunc_u64(h.hash(y)))
  }
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
	},
	{
		Name:  "sealed-sum",
		Group: Sealed,
		Bare: `module fnv {
  pub Key: type =
    | Empty
    | Full: u64
  pub hash: (k: Key): u64 = k ? | .Empty => u64(0) | .Full(v) => v + u64(1)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  pub probe: (): u32 {
    x: h.Key
    u32(u8_trunc_u64(h.hash(x)))
  }
}

probe: (): u32 = user.probe()
`,
		Twin: `module fnv {
  pub Key: type =
    | Empty
    | Full: u64
  pub hash: (k: Key): u64 = k ? | .Empty => u64(0) | .Full(v) => v + u64(1)
}

module user {
  h := import("main/fnv")
  pub probe: (): u32 {
    x: h.Key
    u32(u8_trunc_u64(h.hash(x)))
  }
}

probe: (): u32 = user.probe()
`,
		TwinKind: Plain,
	},
}
