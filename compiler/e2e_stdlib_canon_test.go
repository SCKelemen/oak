package compiler

import (
	"fmt"
	"math"
	"math/big"
	"math/rand/v2"
	"strings"
	"testing"
)

// The canon package (stdlib/canon.oak): the canonical order's rules lifted
// from the ml tensor compiler. The oracle for the rules is a Go
// transliteration over unbounded integers (math/big for the products), so
// it has no wrap to agree with by accident; the oracle for canonical_sum
// is the lane fold and the butterfly written out in Go's float32, and the
// package must also agree bit for bit with reduce.lanes, which it is
// defined as.

// canonMeasured are the values the two measured constants run with.
type canonMeasured struct{ tileGroups, splitThreads uint64 }

var canonPinned = canonMeasured{tileGroups: 128, splitThreads: 65536}

func canonLanesRule(extent uint64, outputs *big.Int, contiguous, wideRows bool) uint32 {
	byExtent := uint32(1)
	switch {
	case extent >= 256:
		byExtent = 32
	case extent >= 64:
		byExtent = 8
	case extent >= 16:
		byExtent = 4
	}
	atMost16 := outputs.Cmp(big.NewInt(16)) <= 0
	atLeast4096 := outputs.Cmp(big.NewInt(4096)) >= 0
	switch {
	case atMost16 && extent >= 512:
		return 256
	case wideRows && contiguous && atLeast4096 && extent >= 4096:
		return 256
	case !atLeast4096 && extent >= 512:
		return 32
	case !contiguous && atLeast4096:
		return 1
	}
	return byExtent
}

func canonTileRows(rows uint64) uint64 {
	switch {
	case rows <= 16:
		return 16
	case rows <= 32:
		return 32
	}
	return 64
}

func canonCeil(a, b uint64) uint64 { return (a + b - 1) / b }

// canonTiles is the exact tile count; it fits in uint64 for u32 extents.
func canonTiles(rows, cols uint64) uint64 {
	return canonCeil(rows, canonTileRows(rows)) * canonCeil(cols, 64)
}

func canonTileAble(rows, inner, cols uint64) bool {
	return rows*cols >= 4096 && rows >= 16 && inner >= 16
}

func canonProduct(values ...uint64) *big.Int {
	p := big.NewInt(1)
	for _, v := range values {
		p.Mul(p, new(big.Int).SetUint64(v))
	}
	return p
}

func canonTiled(rows, inner, cols uint64) bool {
	return canonTileAble(rows, inner, cols) && canonTiles(rows, cols) >= 16
}

func canonTiledSplit(rows, chunk, cols, splits uint64) bool {
	return canonTileAble(rows, chunk, cols) && canonProduct(canonTiles(rows, cols), splits).Cmp(big.NewInt(16)) >= 0
}

func canonSplits(rows, inner, cols uint64, bContiguous bool, m canonMeasured) uint32 {
	outputs := rows * cols
	tiled := canonTileAble(rows, inner, cols)
	want := uint64(1)
	switch {
	case tiled:
		want = canonCeil(m.tileGroups, canonTiles(rows, cols))
	case bContiguous || inner < 256 || outputs == 0:
	default:
		want = canonCeil(m.splitThreads, outputs)
	}
	floor := uint64(32)
	if tiled {
		floor = 64
	}
	for s := uint64(64); s >= 2; s /= 2 {
		if want >= s && inner%s == 0 && inner/s >= floor {
			return uint32(s)
		}
	}
	return 1
}

func canonSaturate(v uint64) uint32 {
	if v > math.MaxUint32 {
		return math.MaxUint32
	}
	return uint32(v)
}

func canonFlag(b bool) uint32 {
	if b {
		return 1
	}
	return 0
}

// canonRow is the nine answers for one row of inputs, in the driver's order.
func canonRow(a, b, c, d uint64, contiguous bool, m canonMeasured) [9]uint32 {
	lanes := uint32(1)
	if !canonTiled(a, b, c) {
		lanes = canonLanesRule(b, canonProduct(a, c), contiguous, false)
	}
	splitLanes := uint32(1)
	if !canonTiledSplit(a, b, c, d) {
		splitLanes = canonLanesRule(b, canonProduct(a, c, d), contiguous, false)
	}
	return [9]uint32{
		canonLanesRule(a, new(big.Int).SetUint64(b), contiguous, true),
		canonLanesRule(a, new(big.Int).SetUint64(b), contiguous, false),
		uint32(canonTileRows(a)),
		canonSaturate(canonTiles(a, c)),
		canonFlag(canonTiled(a, b, c)),
		canonFlag(canonTiledSplit(a, b, c, d)),
		lanes,
		splitLanes,
		canonSplits(a, b, c, contiguous, m),
	}
}

// canonInputs is the shape corpus: every threshold the rules compare
// against with its neighbors, the extremes where a u32 product wraps, and
// random shapes at every magnitude.
func canonInputs(rng *rand.Rand) [][5]uint32 {
	edges := []uint32{0, 1, 2, 15, 16, 17, 31, 32, 33, 48, 63, 64, 65, 127, 128, 255, 256, 257, 511, 512, 513, 768, 784,
		1024, 2048, 4095, 4096, 4097, 8192, 65535, 65536, 65537, 1 << 20, 1 << 24, 1<<31 - 1, 1 << 31, 1<<32 - 2, 1<<32 - 1}
	var rows [][5]uint32
	pick := func() uint32 {
		switch rng.IntN(4) {
		case 0:
			return edges[rng.IntN(len(edges))]
		case 1:
			return uint32(rng.IntN(5000))
		case 2:
			return uint32(1) << rng.IntN(32)
		}
		return rng.Uint32() >> rng.IntN(32)
	}
	// The shapes the ml design log names.
	for _, s := range [][4]uint32{{1, 4096, 768, 1}, {32, 768, 768, 2}, {128, 784, 128, 8}, {128, 784, 128, 16},
		{64, 1024, 64, 4}, {16, 64, 256, 1}, {65536, 65536, 65536, 65536}, {1 << 31, 512, 2, 3}, {4096, 4096, 4096, 64}} {
		rows = append(rows, [5]uint32{s[0], s[1], s[2], s[3], 0}, [5]uint32{s[0], s[1], s[2], s[3], 1})
	}
	for _, a := range edges {
		for _, b := range []uint32{0, 16, 17, 4095, 4096, 1<<32 - 1} {
			rows = append(rows, [5]uint32{a, b, pick(), pick(), uint32(rng.IntN(2))})
		}
	}
	for len(rows) < 900 {
		rows = append(rows, [5]uint32{pick(), pick(), pick(), pick(), uint32(rng.IntN(2))})
	}
	return rows
}

// canonRulesDriver runs every rule over the table and returns 0, or the
// one-based row of the first disagreement (capped below the exit range).
const canonRulesDriver = `package main

import("canon")

main: (): i32 {
  table: [%d]u32 = %s
  failed: u32 = u32(0)
  row: u32 = u32(0)
  while row < u32(%d) && failed == u32(0) {
    at: u32 = row * u32(14)
    a: u32 = table[at]
    b: u32 = table[at + u32(1)]
    c: u32 = table[at + u32(2)]
    d: u32 = table[at + u32(3)]
    contiguous: Bool = table[at + u32(4)] == u32(1)
    ok: Bool = canon.reduce_lanes(a, b, contiguous) == table[at + u32(5)]
    ok = ok && canon.matvec_lanes(a, b, contiguous) == table[at + u32(6)]
    ok = ok && canon.tile_rows(a) == table[at + u32(7)]
    ok = ok && canon.matmul_tiles(a, c) == table[at + u32(8)]
    ok = ok && canon.matmul_tiled(a, b, c) == (table[at + u32(9)] == u32(1))
    ok = ok && canon.matmul_tiled_split(a, b, c, d) == (table[at + u32(10)] == u32(1))
    ok = ok && canon.matmul_lanes(a, b, c, contiguous) == table[at + u32(11)]
    ok = ok && canon.matmul_split_lanes(a, b, c, d, contiguous) == table[at + u32(12)]
    ok = ok && canon.matmul_splits(a, b, c, contiguous) == table[at + u32(13)]
    !ok ? { failed = row + u32(1) }
    row = row + u32(1)
  }
  ok_constants: Bool = canon.WIDE_LANES == u32(256) && canon.MID_LANES == u32(32) && canon.TILE == u32(64) && canon.TILE_MIN_TILES == u32(16) && canon.TILE_MIN_ROWS == u32(16) && canon.TILE_GROUPS == u32(%d) && canon.SPLIT_THREADS == u32(%d)
  !ok_constants ? { failed = u32(250) }
  i32_bits_u32(failed > u32(249) ? u32(250) : failed == u32(0) ? u32(0) : u32(1) + (failed - u32(1)) %% u32(240))
}
`

func canonRulesProgram(inputs [][5]uint32, m canonMeasured) (string, [][9]uint32) {
	var table []uint32
	var answers [][9]uint32
	for _, in := range inputs {
		row := canonRow(uint64(in[0]), uint64(in[1]), uint64(in[2]), uint64(in[3]), in[4] == 1, m)
		answers = append(answers, row)
		table = append(table, in[:]...)
		table = append(table, row[:]...)
	}
	src := fmt.Sprintf(canonRulesDriver, len(table), oakU32Literal(table), len(inputs), m.tileGroups, m.splitThreads)
	// The driver was written with C-style conditionals for brevity; Oak
	// spells the alternative with a bar.
	src = strings.ReplaceAll(src, "u32(250) : failed", "u32(250) | failed")
	src = strings.ReplaceAll(src, "u32(0) : u32(1)", "u32(0) | u32(1)")
	return src, answers
}

// TestE2EStdlibCanonRulesMatchReference holds every rule to the unbounded
// Go transliteration on the shape corpus, with the pinned measured
// constants and with both at each end of their ranges (supplied through
// the environment, as a host would), compiled and, for the pinned run,
// interpreted.
func TestE2EStdlibCanonRulesMatchReference(t *testing.T) {
	inputs := canonInputs(rand.New(rand.NewPCG(56, 77)))
	// The corpus must reach every answer the rules can give.
	seenLanes, seenSplits := map[uint32]bool{}, map[uint32]bool{}
	for _, in := range inputs {
		row := canonRow(uint64(in[0]), uint64(in[1]), uint64(in[2]), uint64(in[3]), in[4] == 1, canonPinned)
		seenLanes[row[0]], seenLanes[row[6]], seenSplits[row[8]] = true, true, true
	}
	for _, want := range []uint32{1, 4, 8, 32, 256} {
		if !seenLanes[want] {
			t.Fatalf("the corpus never yields %d lanes", want)
		}
	}
	for _, want := range []uint32{1, 2, 4, 8, 16, 32, 64} {
		if !seenSplits[want] {
			t.Fatalf("the corpus never yields %d splits", want)
		}
	}
	for _, c := range []struct {
		name     string
		measured canonMeasured
		env      bool
	}{
		{"pinned", canonPinned, false},
		{"low", canonMeasured{tileGroups: 16, splitThreads: 4096}, true},
		{"high", canonMeasured{tileGroups: 1024, splitThreads: 1048576}, true},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Setenv("OAK_MEASURED_TILE_GROUPS", "")
			t.Setenv("OAK_MEASURED_SPLIT_THREADS", "")
			if c.env {
				t.Setenv("OAK_MEASURED_TILE_GROUPS", fmt.Sprint(c.measured.tileGroups))
				t.Setenv("OAK_MEASURED_SPLIT_THREADS", fmt.Sprint(c.measured.splitThreads))
			}
			src, answers := canonRulesProgram(inputs, c.measured)
			root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
			code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
			if abnormal {
				t.Fatal("the rules driver trapped")
			}
			if code != 0 {
				// The exit code names the row modulo 240; report every candidate.
				var candidates []string
				for i := code - 1; i < len(inputs); i += 240 {
					candidates = append(candidates, fmt.Sprintf("row %d inputs %v want %v", i+1, inputs[i], answers[i]))
				}
				t.Fatalf("exit %d: a rule disagrees with the reference at one of:\n%s", code, strings.Join(candidates, "\n"))
			}
			if !c.env {
				if got := interpretModule(t, root); got != 0 {
					t.Fatalf("interpreted: exit %d", got)
				}
			}
		})
	}
}

// A measured constant outside its declared range stops the program before
// any rule runs.
func TestStdlibCanonMeasuredRangeTraps(t *testing.T) {
	t.Setenv("OAK_MEASURED_TILE_GROUPS", "8")
	t.Setenv("OAK_MEASURED_SPLIT_THREADS", "")
	src := "package main\n\nimport(\"canon\")\n\nmain: (): i32 = i32_bits_u32(canon.matmul_splits(u32(64), u32(1024), u32(64), false))\n"
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if !abnormal && code == 4 {
		t.Fatalf("a TILE_GROUPS of 8 is outside 16..1024 and must stop the program; it ran and answered %d", code)
	}
	if !abnormal && code == 0 {
		t.Fatal("the program exited 0 with a measured constant out of range")
	}
}

// canonSum is the canonical order in Go's float32: element i into lane
// (i / run) % count in index order from zero, then the xor butterfly at
// offsets count/2 .. 1, every lane from the values before the round.
func canonSum(values []float32, count, run int) float32 {
	acc := make([]float32, count)
	for i, v := range values {
		lane := (i / run) % count
		acc[lane] = acc[lane] + v
	}
	for off := count / 2; off >= 1; off /= 2 {
		next := make([]float32, count)
		for l := range acc {
			next[l] = acc[l] + acc[l^off]
		}
		acc = next
	}
	return acc[0]
}

// canonSumDriver checks canonical_sum against the expected bits and
// against reduce.lanes over a local addition on every case of the table:
// (offset, length, count, run, bits).
const canonSumDriver = `package main

import("canon")
r := import("reduce")

add: (a: f32, b: f32): f32 laws { associative, commutative, identity(0.0) } = a + b

main: (): i32 {
  bits: [%d]u32 = %s
  cases: [%d]u32 = %s
  values: [%d]f32
  i: u32 = u32(0)
  while i < u32(%d) {
    values[i] = f32_bits_u32(bits[i])
    i = i + u32(1)
  }
  zero: f32 = 0.0
  failed: i32 = 0
  k: u32 = u32(0)
  while k < u32(%d) && failed == 0 {
    at: u32 = k * u32(5)
    lo: u32 = cases[at]
    n: u32 = cases[at + u32(1)]
    window: []f32 = view(&values)[lo:lo + n]
    got: f32 = canon.canonical_sum(window, cases[at + u32(2)], cases[at + u32(3)])
    same: f32 = r.lanes(window, zero, add, cases[at + u32(2)], cases[at + u32(3)])
    u32_bits_f32(got) != cases[at + u32(4)] || u32_bits_f32(same) != u32_bits_f32(got) ? { failed = i32_bits_u32(u32(1) + k %% u32(200)) }
    k = k + u32(1)
  }
  // One lane is the sequential sum; the empty view sums to zero.
  first: []f32 = view(&values)[u32(0):u32(64)]
  failed == 0 && u32_bits_f32(canon.canonical_sum(first, u32(1), u32(1))) != u32_bits_f32(r.left(first, zero, canon.plus)) ? { failed = 251 }
  none: []f32 = view(&values)[u32(0):u32(0)]
  failed == 0 && u32_bits_f32(canon.canonical_sum(none, u32(256), u32(4))) != u32(0) ? { failed = 252 }
  failed
}
`

// TestE2EStdlibCanonSumBitExact holds canonical_sum to the Go lane fold
// and butterfly, bit for bit, on a fixed corpus of float32 values chosen
// so that the grouping shows: magnitudes spread over forty binades with
// both signs, so nearly every addition rounds.
func TestE2EStdlibCanonSumBitExact(t *testing.T) {
	rng := rand.New(rand.NewPCG(4, 2026))
	values := make([]float32, 3000)
	for i := range values {
		mantissa := float32(rng.IntN(1<<24)) / (1 << 24)
		sign := float32(1)
		if rng.IntN(2) == 0 {
			sign = -1
		}
		values[i] = sign * (1 + mantissa) * float32(math.Ldexp(1, rng.IntN(40)-20))
	}
	bits := make([]uint32, len(values))
	for i, v := range values {
		bits[i] = math.Float32bits(v)
	}
	var cases []uint32
	distinct := map[uint32]bool{}
	n := 0
	for _, count := range []int{1, 2, 4, 8, 16, 32, 64, 128, 256} {
		for _, run := range []int{1, 3, 4, 7} {
			for _, length := range []int{0, 1, 5, 255, 256, 257, 512, 1000, 2048} {
				lo := rng.IntN(len(values) - length + 1)
				sum := canonSum(values[lo:lo+length], count, run)
				cases = append(cases, uint32(lo), uint32(length), uint32(count), uint32(run), math.Float32bits(sum))
				if length == 2048 {
					distinct[math.Float32bits(canonSum(values[:2048], count, run))] = true
				}
				n++
			}
		}
	}
	// The corpus must be one on which the grouping matters, or bit
	// agreement would say nothing about the order.
	if len(distinct) < 8 {
		t.Fatalf("only %d distinct sums over 36 groupings of one input: the corpus does not exercise the order", len(distinct))
	}
	src := fmt.Sprintf(canonSumDriver, len(bits), oakU32Literal(bits), len(cases), oakU32Literal(cases), len(values), len(values), n)
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 0 {
		t.Fatalf("exit=(%d, abnormal=%v): canonical_sum disagrees with the reference order (case k with 1 + k %% 200 == exit, or 251/252 for the one-lane and empty checks)", code, abnormal)
	}
}

// A lane count that is not a power of two up to 256, or a zero run, is a
// programming error and traps in reduce.lanes.
func TestStdlibCanonSumTraps(t *testing.T) {
	for name, call := range map[string]string{
		"three lanes":   "canon.canonical_sum(view(&xs), u32(3), u32(1))",
		"512 lanes":     "canon.canonical_sum(view(&xs), u32(512), u32(1))",
		"zero lanes":    "canon.canonical_sum(view(&xs), u32(0), u32(1))",
		"a run of zero": "canon.canonical_sum(view(&xs), u32(4), u32(0))",
	} {
		src := "package main\n\nimport(\"canon\")\n\nmain: (): i32 = {\n  xs: [4]f32 = [1.0, 2.0, 3.0, 4.0]\n  " + call + " == 10.0 ? 0 | 1\n}\n"
		root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
		_, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
		if !abnormal {
			t.Fatalf("%s: must trap", name)
		}
	}
}
