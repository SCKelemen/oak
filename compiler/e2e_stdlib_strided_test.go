package compiler

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
)

// The strided package (stdlib/strided.oak): strided views as values. The oracle is a Go model that never computes a
// stride: it keeps every array materialized in row-major order and moves
// the data NumPy-style on every operation, so agreement element by element
// is agreement between "no data moves" and "all data moves".

// viewRef is a materialized array: a shape and its elements in row-major
// order. The elements are positions in the base buffer.
type viewRef struct {
	shape []int
	data  []uint32
}

// The error codes of the driver's `code` function, in declaration order of
// strided.Error.
const (
	viewOK = iota
	viewErrRank
	viewErrExtent
	viewErrAxis
	viewErrRange
	viewErrOverflow
	viewErrCount
	viewErrCopy
	viewErrBounds
)

func viewCount(shape []int) int {
	n := 1
	for _, d := range shape {
		n *= d
	}
	return n
}

// viewUnravel is the multi-index of flat position k in row-major order.
func viewUnravel(shape []int, k int) []int {
	index := make([]int, len(shape))
	for d := len(shape) - 1; d >= 0; d-- {
		index[d] = k % shape[d]
		k /= shape[d]
	}
	return index
}

func viewRavel(shape, index []int) int {
	k := 0
	for d := range shape {
		k = k*shape[d] + index[d]
	}
	return k
}

// permute copies the array with axis d of the result being axis p[d] of
// the source.
func (a viewRef) permute(p [4]int) (viewRef, int) {
	rank := len(a.shape)
	seen := make([]bool, rank)
	for d := 0; d < rank; d++ {
		if p[d] < 0 || p[d] >= rank || seen[p[d]] {
			return a, viewErrAxis
		}
		seen[p[d]] = true
	}
	shape := make([]int, rank)
	for d := range shape {
		shape[d] = a.shape[p[d]]
	}
	out := viewRef{shape: shape, data: make([]uint32, len(a.data))}
	for k := range out.data {
		index := viewUnravel(shape, k)
		source := make([]int, rank)
		for d := range index {
			source[p[d]] = index[d]
		}
		out.data[k] = a.data[viewRavel(a.shape, source)]
	}
	return out, viewOK
}

// expand copies the array with every axis of extent one repeated.
func (a viewRef) expand(dims [4]int) (viewRef, int) {
	rank := len(a.shape)
	for d := 0; d < rank; d++ {
		if dims[d] == 0 || (dims[d] != a.shape[d] && a.shape[d] != 1) {
			return a, viewErrExtent
		}
	}
	shape := append([]int(nil), dims[:rank]...)
	out := viewRef{shape: shape, data: make([]uint32, viewCount(shape))}
	for k := range out.data {
		index := viewUnravel(shape, k)
		for d := range index {
			if a.shape[d] == 1 {
				index[d] = 0
			}
		}
		out.data[k] = a.data[viewRavel(a.shape, index)]
	}
	return out, viewOK
}

// shrink copies the sub-block [lo, hi) along one axis.
func (a viewRef) shrink(axis, lo, hi int) (viewRef, int) {
	if axis >= len(a.shape) {
		return a, viewErrAxis
	}
	if lo >= hi || hi > a.shape[axis] {
		return a, viewErrRange
	}
	shape := append([]int(nil), a.shape...)
	shape[axis] = hi - lo
	out := viewRef{shape: shape, data: make([]uint32, viewCount(shape))}
	for k := range out.data {
		index := viewUnravel(shape, k)
		index[axis] += lo
		out.data[k] = a.data[viewRavel(a.shape, index)]
	}
	return out, viewOK
}

// viewAffine reports whether some single strided view with non-negative
// strides addresses exactly these elements in this shape: the offset is
// the first element, each stride the step to the unit index of its axis,
// and every element must agree with the affine map they define.
func viewAffine(shape []int, data []uint32) bool {
	strides := make([]int64, len(shape))
	for d := range shape {
		if shape[d] == 1 {
			continue
		}
		unit := make([]int, len(shape))
		unit[d] = 1
		strides[d] = int64(data[viewRavel(shape, unit)]) - int64(data[0])
		if strides[d] < 0 {
			return false
		}
	}
	for k := range data {
		at := int64(data[0])
		for d, i := range viewUnravel(shape, k) {
			at += int64(i) * strides[d]
		}
		if at != int64(data[k]) {
			return false
		}
	}
	return true
}

// reshape keeps the elements in row-major order under a new shape, as a
// copy always can; the view package may do it only when one strided view
// expresses the result, which viewAffine decides by brute force.
func (a viewRef) reshape(rank int, dims [4]int) (viewRef, int) {
	if rank < 1 || rank > 4 {
		return a, viewErrRank
	}
	for d := 0; d < rank; d++ {
		if dims[d] == 0 {
			return a, viewErrExtent
		}
	}
	shape := append([]int(nil), dims[:rank]...)
	if viewCount(shape) != len(a.data) {
		return a, viewErrCount
	}
	if !viewAffine(shape, a.data) {
		return a, viewErrCopy
	}
	return viewRef{shape: shape, data: a.data}, viewOK
}

// viewChain is one generated chain as the driver's tape reads it.
type viewChain struct {
	words []uint32
	text  []string
}

// viewRandomChain builds a base array and applies a random chain of
// movement operations to the reference, recording every operation with
// the outcome the reference expects (rejections included: a rejected
// operation leaves the array as it was) and the final elements.
func viewRandomChain(rng *rand.Rand) viewChain {
	rank := 1 + rng.IntN(4)
	var base [4]int
	for d := 0; d < 4; d++ {
		base[d] = 1 + rng.IntN(4)
		if rng.IntN(4) == 0 {
			base[d] = 1
		}
	}
	current := viewRef{shape: append([]int(nil), base[:rank]...)}
	current.data = make([]uint32, viewCount(current.shape))
	for i := range current.data {
		current.data[i] = uint32(i)
	}
	type step struct {
		op     int
		args   [5]int
		expect int
	}
	steps := []step{{op: 0, args: [5]int{rank, base[0], base[1], base[2], base[3]}}}
	text := []string{fmt.Sprintf("contiguous%v", current.shape)}
	for n := 1 + rng.IntN(7); n > 0; n-- {
		rank := len(current.shape)
		var s step
		var next viewRef
		switch rng.IntN(4) {
		case 0:
			s.op = 1
			p := rng.Perm(4)
			if rng.IntN(6) != 0 {
				// A permutation of the rank's axes; the rest is ignored.
				copy(p, rng.Perm(rank))
			}
			if rng.IntN(8) == 0 {
				p[rng.IntN(4)] = rng.IntN(6)
			}
			copy(s.args[:], p)
			next, s.expect = current.permute([4]int{p[0], p[1], p[2], p[3]})
		case 1:
			s.op = 2
			var dims [4]int
			for d := 0; d < 4; d++ {
				dims[d] = rng.IntN(5)
				if d < rank {
					dims[d] = current.shape[d]
					if current.shape[d] == 1 && rng.IntN(2) == 0 {
						dims[d] = 1 + rng.IntN(4)
					}
					if rng.IntN(12) == 0 {
						dims[d] = rng.IntN(5)
					}
				}
			}
			if viewCount(dims[:rank]) > 200 {
				dims = [4]int{}
				copy(dims[:], current.shape)
			}
			copy(s.args[:], dims[:])
			next, s.expect = current.expand(dims)
		case 2:
			s.op = 3
			axis := rng.IntN(rank)
			lo := rng.IntN(current.shape[axis])
			hi := lo + 1 + rng.IntN(current.shape[axis]-lo)
			switch rng.IntN(10) {
			case 0:
				axis = rank + rng.IntN(2)
			case 1:
				hi = lo
			case 2:
				hi = current.shape[axis] + 1 + rng.IntN(3)
			}
			s.args = [5]int{axis, lo, hi}
			next, s.expect = current.shrink(axis, lo, hi)
		default:
			s.op = 4
			// A random factorization of the count over a random rank, with
			// extent-one axes mixed in; sometimes a wrong count or rank.
			newRank := 1 + rng.IntN(4)
			var dims [4]int
			rest := len(current.data)
			for d := 0; d < newRank; d++ {
				dims[d] = 1
				if d == newRank-1 {
					dims[d] = rest
				} else if rng.IntN(3) != 0 {
					var divisors []int
					for f := 1; f <= rest; f++ {
						if rest%f == 0 {
							divisors = append(divisors, f)
						}
					}
					dims[d] = divisors[rng.IntN(len(divisors))]
				}
				rest /= dims[d]
			}
			for d := newRank; d < 4; d++ {
				dims[d] = rng.IntN(3)
			}
			switch rng.IntN(12) {
			case 0:
				dims[rng.IntN(newRank)]++
			case 1:
				dims[rng.IntN(newRank)] = 0
			case 2:
				newRank = 5 * rng.IntN(2)
			}
			s.args = [5]int{newRank, dims[0], dims[1], dims[2], dims[3]}
			next, s.expect = current.reshape(newRank, dims)
		}
		steps = append(steps, s)
		text = append(text, fmt.Sprintf("op%d%v -> %d %v", s.op, s.args, s.expect, next.shape))
		current = next
	}
	words := []uint32{uint32(len(steps))}
	for _, s := range steps {
		words = append(words, uint32(s.op))
		for _, a := range s.args {
			words = append(words, uint32(a))
		}
		words = append(words, uint32(s.expect))
	}
	words = append(words, uint32(len(current.shape)))
	for d := 0; d < 4; d++ {
		extent := 1
		if d < len(current.shape) {
			extent = current.shape[d]
		}
		words = append(words, uint32(extent))
	}
	// Contiguous means: the elements are positions 0, 1, 2, ... in order.
	contiguous := uint32(1)
	for i, x := range current.data {
		if x != uint32(i) {
			contiguous = 0
		}
	}
	words = append(words, contiguous, uint32(len(current.data)))
	words = append(words, current.data...)
	return viewChain{words: words, text: text}
}

// viewDriver interprets a tape of chains through the value operations and
// returns 0 when every chain
// agrees with the tape or the one-based number of the first chain that
// does not.
const viewDriver = `package main

sv := import("strided")

code: (e: sv.Error): u32 = e ?
  | .Rank => u32(1)
  | .Extent => u32(2)
  | .Axis => u32(3)
  | .Range => u32(4)
  | .Overflow => u32(5)
  | .Count => u32(6)
  | .Copy => u32(7)
  | .Bounds => u32(8)

status: (r: Result[sv.Strided, sv.Error]): u32 = r ?
  | .Ok(v) => u32(0)
  | .Err(reason) => code(reason)

value_or: (r: Result[sv.Strided, sv.Error], other: sv.Strided): sv.Strided = r ?
  | .Ok(v) => v
  | .Err(reason) => other

same: (a: sv.Strided, b: sv.Strided): Bool =
  a.rank == b.rank && a.s0 == b.s0 && a.s1 == b.s1 && a.s2 == b.s2 && a.s3 == b.s3 && a.t0 == b.t0 && a.t1 == b.t1 && a.t2 == b.t2 && a.t3 == b.t3 && a.offset == b.offset

apply: (v: sv.Strided, op: u32, a0: u32, a1: u32, a2: u32, a3: u32, a4: u32): Result[sv.Strided, sv.Error] {
  op == u32(0) ? { sv.contiguous(a0, a1, a2, a3, a4) } | {
    op == u32(1) ? { sv.permute(v, a0, a1, a2, a3) } | {
      op == u32(2) ? { sv.expand(v, a0, a1, a2, a3) } | {
        op == u32(3) ? { sv.shrink(v, a0, a1, a2) } | { sv.reshape(v, a0, a1, a2, a3, a4) }
      }
    }
  }
}

// run_chain interprets the chain at tape[at:] and returns the position
// after it, or 0 when anything disagrees.
run_chain: (tape: []u32, at: u32, data: []u32): u32 {
  ok: Bool = true
  none: sv.Strided = sv.Strided { rank: u32(0), s0: u32(0), s1: u32(0), s2: u32(0), s3: u32(0), t0: u32(0), t1: u32(0), t2: u32(0), t3: u32(0), offset: u32(0) }
  v: sv.Strided = none
  steps: u32 = tape[at]
  pos: u32 = at + u32(1)
  s: u32 = u32(0)
  while s < steps {
    op: u32 = tape[pos]
    made: Result[sv.Strided, sv.Error] = apply(v, op, tape[pos + u32(1)], tape[pos + u32(2)], tape[pos + u32(3)], tape[pos + u32(4)], tape[pos + u32(5)])
    ok = ok && status(made) == tape[pos + u32(6)]
    // A rejected operation leaves the view as it was.
    before: sv.Strided = v
    v = value_or(made, v)
    ok = ok && (status(made) == u32(0) || same(v, before))
    pos = pos + u32(7)
    s = s + u32(1)
  }
  ok = ok && v.rank == tape[pos] && v.s0 == tape[pos + u32(1)] && v.s1 == tape[pos + u32(2)] && v.s2 == tape[pos + u32(3)] && v.s3 == tape[pos + u32(4)]
  ok = ok && sv.shape_at(v, u32(0)) == v.s0 && sv.shape_at(v, u32(1)) == v.s1 && sv.shape_at(v, u32(2)) == v.s2 && sv.shape_at(v, u32(3)) == v.s3 && sv.shape_at(v, u32(4)) == u32(1)
  ok = ok && sv.stride_at(v, u32(0)) == v.t0 && sv.stride_at(v, u32(1)) == v.t1 && sv.stride_at(v, u32(2)) == v.t2 && sv.stride_at(v, u32(3)) == v.t3 && sv.stride_at(v, u32(9)) == u32(0)
  ok = ok && sv.is_contiguous(v) == (tape[pos + u32(5)] == u32(1))
  count: u32 = tape[pos + u32(6)]
  ok = ok && sv.numel(v) == count
  ok = ok && sv.required_len(v) <= len(data)
  like: sv.Strided = sv.contiguous_like(v)
  ok = ok && sv.same_shape(v, like) && sv.is_contiguous(like) && sv.numel(like) == count
  ok = ok && !sv.in_shape(v, v.s0, u32(0), u32(0), u32(0)) && !sv.in_shape(v, u32(0), u32(0), u32(0), v.s3)
  pos = pos + u32(7)
  k: u32 = u32(0)
  i0: u32 = u32(0)
  while i0 < v.s0 {
    i1: u32 = u32(0)
    while i1 < v.s1 {
      i2: u32 = u32(0)
      while i2 < v.s2 {
        i3: u32 = u32(0)
        while i3 < v.s3 {
          ok = ok && sv.in_shape(v, i0, i1, i2, i3) && k < count && data[sv.address(v, i0, i1, i2, i3)] == tape[pos + k]
          // The contiguous twin addresses position k.
          ok = ok && sv.address(like, i0, i1, i2, i3) == k
          k = k + u32(1)
          i3 = i3 + u32(1)
        }
        i2 = i2 + u32(1)
      }
      i1 = i1 + u32(1)
    }
    i0 = i0 + u32(1)
  }
  ok && k == count ? pos + count | u32(0)
}

main: (): i32 {
  tape: [%d]u32 = %s
  data: [256]u32
  i: u32 = u32(0)
  while i < u32(256) {
    data[i] = i
    i = i + u32(1)
  }
  failed: i32 = 0
  chain: i32 = 1
  at: u32 = u32(0)
  while at < u32(%d) && failed == 0 {
    next: u32 = run_chain(view(&tape), at, view(&data))
    next == u32(0) ? { failed = chain } | { at = next }
    chain = chain + 1
  }
  failed
}
`

// TestE2EStdlibStridedChainsMatchReference runs random chains of permute,
// expand, shrink and reshape — rejected operations included — and compares
// every element of every final view with the Go reference that moved the
// data.
func TestE2EStdlibStridedChainsMatchReference(t *testing.T) {
	rng := rand.New(rand.NewPCG(2026, 1129))
	const chains = 240
	var tape []uint32
	var texts [][]string
	outcomes := map[int]int{}
	for c := 0; c < chains; c++ {
		chain := viewRandomChain(rng)
		tape = append(tape, chain.words...)
		texts = append(texts, chain.text)
		for i := 0; i < int(chain.words[0]); i++ {
			outcomes[int(chain.words[1+7*i+6])]++
		}
	}
	// The corpus must exercise what it claims: accepted operations and
	// each kind of rejection a chain can produce.
	for _, want := range []int{viewOK, viewErrRank, viewErrExtent, viewErrAxis, viewErrRange, viewErrCount, viewErrCopy} {
		if outcomes[want] == 0 {
			t.Fatalf("the corpus has no operation with outcome %d: %v", want, outcomes)
		}
	}
	src := fmt.Sprintf(viewDriver, len(tape), oakU32Literal(tape), len(tape))
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal {
		t.Fatalf("the driver trapped")
	}
	if code != 0 {
		t.Fatalf("chain %d disagrees with the reference:\n%s", code, strings.Join(texts[code-1], "\n"))
	}
}

// viewFixedProgram holds the rejection paths, the overflow boundaries, and
// the tensor and shape bridges to hand-computed outcomes. It is
// run compiled and interpreted.
const viewFixedProgram = `package main

sv := import("strided")
t := import("tensor")
sh := import("shape")

code: (e: sv.Error): u32 = e ?
  | .Rank => u32(1)
  | .Extent => u32(2)
  | .Axis => u32(3)
  | .Range => u32(4)
  | .Overflow => u32(5)
  | .Count => u32(6)
  | .Copy => u32(7)
  | .Bounds => u32(8)

status: (r: Result[sv.Strided, sv.Error]): u32 = r ?
  | .Ok(v) => u32(0)
  | .Err(reason) => code(reason)

get: (r: Result[sv.Strided, sv.Error]): sv.Strided = r ?
  | .Ok(v) => v
  | .Err(reason) => sv.Strided { rank: u32(0), s0: u32(0), s1: u32(0), s2: u32(0), s3: u32(0), t0: u32(0), t1: u32(0), t2: u32(0), t3: u32(0), offset: u32(0) }

raw: (rank: u32, s0: u32, s1: u32, t0: u32, t1: u32, offset: u32): sv.Strided =
  sv.Strided { rank: rank, s0: s0, s1: s1, s2: u32(7), s3: u32(9), t0: t0, t1: t1, t2: u32(5), t3: u32(6), offset: offset }

main: (): i32 {
  // Ranks and extents.
  assert(status(sv.contiguous(u32(0), u32(1), u32(1), u32(1), u32(1))) == u32(1))
  assert(status(sv.contiguous(u32(5), u32(1), u32(1), u32(1), u32(1))) == u32(1))
  assert(status(sv.contiguous(u32(2), u32(3), u32(0), u32(1), u32(1))) == u32(2))
  // Extents beyond the rank are ignored, zero or not.
  assert(status(sv.contiguous(u32(2), u32(3), u32(4), u32(0), u32(0))) == u32(0))

  // The element count fits in u32 exactly up to 2^32 - 1.
  assert(status(sv.contiguous(u32(2), u32(65536), u32(65536), u32(1), u32(1))) == u32(5))
  assert(status(sv.contiguous(u32(4), u32(65536), u32(256), u32(256), u32(2))) == u32(5))
  assert(status(sv.contiguous(u32(4), u32(4294967295), u32(4294967295), u32(4294967295), u32(4294967295))) == u32(5))
  big: sv.Strided = get(sv.contiguous(u32(2), u32(65535), u32(65537), u32(1), u32(1)))
  assert(sv.numel(big) == u32(4294967295) && sv.required_len(big) == u32(4294967295))
  // The last element of the largest view is the last u32 position but one.
  assert(sv.address(big, u32(65534), u32(65536), u32(0), u32(0)) == u32(4294967294))
  assert(sv.is_contiguous(big) && big.t0 == u32(65537) && big.t1 == u32(1) && big.t2 == u32(0) && big.t3 == u32(0))

  // expand: only an extent of one grows; the count is bounded.
  one: sv.Strided = get(sv.contiguous(u32(2), u32(1), u32(1), u32(1), u32(1)))
  assert(status(sv.expand(one, u32(65536), u32(65536), u32(1), u32(1))) == u32(5))
  wide: sv.Strided = get(sv.expand(one, u32(65535), u32(65537), u32(1), u32(1)))
  assert(sv.numel(wide) == u32(4294967295) && sv.required_len(wide) == u32(1))
  assert(sv.address(wide, u32(65534), u32(65536), u32(0), u32(0)) == u32(0))
  assert(status(sv.expand(one, u32(0), u32(1), u32(1), u32(1))) == u32(2))
  grid: sv.Strided = get(sv.contiguous(u32(2), u32(3), u32(4), u32(1), u32(1)))
  assert(status(sv.expand(grid, u32(3), u32(5), u32(1), u32(1))) == u32(2))

  // permute, shrink, reshape, reduce_shape rejections.
  assert(status(sv.permute(grid, u32(0), u32(0), u32(2), u32(3))) == u32(3))
  assert(status(sv.permute(grid, u32(1), u32(2), u32(0), u32(3))) == u32(3))
  assert(status(sv.permute(grid, u32(4294967295), u32(0), u32(2), u32(3))) == u32(3))
  assert(status(sv.permute(grid, u32(1), u32(0), u32(77), u32(88))) == u32(0))
  assert(status(sv.shrink(grid, u32(2), u32(0), u32(1))) == u32(3))
  assert(status(sv.shrink(grid, u32(1), u32(2), u32(2))) == u32(4))
  assert(status(sv.shrink(grid, u32(1), u32(3), u32(5))) == u32(4))
  assert(status(sv.shrink(grid, u32(1), u32(3), u32(4))) == u32(0))
  assert(status(sv.reshape(grid, u32(0), u32(12), u32(1), u32(1), u32(1))) == u32(1))
  assert(status(sv.reshape(grid, u32(2), u32(0), u32(12), u32(1), u32(1))) == u32(2))
  assert(status(sv.reshape(grid, u32(2), u32(5), u32(2), u32(1), u32(1))) == u32(6))
  // A count that only agrees after wrapping is still a different count.
  assert(status(sv.reshape(grid, u32(3), u32(65536), u32(65536), u32(12), u32(1))) == u32(6))
  turned: sv.Strided = get(sv.permute(grid, u32(1), u32(0), u32(0), u32(0)))
  assert(!sv.is_contiguous(turned))
  assert(status(sv.reshape(turned, u32(1), u32(12), u32(1), u32(1), u32(1))) == u32(7))
  assert(status(sv.reshape(turned, u32(3), u32(4), u32(1), u32(3), u32(1))) == u32(0))
  assert(status(sv.reduce_shape(grid, u32(2))) == u32(3))
  reduced: sv.Strided = get(sv.reduce_shape(grid, u32(0)))
  assert(reduced.s0 == u32(1) && reduced.s1 == u32(4) && sv.is_contiguous(reduced) && sv.numel(reduced) == u32(4))

  // checked: a hand-written view against a buffer length; the fields
  // beyond the rank are normalized, whatever they held.
  assert(status(sv.checked(raw(u32(0), u32(2), u32(3), u32(3), u32(1), u32(0)), u32(6))) == u32(1))
  assert(status(sv.checked(raw(u32(2), u32(2), u32(0), u32(3), u32(1), u32(0)), u32(6))) == u32(2))
  assert(status(sv.checked(raw(u32(2), u32(2), u32(3), u32(3), u32(1), u32(0)), u32(5))) == u32(8))
  fit: sv.Strided = get(sv.checked(raw(u32(2), u32(2), u32(3), u32(3), u32(1), u32(0)), u32(6)))
  assert(fit.s2 == u32(1) && fit.s3 == u32(1) && fit.t2 == u32(0) && fit.t3 == u32(0) && sv.required_len(fit) == u32(6))
  assert(status(sv.checked(raw(u32(2), u32(2), u32(3), u32(3), u32(1), u32(1)), u32(6))) == u32(8))
  // Strides whose products leave u32, and u64 if summed carelessly.
  assert(status(sv.checked(raw(u32(2), u32(4294967295), u32(4294967295), u32(4294967295), u32(4294967295), u32(4294967295)), u32(4294967295))) == u32(5))
  assert(status(sv.checked(raw(u32(2), u32(65535), u32(65537), u32(4294967295), u32(4294967295), u32(4294967295)), u32(4294967295))) == u32(8))
  assert(status(sv.checked(raw(u32(2), u32(2), u32(2), u32(2147483648), u32(2147483647), u32(0)), u32(4294967295))) == u32(8))
  assert(status(sv.checked(raw(u32(2), u32(2), u32(2), u32(2147483647), u32(2147483647), u32(0)), u32(4294967295))) == u32(0))

  // The tensor bridge: a Tensor2 is a rank-2 view with its storage.
  xs: [6]f32 = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
  a: t.Tensor2 = t.tensor_of(view(&xs), 2, 3)
  av: sv.Strided = get(t.tensor_view(a))
  assert(av.rank == u32(2) && av.s0 == u32(2) && av.s1 == u32(3) && av.t0 == u32(3) && av.t1 == u32(1) && sv.is_contiguous(av))
  tv: sv.Strided = get(t.tensor_view(t.tensor_transpose(a)))
  pv: sv.Strided = get(sv.permute(av, u32(1), u32(0), u32(0), u32(0)))
  assert(tv.s0 == pv.s0 && tv.s1 == pv.s1 && tv.t0 == pv.t0 && tv.t1 == pv.t1 && tv.offset == pv.offset)
  // A shrink the tensor package does not spell: the last two columns.
  cols: t.Tensor2 = t.tensor_of_view(view(&xs), get(sv.shrink(av, u32(1), u32(1), u32(3))))
  assert(cols.rows == u32(2) && cols.cols == u32(2) && t.tensor_at(cols, 0, 0) == 2.0 && t.tensor_at(cols, 1, 1) == 6.0 && t.tensor_sum(cols) == 16.0)
  back: sv.Strided = get(t.tensor_view(cols))
  assert(back.offset == u32(1) && sv.required_len(back) == u32(6))
  empty: t.Tensor2 = t.tensor_of(view(&xs), 0, 3)
  assert(status(t.tensor_view(empty)) == u32(2))
  // The shape bridge: a Mat's rank and extents are its type's.
  m: sh.Mat[2, 3] = sh.mat_of[2, 3](view(&xs))
  mv: sv.Strided = get(sh.mat_view(m))
  assert(mv.rank == u32(2) && mv.s0 == u32(2) && mv.s1 == u32(3) && mv.t0 == u32(3) && mv.t1 == u32(1) && sv.is_contiguous(mv) && sv.required_len(mv) == u32(6))
  assert(mv.s0 == av.s0 && mv.s1 == av.s1 && mv.t0 == av.t0 && mv.t1 == av.t1 && mv.offset == av.offset)
  42
}
`

func TestE2EStdlibStridedRejectionsAndBoundaries(t *testing.T) {
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": viewFixedProgram})
	comp := New().WithPackageDir(root)
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, forbidden := range []string{"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED"} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("the strided package emitted forbidden %q", forbidden)
		}
	}
	if got := interpretModule(t, root); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	code, abnormal := buildPackageAndRun(t, comp)
	if abnormal || code != 42 {
		t.Fatalf("compiled view program exited (%d, abnormal=%v)", code, abnormal)
	}
}

// A view that does not fit its storage and a view of the wrong rank are
// programming errors at the tensor bridge: they trap rather than return.
func TestStdlibStridedTraps(t *testing.T) {
	for name, body := range map[string]string{
		"tensor of a view larger than the storage": `
  xs: [6]f32 = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
  big: sv.Strided = get(sv.contiguous(u32(2), u32(3), u32(3), u32(1), u32(1)))
  a: t.Tensor2 = t.tensor_of_view(view(&xs), big)
  i32_bits_u32(a.rows)`,
		"tensor of a rank-3 view": `
  xs: [6]f32 = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
  cube: sv.Strided = get(sv.contiguous(u32(3), u32(1), u32(2), u32(3), u32(1)))
  a: t.Tensor2 = t.tensor_of_view(view(&xs), cube)
  i32_bits_u32(a.rows)`,
	} {
		imports := "sv := import(\"strided\")\n"
		if strings.Contains(body, "t.") {
			imports += "t := import(\"tensor\")\n"
		}
		src := "package main\n\n" + imports + `
status: (r: Result[sv.Strided, sv.Error]): u32 = r ?
  | .Ok(v) => u32(0)
  | .Err(reason) => u32(1)

get: (r: Result[sv.Strided, sv.Error]): sv.Strided = r ?
  | .Ok(v) => v
  | .Err(reason) => sv.Strided { rank: u32(0), s0: u32(0), s1: u32(0), s2: u32(0), s3: u32(0), t0: u32(0), t1: u32(0), t2: u32(0), t3: u32(0), offset: u32(0) }

main: (): i32 = {` + body + "\n}\n"
		root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
		_, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
		if !abnormal {
			t.Fatalf("%s: must trap", name)
		}
	}
}
