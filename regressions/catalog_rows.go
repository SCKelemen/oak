package regressions

// The operands of the catalog sweep (catalog/README.md, "The operands"):
// for a lane, the values at the edges of its type; for a vector, rows of
// lanes that are all zero, all one, all the largest value, all the top
// bit, and mixes of the edge values in which every lane differs from its
// neighbors, so that a lane taken from the wrong place is seen.

// boundaryIntegers are the edge values of an unsigned lane: zero, one,
// two, the largest value and the one below it, the top bit and the values
// on both sides of it, and the two alternating patterns.
func boundaryIntegers(width int) []uint64 {
	mask := ^uint64(0)
	if width < 64 {
		mask = 1<<width - 1
	}
	top := uint64(1) << (width - 1)
	return []uint64{0, 1, 2, mask, mask - 1, top, top - 1, top + 1, 0x5555555555555555 & mask, 0xaaaaaaaaaaaaaaaa & mask}
}

// oneHot are the values with one bit set, from the lowest to the highest.
func oneHot(width int) []uint64 {
	values := make([]uint64, width)
	for i := range values {
		values[i] = 1 << i
	}
	return values
}

// uniform is a row whose lanes all hold one value.
func uniform(lanes int, value uint64) []uint64 {
	row := make([]uint64, lanes)
	for i := range row {
		row[i] = value
	}
	return row
}

// cycle is a row whose lane i holds values[(start+i) mod len(values)].
func cycle(lanes int, values []uint64, start int) []uint64 {
	row := make([]uint64, lanes)
	for i := range row {
		row[i] = values[(start+i)%len(values)]
	}
	return row
}

// except is a row whose lanes hold rest, but for lane at, which holds
// value.
func except(lanes, at int, value, rest uint64) []uint64 {
	row := uniform(lanes, rest)
	row[at] = value
	return row
}

// distinct are length lanes that all differ where the width allows: the
// lane at index i is a multiple of an odd number plus i, so a load or a
// store at the wrong offset moves every lane.
func distinct(width, length int, seed uint64) []uint64 {
	mask := ^uint64(0)
	if width < 64 {
		mask = 1<<width - 1
	}
	lanes := make([]uint64, length)
	for i := range lanes {
		lanes[i] = (seed + uint64(i)*0x9e3779b97f4a7c15>>(64-width) + uint64(i)) & mask
	}
	return lanes
}

// integerRows are the rows of a one-operand pass over an integer vector:
// the four uniform rows, mixes of the edge values that between them hold
// every edge value in every position of a short vector, and for each lane
// a row in which only that lane is set, only its top bit, only its low
// bit, and every lane but it. The reductions and the mask of top bits are
// then asked about each lane by itself.
func integerRows(s catalogShape) [][]uint64 {
	edges := boundaryIntegers(s.Bits)
	mask, top := s.mask(), uint64(1)<<(s.Bits-1)
	rows := [][]uint64{uniform(s.Lanes, 0), uniform(s.Lanes, 1), uniform(s.Lanes, mask), uniform(s.Lanes, top)}
	for start := 0; start < len(edges); start += min(s.Lanes, 3) {
		rows = append(rows, cycle(s.Lanes, edges, start))
	}
	for at := range s.Lanes {
		rows = append(rows, except(s.Lanes, at, mask, 0), except(s.Lanes, at, top, 0), except(s.Lanes, at, 1, 0), except(s.Lanes, at, 0, mask))
	}
	return rows
}

// pack lays tuples of operands out as rows of lanes: operand k of tuple t
// is lane t mod lanes of row t / lanes of table k. The last row is filled
// from the first tuples.
func pack(lanes int, tuples [][]uint64) [][][]uint64 {
	operands := len(tuples[0])
	rows := (len(tuples) + lanes - 1) / lanes
	tables := make([][][]uint64, operands)
	for k := range tables {
		tables[k] = make([][]uint64, rows)
		for r := range rows {
			tables[k][r] = make([]uint64, lanes)
			for lane := range lanes {
				tables[k][r][lane] = tuples[(r*lanes+lane)%len(tuples)][k]
			}
		}
	}
	return tables
}

// product is every tuple of one value from each list, the last list
// varying fastest.
func product(lists ...[]uint64) [][]uint64 {
	tuples := [][]uint64{nil}
	for _, list := range lists {
		var next [][]uint64
		for _, tuple := range tuples {
			for _, value := range list {
				next = append(next, append(append([]uint64(nil), tuple...), value))
			}
		}
		tuples = next
	}
	return tuples
}

// integerPairs are the rows of a two-operand pass over an integer vector,
// as two tables: every pair of the four uniform rows, then every pair of
// the edge values, lane by lane.
func integerPairs(s catalogShape) (x, y [][]uint64) {
	top := uint64(1) << (s.Bits - 1)
	whole := []uint64{0, 1, s.mask(), top}
	for _, a := range whole {
		for _, b := range whole {
			x, y = append(x, uniform(s.Lanes, a)), append(y, uniform(s.Lanes, b))
		}
	}
	edges := boundaryIntegers(s.Bits)
	packed := pack(s.Lanes, product(edges, edges))
	return append(x, packed[0]...), append(y, packed[1]...)
}

// A floating-point edge value is a bit pattern of its format.
func (f floatFormat) pattern(negative bool, exponent int, fraction uint64) uint64 {
	pattern := uint64(exponent)<<f.fraction | fraction
	if negative {
		pattern |= f.sign()
	}
	return pattern
}

// bias is the exponent field of one.
func (f floatFormat) bias() int { return 1<<(f.exponent-1) - 1 }

// The named values of a format.
func (f floatFormat) one() uint64           { return f.pattern(false, f.bias(), 0) }
func (f floatFormat) half() uint64          { return f.pattern(false, f.bias()-1, 0) }
func (f floatFormat) two() uint64           { return f.pattern(false, f.bias()+1, 0) }
func (f floatFormat) three() uint64         { return f.pattern(false, f.bias()+1, 1<<(f.fraction-1)) }
func (f floatFormat) oneAndHalf() uint64    { return f.pattern(false, f.bias(), 1<<(f.fraction-1)) }
func (f floatFormat) aboveOne() uint64      { return f.pattern(false, f.bias(), 1) }
func (f floatFormat) belowOne() uint64      { return f.pattern(false, f.bias()-1, 1<<f.fraction-1) }
func (f floatFormat) largest() uint64       { return f.pattern(false, 1<<f.exponent-2, 1<<f.fraction-1) }
func (f floatFormat) smallest() uint64      { return 1 }
func (f floatFormat) leastNormal() uint64   { return f.pattern(false, 1, 0) }
func (f floatFormat) mostSubnormal() uint64 { return 1<<f.fraction - 1 }

// signaling is a signaling NaN with a payload.
func (f floatFormat) signaling() uint64 {
	return f.pattern(false, 1<<f.exponent-1, 1<<(f.fraction-2))
}

// payload is a quiet NaN with a payload and its sign set.
func (f floatFormat) payload() uint64 { return f.quiet() | f.sign() | 0x12345 }

// power is two to the n as a pattern, for n within the normal range.
func (f floatFormat) power(n int) uint64 { return f.pattern(false, f.bias()+n, 0) }

// boundaryFloats are the edge values of a floating-point lane: both
// zeros, one and its negation, both infinities, the largest finite value,
// the smallest subnormal value of both signs, the smallest normal value,
// a quiet and a signaling NaN, and values whose sums, products and
// quotients round: one and a half, the value above one, three, a half.
func boundaryFloats(f floatFormat) []uint64 {
	return []uint64{
		0, f.sign(), f.one(), f.negate(f.one()), f.infinity(false), f.infinity(true), f.largest(),
		f.smallest(), f.negate(f.smallest()), f.leastNormal(), f.quiet(), f.signaling(),
		f.oneAndHalf(), f.aboveOne(), f.three(), f.half(),
	}
}

// moreFloats are edge values a one-operand pass adds to boundaryFloats:
// the negations that are not there, the largest subnormal value, a NaN
// with a payload and its sign set, a signaling NaN with its sign set, and
// squares and values between them.
func moreFloats(f floatFormat) []uint64 {
	return []uint64{
		f.negate(f.largest()), f.negate(f.leastNormal()), f.mostSubnormal(), f.negate(f.mostSubnormal()),
		f.payload(), f.negate(f.signaling()), f.two(), f.negate(f.two()), f.power(2), f.power(-2),
		f.belowOne(), f.negate(f.aboveOne()), f.negate(f.three()), f.power(f.fraction + 1),
	}
}

// floatRows are the rows of a one-operand pass over a floating-point
// vector: every edge value in every lane.
func floatRows(s catalogShape) [][]uint64 {
	f := s.format()
	edges := append(boundaryFloats(f), moreFloats(f)...)
	var rows [][]uint64
	for start := range s.Lanes {
		for at := 0; at < len(edges); at += s.Lanes {
			rows = append(rows, cycle(s.Lanes, edges, at+start))
		}
	}
	return rows
}

// floatPairs are the rows of a two-operand pass over a floating-point
// vector: every pair of the edge values, lane by lane.
func floatPairs(s catalogShape) (x, y [][]uint64) {
	edges := boundaryFloats(s.format())
	packed := pack(s.Lanes, product(edges, edges))
	return packed[0], packed[1]
}

// fusedTriples are the operands of `fma`: every triple of six edge values,
// then the triples that tell one rounding from two, and a NaN in each
// place.
func fusedTriples(f floatFormat) [][]uint64 {
	few := []uint64{0, f.sign(), f.one(), f.negate(f.one()), f.infinity(false), f.largest()}
	triples := product(few, few, few)
	// (1 + u)^2 - (1 + 2u) is u^2, and zero when the product is rounded
	// first.
	aboveTwice := f.pattern(true, f.bias(), 2)
	return append(triples,
		[]uint64{f.aboveOne(), f.aboveOne(), aboveTwice},
		// (1 + u)(1 - u/2) - 1 is u/2 - u^2/2, and u/2 rounded first.
		[]uint64{f.aboveOne(), f.belowOne(), f.negate(f.one())},
		// The largest value doubled and taken back: finite in one
		// rounding, an infinity in two.
		[]uint64{f.largest(), f.two(), f.negate(f.largest())},
		// Half the smallest value and the smallest value: a tie that
		// rounds to two of them in one rounding, and to one in two.
		[]uint64{f.smallest(), f.half(), f.smallest()},
		// Products that underflow: the zero has the product's sign.
		[]uint64{f.leastNormal(), f.leastNormal(), f.sign()},
		[]uint64{f.negate(f.leastNormal()), f.leastNormal(), 0},
		[]uint64{f.three(), f.oneAndHalf(), f.half()},
		[]uint64{f.quiet(), f.one(), f.one()},
		[]uint64{f.one(), f.signaling(), f.one()},
		[]uint64{f.one(), f.one(), f.payload()},
		[]uint64{f.infinity(false), f.one(), f.infinity(true)},
		[]uint64{f.infinity(true), f.negate(f.one()), f.infinity(true)},
	)
}

// sumRows are the rows of the pairwise sum of a floating-point vector:
// rows whose sum depends on the grouping, rows of zeros of both signs,
// rows that overflow and that cancel infinities, and every edge value
// beside every other.
func sumRows(s catalogShape) [][]uint64 {
	f := s.format()
	big, tie := f.power(f.fraction*4), f.power(-f.fraction-1)
	edges := boundaryFloats(f)
	// Each pair of edge values in two lanes that are summed together: the
	// packed rows hold a pair's first value, and its second goes beside it.
	packed := pack(s.Lanes, product(edges, edges))
	rows, second := packed[0], packed[1]
	for r := range rows {
		for lane := 1; lane < s.Lanes; lane += 2 {
			rows[r][lane] = second[r][lane-1]
		}
	}
	if s.Lanes == 2 {
		return append(rows,
			[]uint64{f.one(), tie}, []uint64{tie, tie}, []uint64{big, f.negate(big)}, []uint64{f.sign(), f.sign()},
			[]uint64{f.largest(), f.largest()}, []uint64{f.mostSubnormal(), f.smallest()})
	}
	return append(rows,
		// (1 + big) + (-big + 1) is zero; summed in order it is one.
		[]uint64{f.one(), big, f.negate(big), f.one()},
		[]uint64{big, f.negate(big), f.one(), f.one()},
		// Ties of the sum of each pair, and of the pairs.
		[]uint64{f.one(), tie, tie, 0},
		[]uint64{tie, tie, f.one(), 0},
		[]uint64{f.one(), tie, f.one(), tie},
		[]uint64{f.sign(), f.sign(), f.sign(), f.sign()},
		[]uint64{0, f.sign(), f.sign(), f.sign()},
		[]uint64{f.sign(), f.sign(), 0, f.sign()},
		[]uint64{f.largest(), f.largest(), f.largest(), f.largest()},
		[]uint64{f.largest(), f.largest(), f.negate(f.largest()), f.negate(f.largest())},
		[]uint64{f.infinity(false), f.one(), f.infinity(true), f.one()},
		[]uint64{f.smallest(), f.smallest(), f.smallest(), f.smallest()},
		[]uint64{f.mostSubnormal(), f.smallest(), f.leastNormal(), f.negate(f.leastNormal())},
	)
}

// wordOperands are the operands of a scalar instruction function of one
// operand: the edge values, every value with one bit set, and patterns
// whose bytes and bits all differ.
func wordOperands(width int) []uint64 {
	mask := ^uint64(0)
	if width < 64 {
		mask = 1<<width - 1
	}
	values := append(boundaryIntegers(width), oneHot(width)...)
	return append(values, 0x0123456789abcdef&mask, 0xfedcba9876543210&mask, 0x00ff00ff00ff00ff&mask, 0x8000000000000001&mask|1<<(width-1), 0xdeadbeefcafef00d&mask)
}

// rotationOperands are the operands of a rotation, as pairs: values whose
// bits tell every rotation apart, at the counts zero, one, the width less
// one, the width, the width plus one, twice the width less one, twice the
// width, and the largest count the type holds.
func rotationOperands(width int) [][]uint64 {
	mask := ^uint64(0)
	if width < 64 {
		mask = 1<<width - 1
	}
	w := uint64(width)
	values := []uint64{1, 1 << (width - 1), 0x8000000000000001&mask | 1<<(width-1), 0x0123456789abcdef & mask, mask, 0}
	counts := []uint64{0, 1, w - 1, w, w + 1, 2*w - 1, 2 * w, w / 2, mask}
	return product(values, counts)
}

// productOperands are the operands of the high word of a product: every
// pair of the edge values of a 64-bit word, and pairs whose product
// carries across the middle.
func productOperands() [][]uint64 {
	edges := boundaryIntegers(64)
	return append(product(edges, edges),
		[]uint64{1 << 32, 1 << 32}, []uint64{0xffffffff, 0xffffffff}, []uint64{0x100000001, 0xffffffff00000000},
		[]uint64{0x0123456789abcdef, 0xfedcba9876543210}, []uint64{0xdeadbeefcafef00d, 0xdeadbeefcafef00d})
}
