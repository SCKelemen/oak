package regressions

import (
	"fmt"
	"strconv"
)

// The programs of the portable vector library (docs/spec/93-simd.md).

const (
	sectionFixed    = "docs/spec/93-simd.md section 1.2"
	sectionFloat    = "docs/spec/93-simd.md section 1.2a"
	sectionScalable = "docs/spec/93-simd.md section 4"
	sectionMasked   = "docs/spec/93-simd.md section 4.1"
)

// planInteger makes the program of an operation of the fixed integer
// vectors.
func planInteger(member CatalogMember, operation string, s catalogShape) (CatalogPlan, error) {
	p := newProgram(member, KindFixedInteger, sectionFixed)
	vector, view, span := s.vectorType(), "[]"+s.Elem, "[*]"+s.Elem
	switch operation {
	case "splat":
		if err := signatureIs(member, []string{s.Elem}, vector); err != nil {
			return CatalogPlan{}, err
		}
		operands := boundaryIntegers(s.Bits)
		p.header = append(p.header, fmt.Sprintf("A vector whose lanes all hold the operand (%s), of each edge value of a %s.", sectionFixed, s.Elem))
		p.kernel("op", "x: "+s.Elem, vector, p.call("x"))
		p.table("xs", s.Elem, operands)
		p.vectorRows(s, len(operands), "op(xs[row])", false, func(r int) []uint64 { return uniform(s.Lanes, operands[r]) })

	case "load":
		if err := signatureIs(member, []string{view, "u32"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		// Three elements more than a vector: the offsets zero to three
		// are the ones within the view, the last of them the largest.
		data := distinct(s.Bits, s.Lanes+3, 0x21)
		p.header = append(p.header, fmt.Sprintf("The lanes at an offset of a view (%s), at each offset within a view of %d elements: the last is the largest that does not trap.", sectionFixed, len(data)))
		p.kernel("op", "v: "+view+", at: u32", vector, p.call("v", "at"))
		p.table("data", s.Elem, data)
		p.vectorRows(s, 4, "op(view(&data), row)", false, func(r int) []uint64 { return data[r : r+s.Lanes] })

	case "store":
		if err := signatureIs(member, []string{span, "u32", vector}, "()"); err != nil {
			return CatalogPlan{}, err
		}
		source := distinct(s.Bits, 4*s.Lanes, 0x43)
		length := s.Lanes + 3
		p.header = append(p.header, fmt.Sprintf("The lanes written at an offset of a span (%s), at each offset within a span of %d elements; every element of the span is read back, the ones the store leaves alone too.", sectionFixed, length))
		p.kernelBlock("op", "s: "+span+", at: u32, x: "+vector, "()", p.call("s", "at", "x"))
		p.table("source", s.Elem, source)
		p.arrayRows(s, "cells", length, 4, "op(span(&cells), row, "+s.load("source")+")", func(r int) []uint64 {
			cells := s.filled(length)
			copy(cells[r:], row(source, r, s.Lanes))
			return cells
		})

	case "add", "sub", "subs", "and", "or", "xor", "min", "max", "eq":
		if err := signatureIs(member, []string{vector, vector}, vector); err != nil {
			return CatalogPlan{}, err
		}
		x, y := integerPairs(s)
		p.header = append(p.header, fmt.Sprintf("A lane-wise operation of two vectors (%s), on every pair of the uniform rows and on every pair of the edge values of a %s.", sectionFixed, s.Elem))
		p.kernel("op", "a: "+vector+", b: "+vector, vector, p.call("a", "b"))
		p.table("rows_a", s.Elem, flatten(x))
		p.table("rows_b", s.Elem, flatten(y))
		p.vectorRows(s, len(x), "op("+s.load("rows_a")+", "+s.load("rows_b")+")", false, func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i := range lanes {
				lanes[i], _ = integerLane(operation, x[r][i], y[r][i], s.mask())
			}
			return lanes
		})

	case "any", "all":
		if err := signatureIs(member, []string{vector}, "Bool"); err != nil {
			return CatalogPlan{}, err
		}
		rows := integerRows(s)
		p.header = append(p.header, fmt.Sprintf("A reduction of a vector to a truth value (%s): of the uniform rows, of mixes of the edge values, and of rows that differ from a uniform row in one lane, for each lane.", sectionFixed))
		p.kernel("op", "a: "+vector, "Bool", p.call("a"))
		p.table("rows_a", s.Elem, flatten(rows))
		p.wordRows(len(rows), "(op("+s.load("rows_a")+") ? u64(1) | u64(0))", func(r int) uint64 {
			if operation == "any" && anyLane(rows[r]) || operation == "all" && allLane(rows[r]) {
				return 1
			}
			return 0
		})

	case "movemask":
		if err := signatureIs(member, []string{vector}, "u32"); err != nil {
			return CatalogPlan{}, err
		}
		rows := integerRows(s)
		p.header = append(p.header, fmt.Sprintf("The top bit of each lane as a bit of a scalar (%s): of the uniform rows, of mixes of the edge values, and of rows with one lane set, for each lane.", sectionFixed))
		p.kernel("op", "a: "+vector, "u32", p.call("a"))
		p.table("rows_a", s.Elem, flatten(rows))
		p.wordRows(len(rows), "u64(op("+s.load("rows_a")+"))", func(r int) uint64 { return movemask(rows[r], s.Bits) })

	case "shr":
		if err := signatureIs(member, []string{vector, "u32"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		// A count that reaches the lane width traps; the counts below it
		// are zero, one and the width less one, each as a literal, which
		// the native backend lowers, and as a value of the program, which
		// it leaves to the C backend.
		rows := integerRows(s)
		counts := []int{0, 1, s.Bits / 2, s.Bits - 1}
		p.header = append(p.header, fmt.Sprintf("A logical shift right of every lane (%s), by the counts zero, one, half the width and the width less one, each as a literal and as a value the program reads; the next count traps.", sectionFixed))
		p.table("rows_a", s.Elem, flatten(rows))
		shifted := func(count int) func(r int) []uint64 {
			return func(r int) []uint64 {
				lanes := make([]uint64, s.Lanes)
				for i, lane := range rows[r] {
					lanes[i] = lane >> count
				}
				return lanes
			}
		}
		for _, count := range counts {
			name := "op_by_" + strconv.Itoa(count)
			p.kernel(name, "a: "+vector, vector, p.call("a", fmt.Sprintf("u32(%d)", count)))
			p.vectorRows(s, len(rows), name+"("+s.load("rows_a")+")", false, shifted(count))
		}
		p.kernel("op_by", "a: "+vector+", n: u32", vector, p.call("a", "n"))
		for _, count := range counts {
			p.vectorRows(s, len(rows), fmt.Sprintf("op_by(%s, u32(%d))", s.load("rows_a"), count), false, shifted(count))
		}

	case "tbl":
		if err := signatureIs(member, []string{vector, vector}, vector); err != nil {
			return CatalogPlan{}, err
		}
		// Each table against each row of indices: an index of sixteen or
		// more yields zero.
		tables := [][]uint64{distinct(8, 16, 0x11), uniform(16, 0xff), cycle(16, boundaryIntegers(8), 0)}
		ascending := make([]uint64, 16)
		descending := make([]uint64, 16)
		for i := range ascending {
			ascending[i], descending[i] = uint64(i), uint64(15-i)
		}
		indices := [][]uint64{
			ascending, descending, uniform(16, 0), uniform(16, 15), uniform(16, 16), uniform(16, 0x80), uniform(16, 0xff),
			{0, 15, 16, 17, 31, 32, 127, 128, 129, 255, 1, 14, 8, 7, 0x10, 0xf0},
		}
		var t, x [][]uint64
		for _, table := range tables {
			for _, index := range indices {
				t, x = append(t, table), append(x, index)
			}
		}
		p.header = append(p.header, fmt.Sprintf("A lookup of each lane in a table of sixteen bytes (%s): indices in order and reversed, at both ends of the table, at sixteen and past it, where the lane is zero.", sectionFixed))
		p.kernel("op", "table: "+vector+", index: "+vector, vector, p.call("table", "index"))
		p.table("tables", s.Elem, flatten(t))
		p.table("indices", s.Elem, flatten(x))
		p.vectorRows(s, len(t), "op("+s.load("tables")+", "+s.load("indices")+")", false, func(r int) []uint64 { return tableLookup(t[r], x[r]) })

	case "prev":
		if err := signatureIs(member, []string{vector, vector, "u32"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		before := [][]uint64{distinct(8, 16, 0x10), uniform(16, 0xff), cycle(16, boundaryIntegers(8), 2)}
		current := [][]uint64{distinct(8, 16, 0xa0), uniform(16, 0), cycle(16, boundaryIntegers(8), 5)}
		counts := []int{0, 1, 8, 15, 16}
		p.header = append(p.header, fmt.Sprintf("The sixteen bytes that end a count before the end of two vectors put together (%s), at the counts zero, one, eight, fifteen and sixteen, each as a literal and as a value the program reads; seventeen traps.", sectionFixed))
		p.table("rows_before", s.Elem, flatten(before))
		p.table("rows_current", s.Elem, flatten(current))
		taken := func(count int) func(r int) []uint64 {
			return func(r int) []uint64 { return previous(before[r], current[r], count) }
		}
		for _, count := range counts {
			name := "op_by_" + strconv.Itoa(count)
			p.kernel(name, "before: "+vector+", current: "+vector, vector, p.call("before", "current", fmt.Sprintf("u32(%d)", count)))
			p.vectorRows(s, len(before), name+"("+s.load("rows_before")+", "+s.load("rows_current")+")", false, taken(count))
		}
		p.kernel("op_by", "before: "+vector+", current: "+vector+", n: u32", vector, p.call("before", "current", "n"))
		for _, count := range counts {
			p.vectorRows(s, len(before), fmt.Sprintf("op_by(%s, %s, u32(%d))", s.load("rows_before"), s.load("rows_current"), count), false, taken(count))
		}

	default:
		return CatalogPlan{}, noProgram(member)
	}
	return p.source(""), nil
}

// OtherPart names the second program of a load: the load through a part
// of the view the kernel is given.
const OtherPart = "part"

// planLoadPart makes the second program of a load of a fixed vector. The
// first program's kernel loads through the view it is given; this one's
// takes a part of that view into a local, with `subslice`, and loads
// through the local, at each offset within the part
// (docs/spec/93-simd.md section 1.2, 50-borrowing.md on a part of a
// view). The native lane lowers a load by where its view comes from, so
// the two kernels are two lowerings of one member.
func planLoadPart(member CatalogMember, s catalogShape) (CatalogPlan, error) {
	vector, view := s.vectorType(), "[]"+s.Elem
	if err := signatureIs(member, []string{view, "u32"}, vector); err != nil {
		return CatalogPlan{}, err
	}
	kind, section := KindFixedInteger, sectionFixed
	if s.Float {
		kind, section = KindFixedFloat, sectionFloat
	}
	p := newProgram(member, kind, section)
	p.plan.Other = OtherPart
	// The view has three elements more than a vector and the part leaves
	// out its first: the offsets zero to two are the ones within the part.
	data := distinct(s.Bits, s.Lanes+3, 0x65)
	if s.Float {
		data = cycle(s.Lanes+3, append(boundaryFloats(s.format()), moreFloats(s.format())...), 3)
	}
	length := s.Lanes + 2
	p.header = append(p.header, fmt.Sprintf("The lanes at an offset of a part of a view (%s): the kernel takes the %d elements after the first of the view it is given into a local, with `subslice`, and loads through the local, at each offset within the part. The member's first program loads through the view itself.", section, length))
	p.kernelBlock("op", "v: "+view+", at: u32", vector, fmt.Sprintf("part: %s = subslice(v, u32(1), u32(%d))", view, length), p.call("part", "at"))
	array := "data"
	if s.Float {
		array = p.values("data", s, data)
	} else {
		p.table("data", s.Elem, data)
	}
	p.vectorRows(s, 3, "op(view(&"+array+"), row)", false, func(r int) []uint64 { return data[1+r : 1+r+s.Lanes] })
	return p.source(""), nil
}

// planMaskScalar makes the program of a scalar consumer of a mask:
// trailing zeros and population count (docs/spec/93-simd.md section 1.2).
func planMaskScalar(member CatalogMember) (CatalogPlan, error) {
	p := newProgram(member, KindMaskScalar, sectionFixed)
	for _, width := range []int{32, 64} {
		word := "u" + strconv.Itoa(width)
		for _, operation := range []string{"ctz", "popcount"} {
			if member.Name != operation+"_"+word {
				continue
			}
			if err := signatureIs(member, []string{word}, word); err != nil {
				return CatalogPlan{}, err
			}
			operands := wordOperands(width)
			p.header = append(p.header, fmt.Sprintf("A scalar consumer of a mask (%s), of the edge values of a %s, of every value with one bit set, and of patterns whose bits all differ.", sectionFixed, word))
			p.kernel("op", "x: "+word, word, p.call("x"))
			p.table("xs", word, operands)
			result := "op(xs[row])"
			if width != 64 {
				result = "u64(" + result + ")"
			}
			p.wordRows(len(operands), result, func(r int) uint64 {
				if operation == "ctz" {
					return trailingZeros(operands[r], width)
				}
				return populationCount(operands[r])
			})
			return p.source(""), nil
		}
	}
	return CatalogPlan{}, noProgram(member)
}

// planFloat makes the program of an operation of the floating-point
// vectors.
func planFloat(member CatalogMember, operation string, s catalogShape) (CatalogPlan, error) {
	p := newProgram(member, KindFixedFloat, sectionFloat)
	f := s.format()
	vector, view, span := s.vectorType(), "[]"+s.Elem, "[*]"+s.Elem
	switch operation {
	case "splat":
		if err := signatureIs(member, []string{s.Elem}, vector); err != nil {
			return CatalogPlan{}, err
		}
		operands := append(boundaryFloats(f), moreFloats(f)...)
		p.header = append(p.header, fmt.Sprintf("A vector whose lanes all hold the operand (%s), of each edge value of an %s, a NaN with its payload too: the lanes are copies of the pattern.", sectionFloat, s.Elem))
		p.kernel("op", "x: "+s.Elem, vector, p.call("x"))
		p.table("xs", s.carrier(), operands)
		p.vectorRows(s, len(operands), "op("+s.element("xs[row]")+")", false, func(r int) []uint64 { return uniform(s.Lanes, operands[r]) })

	case "load":
		if err := signatureIs(member, []string{view, "u32"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		data := cycle(s.Lanes+3, append(boundaryFloats(f), moreFloats(f)...), 5)
		p.header = append(p.header, fmt.Sprintf("The lanes at an offset of a view (%s), at each offset within a view of %d elements: the last is the largest that does not trap.", sectionFloat, len(data)))
		p.kernel("op", "v: "+view+", at: u32", vector, p.call("v", "at"))
		array := p.values("data", s, data)
		p.vectorRows(s, 4, "op(view(&"+array+"), row)", false, func(r int) []uint64 { return data[r : r+s.Lanes] })

	case "store":
		if err := signatureIs(member, []string{span, "u32", vector}, "()"); err != nil {
			return CatalogPlan{}, err
		}
		source := cycle(4*s.Lanes, append(boundaryFloats(f), moreFloats(f)...), 9)
		length := s.Lanes + 3
		p.header = append(p.header, fmt.Sprintf("The lanes written at an offset of a span (%s), at each offset within a span of %d elements; every element of the span is read back, the ones the store leaves alone too.", sectionFloat, length))
		p.kernelBlock("op", "s: "+span+", at: u32, x: "+vector, "()", p.call("s", "at", "x"))
		array := p.values("source", s, source)
		p.arrayRows(s, "cells", length, 4, "op(span(&cells), row, "+s.load(array)+")", func(r int) []uint64 {
			cells := s.filled(length)
			copy(cells[r:], row(source, r, s.Lanes))
			return cells
		})

	case "add", "sub", "mul", "div", "min", "max":
		if err := signatureIs(member, []string{vector, vector}, vector); err != nil {
			return CatalogPlan{}, err
		}
		x, y := floatPairs(s)
		p.header = append(p.header, fmt.Sprintf("A lane-wise operation of two vectors (%s), on every pair of the edge values of an %s: zeros of both signs, infinities, NaNs, the largest and the smallest value, and values whose result rounds. A NaN the operation computes is read as some NaN (docs/spec/20-types.md section 11.3.3).", sectionFloat, s.Elem))
		p.kernel("op", "a: "+vector+", b: "+vector, vector, p.call("a", "b"))
		a, b := p.values("rows_a", s, flatten(x)), p.values("rows_b", s, flatten(y))
		p.vectorRows(s, len(x), "op("+s.load(a)+", "+s.load(b)+")", true, func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i := range lanes {
				lanes[i], _, _ = f.lane(operation, x[r][i], y[r][i], 0)
			}
			return lanes
		})

	case "sqrt", "neg", "abs":
		if err := signatureIs(member, []string{vector}, vector); err != nil {
			return CatalogPlan{}, err
		}
		rows := floatRows(s)
		_, copies, _ := f.lane(operation, 0, 0, 0)
		what := "A NaN the operation computes is read as some NaN (docs/spec/20-types.md section 11.3.3)."
		if copies {
			what = "The operation changes the sign bit and nothing else, of a NaN too: the lanes are compared bit for bit."
		}
		p.header = append(p.header, fmt.Sprintf("A lane-wise operation of one vector (%s), on every edge value of an %s in every lane. %s", sectionFloat, s.Elem, what))
		p.kernel("op", "a: "+vector, vector, p.call("a"))
		a := p.values("rows_a", s, flatten(rows))
		p.vectorRows(s, len(rows), "op("+s.load(a)+")", !copies, func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i := range lanes {
				lanes[i], _, _ = f.lane(operation, rows[r][i], 0, 0)
			}
			return lanes
		})

	case "fma":
		if err := signatureIs(member, []string{vector, vector, vector}, vector); err != nil {
			return CatalogPlan{}, err
		}
		tables := pack(s.Lanes, fusedTriples(f))
		p.header = append(p.header, fmt.Sprintf("a * b + c in one rounding, lane by lane (%s): on every triple of six edge values, and on triples whose result differs when the product is rounded first. A NaN the operation computes is read as some NaN (docs/spec/20-types.md section 11.3.3).", sectionFloat))
		p.kernel("op", "a: "+vector+", b: "+vector+", c: "+vector, vector, p.call("a", "b", "c"))
		a, b, c := p.values("rows_a", s, flatten(tables[0])), p.values("rows_b", s, flatten(tables[1])), p.values("rows_c", s, flatten(tables[2]))
		p.vectorRows(s, len(tables[0]), "op("+s.load(a)+", "+s.load(b)+", "+s.load(c)+")", true, func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i := range lanes {
				lanes[i] = f.fused(tables[0][r][i], tables[1][r][i], tables[2][r][i])
			}
			return lanes
		})

	case "extract":
		if err := signatureIs(member, []string{vector, "u32"}, s.Elem); err != nil {
			return CatalogPlan{}, err
		}
		rows := floatRows(s)
		p.header = append(p.header, fmt.Sprintf("One lane of a vector (%s): each lane, as a literal index and as a value the program reads, of rows that hold every edge value of an %s; the lane is a copy of the pattern. The index after the last traps.", sectionFloat, s.Elem))
		a := p.values("rows_a", s, flatten(rows))
		for lane := range s.Lanes {
			name := "op_lane_" + strconv.Itoa(lane)
			p.kernel(name, "a: "+vector, s.Elem, p.call("a", fmt.Sprintf("u32(%d)", lane)))
			p.wordRows(len(rows), s.laneWord(name+"("+s.load(a)+")", false), func(r int) uint64 { return rows[r][lane] })
		}
		p.kernel("op_lane", "a: "+vector+", at: u32", s.Elem, p.call("a", "at"))
		for lane := range s.Lanes {
			p.wordRows(len(rows), s.laneWord(fmt.Sprintf("op_lane(%s, u32(%d))", s.load(a), lane), false), func(r int) uint64 { return rows[r][lane] })
		}

	case "insert":
		if err := signatureIs(member, []string{vector, "u32", s.Elem}, vector); err != nil {
			return CatalogPlan{}, err
		}
		rows := floatRows(s)
		// The value put in is another row's lane, so every edge value is
		// put into every lane.
		values := make([]uint64, len(rows))
		for r := range rows {
			values[r] = rows[(r+1)%len(rows)][(r+1)%s.Lanes]
		}
		p.header = append(p.header, fmt.Sprintf("A vector with one lane replaced (%s): each lane, as a literal index and as a value the program reads; the lanes are copies of the patterns, the one put in too. The index after the last traps.", sectionFloat))
		a := p.values("rows_a", s, flatten(rows))
		p.table("xs", s.carrier(), values)
		replaced := func(lane int) func(r int) []uint64 {
			return func(r int) []uint64 {
				lanes := append([]uint64(nil), rows[r]...)
				lanes[lane] = values[r]
				return lanes
			}
		}
		for lane := range s.Lanes {
			name := "op_lane_" + strconv.Itoa(lane)
			p.kernel(name, "a: "+vector+", x: "+s.Elem, vector, p.call("a", fmt.Sprintf("u32(%d)", lane), "x"))
			p.vectorRows(s, len(rows), name+"("+s.load(a)+", "+s.element("xs[row]")+")", false, replaced(lane))
		}
		p.kernel("op_lane", "a: "+vector+", at: u32, x: "+s.Elem, vector, p.call("a", "at", "x"))
		for lane := range s.Lanes {
			p.vectorRows(s, len(rows), fmt.Sprintf("op_lane(%s, u32(%d), %s)", s.load(a), lane, s.element("xs[row]")), false, replaced(lane))
		}

	case "reduce_add":
		if err := signatureIs(member, []string{vector}, s.Elem); err != nil {
			return CatalogPlan{}, err
		}
		rows := sumRows(s)
		grouping := "l0 + l1"
		if s.Lanes == 4 {
			grouping = "(l0 + l1) + (l2 + l3)"
		}
		p.header = append(p.header, fmt.Sprintf("The sum of the lanes in the grouping %s, which is the operation's meaning (%s): on every edge value beside every other, and on rows whose sum another grouping changes. A NaN the operation computes is read as some NaN (docs/spec/20-types.md section 11.3.3).", grouping, sectionFloat))
		p.kernel("op", "a: "+vector, s.Elem, p.call("a"))
		a := p.values("rows_a", s, flatten(rows))
		p.wordRows(len(rows), s.laneWord("op("+s.load(a)+")", true), func(r int) uint64 {
			sum := f.pairwise(rows[r])
			if f.nan(sum) {
				return f.quiet()
			}
			return sum
		})

	default:
		return CatalogPlan{}, noProgram(member)
	}
	return p.source(""), nil
}

// extents are the active extents a scalable operation is called with: no
// lane, one, half of the lanes every realization has, one less than all
// of them, and all of them. A count asked for within that capacity is the
// extent every realization gives (docs/spec/93-simd.md section 4), so the
// program's value does not depend on the realization.
func extents(s catalogShape) []int {
	return []int{s.Lanes, 0, 1, s.Lanes / 2, s.Lanes - 1}
}

// planCount makes the program of `simd.count`, which reads an extent: of
// each scalable lane type.
func planCount(member CatalogMember) (CatalogPlan, error) {
	if err := signatureIs(member, []string{"simd.Active"}, "u32"); err != nil {
		return CatalogPlan{}, err
	}
	p := newProgram(member, KindScalable, sectionScalable)
	p.header = append(p.header, fmt.Sprintf("The number of lanes of an active extent (%s): of the extent of each scalable lane type, asked for with every count from zero to the lanes every realization has.", sectionScalable))
	for _, s := range catalogShapes {
		if !s.Scalable {
			continue
		}
		name := "op_" + s.Elem
		p.kernel(name, "n: u32", "u32", p.call("simd."+s.Suffix+"(n)"))
		p.wordRows(s.Lanes+1, "u64("+name+"(row))", func(r int) uint64 { return uint64(r) })
	}
	return p.source(""), nil
}

// planScalable makes the program of an operation of the scalable vectors.
// A scalable value is a local of one block (docs/spec/93-simd.md section 4
// item 7), so it crosses no call: the kernel takes views and a span, loads
// its operands under the extent, calls the member and stores the result
// under the extent, and the program reads the span back.
func planScalable(member CatalogMember, operation string, s catalogShape) (CatalogPlan, error) {
	section := sectionScalable
	switch operation {
	case "ne", "lt", "gt", "select", "load_masked", "store_masked", "count_nonzero":
		section = sectionMasked
	}
	p := newProgram(member, KindScalable, section)
	vector, view, span := s.vectorType(), "[]"+s.Elem, "[*]"+s.Elem
	active := "simd." + s.Suffix + "(n)"
	load := func(v string) string { return s.operation("load") + "(" + v + ", at, a)" }
	store := func(result string) string { return s.operation("store") + "(out, u32(0), " + result + ", a)" }
	counts := extents(s)
	// The span has two elements more than a vector, which no extent
	// reaches.
	length := s.Lanes + 2
	// under is a pass over rows of operands, each row at each extent:
	// the kernel writes the lanes of the extent and leaves the rest.
	under := func(rows int, arguments string, lanes func(r int) []uint64) {
		table := make([]uint64, 0, rows*len(counts))
		for r := range rows * len(counts) {
			table = append(table, uint64(counts[r%len(counts)]))
		}
		p.table("extents", "u32", table)
		p.arrayRows(s, "cells", length, len(table), "op(span(&cells), "+arguments+", extents[row])", func(r int) []uint64 {
			cells := s.filled(length)
			copy(cells, lanes(r / len(counts))[:counts[r%len(counts)]])
			return cells
		})
	}
	at := fmt.Sprintf("(row / u32(%d)) * u32(%d)", len(counts), s.Lanes)
	extentsNote := fmt.Sprintf("under the extents of %d, 0, 1, %d and %d lanes", s.Lanes, s.Lanes/2, s.Lanes-1)

	switch operation {
	case "":
		// The extent itself.
		if err := signatureIs(member, []string{"u32"}, "simd.Active"); err != nil {
			return CatalogPlan{}, err
		}
		p.header = append(p.header, fmt.Sprintf("An active extent of %s lanes (%s): the count it holds, asked for with every count from zero to the %d lanes every realization has; within them the extent is the count asked for.", s.Elem, sectionScalable, s.Lanes))
		p.kernel("op", "n: u32", "u32", "simd.count("+p.call("n")+")")
		p.wordRows(s.Lanes+1, "u64(op(row))", func(r int) uint64 { return uint64(r) })

	case "splat":
		if err := signatureIs(member, []string{s.Elem, "simd.Active"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		operands := boundaryIntegers(s.Bits)
		p.header = append(p.header, fmt.Sprintf("A scalable vector whose active lanes hold the operand (%s), of each edge value of a %s, %s.", section, s.Elem, extentsNote))
		p.kernelBlock("op", "out: "+span+", x: "+s.Elem+", n: u32", "()", "a: simd.Active = "+active, store(p.call("x", "a")))
		p.table("xs", s.Elem, operands)
		under(len(operands), fmt.Sprintf("xs[row / u32(%d)]", len(counts)), func(r int) []uint64 { return uniform(s.Lanes, operands[r]) })

	case "load":
		if err := signatureIs(member, []string{view, "u32", "simd.Active"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		data := distinct(s.Bits, s.Lanes+3, 0x21)
		p.header = append(p.header, fmt.Sprintf("The active lanes at an offset of a view (%s), at each offset within a view of %d elements, %s.", section, len(data), extentsNote))
		p.kernelBlock("op", "out: "+span+", v: "+view+", at: u32, n: u32", "()", "a: simd.Active = "+active, store(p.call("v", "at", "a")))
		p.table("data", s.Elem, data)
		under(4, fmt.Sprintf("view(&data), row / u32(%d)", len(counts)), func(r int) []uint64 { return data[r : r+s.Lanes] })

	case "store":
		if err := signatureIs(member, []string{span, "u32", vector, "simd.Active"}, "()"); err != nil {
			return CatalogPlan{}, err
		}
		source := distinct(s.Bits, 4*s.Lanes, 0x43)
		length = s.Lanes + 3
		p.header = append(p.header, fmt.Sprintf("The active lanes written at an offset of a span (%s), at each offset within a span of %d elements, %s; every element of the span is read back.", section, length, extentsNote))
		p.kernelBlock("op", "out: "+span+", to: u32, v: "+view+", at: u32, n: u32", "()", "a: simd.Active = "+active, p.call("out", "to", load("v"), "a"))
		p.table("source", s.Elem, source)
		table := make([]uint64, 0, 4*len(counts))
		for r := range 4 * len(counts) {
			table = append(table, uint64(counts[r%len(counts)]))
		}
		p.table("extents", "u32", table)
		p.arrayRows(s, "cells", length, len(table), fmt.Sprintf("op(span(&cells), row / u32(%d), view(&source), %s, extents[row])", len(counts), at), func(r int) []uint64 {
			cells := s.filled(length)
			copy(cells[r/len(counts):], row(source, r/len(counts), s.Lanes)[:counts[r%len(counts)]])
			return cells
		})

	case "add", "sub", "subs", "and", "or", "xor", "min", "max", "eq", "ne", "lt", "gt":
		if err := signatureIs(member, []string{vector, vector, "simd.Active"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		x, y := integerPairs(s)
		p.header = append(p.header, fmt.Sprintf("A lane-wise operation of two scalable vectors (%s), on every pair of the uniform rows and on every pair of the edge values of a %s, %s.", section, s.Elem, extentsNote))
		p.kernelBlock("op", "out: "+span+", x: "+view+", y: "+view+", at: u32, n: u32", "()", "a: simd.Active = "+active, store(p.call(load("x"), load("y"), "a")))
		p.table("rows_x", s.Elem, flatten(x))
		p.table("rows_y", s.Elem, flatten(y))
		under(len(x), "view(&rows_x), view(&rows_y), "+at, func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i := range lanes {
				lanes[i], _ = integerLane(operation, x[r][i], y[r][i], s.mask())
			}
			return lanes
		})

	case "shr":
		if err := signatureIs(member, []string{vector, "u32", "simd.Active"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		rows := integerRows(s)
		shifts := []int{0, 1, s.Bits / 2, s.Bits - 1}
		p.header = append(p.header, fmt.Sprintf("A logical shift right of every active lane (%s), by the counts zero, one, half the width and the width less one, %s; the next count traps.", section, extentsNote))
		p.kernelBlock("op", "out: "+span+", x: "+view+", at: u32, by: u32, n: u32", "()", "a: simd.Active = "+active, store(p.call(load("x"), "by", "a")))
		p.table("rows_x", s.Elem, flatten(rows))
		table := make([]uint64, len(rows))
		for r := range table {
			table[r] = uint64(shifts[r%len(shifts)])
		}
		p.table("shifts", "u32", table)
		under(len(rows), fmt.Sprintf("view(&rows_x), %s, shifts[row / u32(%d)]", at, len(counts)), func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i, lane := range rows[r] {
				lanes[i] = lane >> table[r]
			}
			return lanes
		})

	case "select":
		if err := signatureIs(member, []string{vector, vector, vector, "simd.Active"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		masks := maskRows(s)
		x, y := distinct(s.Bits, len(masks)*s.Lanes, 0x21), distinct(s.Bits, len(masks)*s.Lanes, 0x87)
		p.header = append(p.header, fmt.Sprintf("The lanes of one vector where a mask holds and of another where it does not (%s): a lane of a mask holds when it is not zero; %s.", section, extentsNote))
		p.kernelBlock("op", "out: "+span+", m: "+view+", x: "+view+", y: "+view+", at: u32, n: u32", "()", "a: simd.Active = "+active, store(p.call(load("m"), load("x"), load("y"), "a")))
		p.table("masks", s.Elem, flatten(masks))
		p.table("rows_x", s.Elem, x)
		p.table("rows_y", s.Elem, y)
		under(len(masks), "view(&masks), view(&rows_x), view(&rows_y), "+at, func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i := range lanes {
				lanes[i] = row(y, r, s.Lanes)[i]
				if masks[r][i] != 0 {
					lanes[i] = row(x, r, s.Lanes)[i]
				}
			}
			return lanes
		})

	case "load_masked":
		if err := signatureIs(member, []string{view, "u32", vector, "simd.Active"}, vector); err != nil {
			return CatalogPlan{}, err
		}
		masks := maskRows(s)
		data := distinct(s.Bits, len(masks)*s.Lanes, 0x21)
		p.header = append(p.header, fmt.Sprintf("The active lanes of a view where a mask holds, and zero where it does not (%s), %s.", section, extentsNote))
		p.kernelBlock("op", "out: "+span+", v: "+view+", m: "+view+", at: u32, n: u32", "()", "a: simd.Active = "+active, store(p.call("v", "at", load("m"), "a")))
		p.table("data", s.Elem, data)
		p.table("masks", s.Elem, flatten(masks))
		under(len(masks), "view(&data), view(&masks), "+at, func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i := range lanes {
				if masks[r][i] != 0 {
					lanes[i] = row(data, r, s.Lanes)[i]
				}
			}
			return lanes
		})

	case "store_masked":
		if err := signatureIs(member, []string{span, "u32", vector, vector, "simd.Active"}, "()"); err != nil {
			return CatalogPlan{}, err
		}
		masks := maskRows(s)
		source := distinct(s.Bits, len(masks)*s.Lanes, 0x43)
		p.header = append(p.header, fmt.Sprintf("The active lanes written to a span where a mask holds; the others keep what the span held (%s), %s. Every element of the span is read back.", section, extentsNote))
		p.kernelBlock("op", "out: "+span+", m: "+view+", v: "+view+", at: u32, n: u32", "()", "a: simd.Active = "+active, p.call("out", "u32(0)", load("m"), load("v"), "a"))
		p.table("masks", s.Elem, flatten(masks))
		p.table("source", s.Elem, source)
		table := make([]uint64, 0, len(masks)*len(counts))
		for r := range len(masks) * len(counts) {
			table = append(table, uint64(counts[r%len(counts)]))
		}
		p.table("extents", "u32", table)
		p.arrayRows(s, "cells", length, len(table), "op(span(&cells), view(&masks), view(&source), "+at+", extents[row])", func(r int) []uint64 {
			cells := s.filled(length)
			for i := range counts[r%len(counts)] {
				if masks[r/len(counts)][i] != 0 {
					cells[i] = row(source, r/len(counts), s.Lanes)[i]
				}
			}
			return cells
		})

	case "count_nonzero", "any", "all", "reduce_add":
		result := "u32"
		if operation == "any" || operation == "all" {
			result = "Bool"
		}
		if err := signatureIs(member, []string{vector, "simd.Active"}, result); err != nil {
			return CatalogPlan{}, err
		}
		rows := integerRows(s)
		if operation == "count_nonzero" {
			rows = append(rows, maskRows(s)...)
		}
		what := map[string]string{
			"count_nonzero": "The number of active lanes where a mask holds",
			"any":           "Whether some active lane is not zero",
			"all":           "Whether every active lane is not zero, which is true of no lane",
			"reduce_add":    "The wrapping sum of the active lanes",
		}[operation]
		p.header = append(p.header, fmt.Sprintf("%s (%s): of the uniform rows, of mixes of the edge values, and of rows that differ from a uniform row in one lane; %s.", what, section, extentsNote))
		p.kernelBlock("op", "x: "+view+", at: u32, n: u32", result, "a: simd.Active = "+active, p.call(load("x"), "a"))
		p.table("rows_x", s.Elem, flatten(rows))
		table := make([]uint64, 0, len(rows)*len(counts))
		for r := range len(rows) * len(counts) {
			table = append(table, uint64(counts[r%len(counts)]))
		}
		p.table("extents", "u32", table)
		word := "u64(op(view(&rows_x), " + at + ", extents[row]))"
		if result == "Bool" {
			word = "(op(view(&rows_x), " + at + ", extents[row]) ? u64(1) | u64(0))"
		}
		p.wordRows(len(table), word, func(r int) uint64 {
			lanes := rows[r/len(counts)][:counts[r%len(counts)]]
			switch operation {
			case "any":
				if anyLane(lanes) {
					return 1
				}
				return 0
			case "all":
				if allLane(lanes) {
					return 1
				}
				return 0
			case "reduce_add":
				sum := uint64(0)
				for _, lane := range lanes {
					sum += lane
				}
				return sum & s.mask()
			}
			nonzero := uint64(0)
			for _, lane := range lanes {
				if lane != 0 {
					nonzero++
				}
			}
			return nonzero
		})

	default:
		return CatalogPlan{}, noProgram(member)
	}
	return p.source(""), nil
}

// maskRows are rows of masks: no lane, every lane, alternate lanes both
// ways, the first lane and the last alone, and lanes that hold by one bit
// only, the lowest and the highest.
func maskRows(s catalogShape) [][]uint64 {
	mask, top := s.mask(), uint64(1)<<(s.Bits-1)
	return [][]uint64{
		uniform(s.Lanes, 0), uniform(s.Lanes, mask),
		cycle(s.Lanes, []uint64{mask, 0}, 0), cycle(s.Lanes, []uint64{mask, 0}, 1),
		except(s.Lanes, 0, mask, 0), except(s.Lanes, s.Lanes-1, mask, 0),
		cycle(s.Lanes, []uint64{1, 0, top, 0, 0}, 0), cycle(s.Lanes, []uint64{0, top, 1}, 0),
	}
}
