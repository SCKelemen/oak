package main

// The Go twin of the view workloads (benchmarks/stdlib/oak/strided): a strided
// view as a struct of ten uint32 passed by value, the same three movement
// operations with the same checks, the same chain and the same checksums.
// Written with the standard library only.

type strided struct {
	rank           uint32
	s0, s1, s2, s3 uint32
	t0, t1, t2, t3 uint32
	offset         uint32
}

func viewPick(k, a, b, c, d uint32) uint32 {
	switch k {
	case 0:
		return a
	case 1:
		return b
	case 2:
		return c
	}
	return d
}

func viewClamp(n uint64) uint64 {
	if n > 4294967295 {
		return 4294967296
	}
	return n
}

func (v strided) shapeAt(d uint32) uint32 {
	if d < 4 {
		return viewPick(d, v.s0, v.s1, v.s2, v.s3)
	}
	return 1
}

func (v strided) permute(p0, p1, p2, p3 uint32) (strided, bool) {
	q1, q2, q3 := uint32(1), uint32(2), uint32(3)
	if v.rank > 1 {
		q1 = p1
	}
	if v.rank > 2 {
		q2 = p2
	}
	if v.rank > 3 {
		q3 = p3
	}
	if p0 >= 4 || q1 >= 4 || q2 >= 4 || q3 >= 4 {
		return v, false
	}
	if (uint32(1)<<p0)|(uint32(1)<<q1)|(uint32(1)<<q2)|(uint32(1)<<q3) != 15 {
		return v, false
	}
	return strided{
		rank: v.rank,
		s0:   viewPick(p0, v.s0, v.s1, v.s2, v.s3), s1: viewPick(q1, v.s0, v.s1, v.s2, v.s3),
		s2: viewPick(q2, v.s0, v.s1, v.s2, v.s3), s3: viewPick(q3, v.s0, v.s1, v.s2, v.s3),
		t0: viewPick(p0, v.t0, v.t1, v.t2, v.t3), t1: viewPick(q1, v.t0, v.t1, v.t2, v.t3),
		t2: viewPick(q2, v.t0, v.t1, v.t2, v.t3), t3: viewPick(q3, v.t0, v.t1, v.t2, v.t3),
		offset: v.offset,
	}, true
}

func (v strided) shrink(axis, lo, hi uint32) (strided, bool) {
	if axis >= v.rank {
		return v, false
	}
	if lo >= hi || hi > viewPick(axis, v.s0, v.s1, v.s2, v.s3) {
		return v, false
	}
	w := v
	n := hi - lo
	switch axis {
	case 0:
		w.s0 = n
	case 1:
		w.s1 = n
	case 2:
		w.s2 = n
	default:
		w.s3 = n
	}
	w.offset = v.offset + lo*viewPick(axis, v.t0, v.t1, v.t2, v.t3)
	return w, true
}

func (v strided) expand(d0, d1, d2, d3 uint32) (strided, bool) {
	e1, e2, e3 := uint32(1), uint32(1), uint32(1)
	if v.rank > 1 {
		e1 = d1
	}
	if v.rank > 2 {
		e2 = d2
	}
	if v.rank > 3 {
		e3 = d3
	}
	if d0 == 0 || e1 == 0 || e2 == 0 || e3 == 0 {
		return v, false
	}
	if (d0 != v.s0 && v.s0 != 1) || (e1 != v.s1 && v.s1 != 1) || (e2 != v.s2 && v.s2 != 1) || (e3 != v.s3 && v.s3 != 1) {
		return v, false
	}
	if viewClamp(viewClamp(viewClamp(uint64(d0)*uint64(e1))*uint64(e2))*uint64(e3)) > 4294967295 {
		return v, false
	}
	w := strided{rank: v.rank, s0: d0, s1: e1, s2: e2, s3: e3, offset: v.offset}
	if d0 == v.s0 {
		w.t0 = v.t0
	}
	if e1 == v.s1 {
		w.t1 = v.t1
	}
	if e2 == v.s2 {
		w.t2 = v.t2
	}
	if e3 == v.s3 {
		w.t3 = v.t3
	}
	return w, true
}

var viewPerms = [24][4]uint32{
	{0, 1, 2, 3}, {0, 1, 3, 2}, {0, 2, 1, 3}, {0, 2, 3, 1}, {0, 3, 1, 2}, {0, 3, 2, 1},
	{1, 0, 2, 3}, {1, 0, 3, 2}, {1, 2, 0, 3}, {1, 2, 3, 0}, {1, 3, 0, 2}, {1, 3, 2, 0},
	{2, 0, 1, 3}, {2, 0, 3, 1}, {2, 1, 0, 3}, {2, 1, 3, 0}, {2, 3, 0, 1}, {2, 3, 1, 0},
	{3, 0, 1, 2}, {3, 0, 2, 1}, {3, 1, 0, 2}, {3, 1, 2, 0}, {3, 2, 0, 1}, {3, 2, 1, 0},
}

const viewOpsPerChain = 16

var viewChains uint32
var viewData, viewScratch, viewWalkData []uint32

var viewWalkN = [3]uint32{128, 1024, 4096}
var viewWalkReps = [3]uint32{256, 4, 1}
var viewWalkNames = [3]string{"64k", "4m", "64m"}

func viewSetup(scale float64) {
	viewChains = uint32(scaled(scale, 1000000))
	// The index corpus is not scaled: the view's shape is the workload.
	viewData = fillU32(64*64*16*16, 23)
	read := 16 * 48 * 16 * 64
	viewScratch = make([]uint32, read)
	// The walk corpus is not scaled either: the sizes are the cache levels.
	viewWalkData = fillU32(4096*4096, 29)
	for size, name := range viewWalkNames {
		items := uint64(viewWalkN[size]) * uint64(viewWalkN[size]) * uint64(viewWalkReps[size])
		for _, w := range workloads {
			if w.name == "strided/walk_view_order_"+name || w.name == "strided/walk_memory_order_"+name {
				w.items, w.bytes = items, items*4
			}
		}
	}
	for _, w := range workloads {
		switch w.name {
		case "strided/compose":
			w.items = uint64(viewChains) * viewOpsPerChain
			w.bytes = w.items * 40
		case "strided/index_view", "strided/index_copy":
			w.items, w.bytes = uint64(read), uint64(read)*4
		}
	}
}

func viewGrown(v strided, d, salt uint32) uint32 {
	have := v.shapeAt(d)
	if have == 1 {
		return 2 + (salt+d)%3
	}
	return have
}

func viewFold(acc uint64, v strided) uint64 {
	for _, x := range [9]uint32{v.s0, v.s1, v.s2, v.s3, v.t0, v.t1, v.t2, v.t3, v.offset} {
		acc = (acc ^ uint64(x)) * fnvPrime
	}
	return acc
}

func viewCompose() uint64 {
	base := strided{rank: 4, s0: 8, s1: 1, s2: 16, s3: 20, t0: 320, t1: 320, t2: 20, t3: 1}
	acc := uint64(fnvOffset)
	for k := uint32(0); k < viewChains; k++ {
		v := base
		for r := uint32(0); r < 4; r++ {
			p := viewPerms[(k+r)%24]
			v, _ = v.permute(p[0], p[1], p[2], p[3])
			axis := (k + r) & 3
			v, _ = v.shrink(axis, (k>>r)&1, v.shapeAt(axis)-((k>>(r+4))&1))
			v, _ = v.expand(viewGrown(v, 0, k+r), viewGrown(v, 1, k+r), viewGrown(v, 2, k+r), viewGrown(v, 3, k+r))
			half := (k + r + 1) & 3
			v, _ = v.shrink(half, 0, (v.shapeAt(half)+1)>>1)
		}
		acc = viewFold(acc, v)
	}
	return acc
}

func viewComposed() strided {
	base := strided{rank: 4, s0: 64, s1: 64, s2: 16, s3: 16, t0: 64 * 16 * 16, t1: 16 * 16, t2: 16, t3: 1}
	turned, _ := base.permute(2, 0, 3, 1)
	v, _ := turned.shrink(1, 8, 56)
	return v
}

func viewIndexView() uint64 {
	v := viewComposed()
	var acc uint64
	for i0 := uint32(0); i0 < v.s0; i0++ {
		for i1 := uint32(0); i1 < v.s1; i1++ {
			for i2 := uint32(0); i2 < v.s2; i2++ {
				for i3 := uint32(0); i3 < v.s3; i3++ {
					acc += uint64(viewData[v.offset+i0*v.t0+i1*v.t1+i2*v.t2+i3*v.t3])
				}
			}
		}
	}
	return acc
}

func viewIndexCopy() uint64 {
	v := viewComposed()
	k := 0
	for i0 := uint32(0); i0 < v.s0; i0++ {
		for i1 := uint32(0); i1 < v.s1; i1++ {
			for i2 := uint32(0); i2 < v.s2; i2++ {
				for i3 := uint32(0); i3 < v.s3; i3++ {
					viewScratch[k] = viewData[v.offset+i0*v.t0+i1*v.t1+i2*v.t2+i3*v.t3]
					k++
				}
			}
		}
	}
	var acc uint64
	for _, x := range viewScratch[:k] {
		acc += uint64(x)
	}
	return acc
}

// viewWalk sums an n x n buffer through its transpose (strides 1 and n),
// in the order of the view's shape or with the stride-one axis innermost.
func viewWalk(size int, memoryOrder bool) uint64 {
	n := viewWalkN[size]
	base := strided{rank: 2, s0: n, s1: n, s2: 1, s3: 1, t0: n, t1: 1}
	v, _ := base.permute(1, 0, 0, 0)
	var acc uint64
	for rep := uint32(0); rep < viewWalkReps[size]; rep++ {
		if memoryOrder {
			for i1 := uint32(0); i1 < v.s1; i1++ {
				for i0 := uint32(0); i0 < v.s0; i0++ {
					acc += uint64(viewWalkData[v.offset+i0*v.t0+i1*v.t1])
				}
			}
		} else {
			for i0 := uint32(0); i0 < v.s0; i0++ {
				for i1 := uint32(0); i1 < v.s1; i1++ {
					acc += uint64(viewWalkData[v.offset+i0*v.t0+i1*v.t1])
				}
			}
		}
	}
	return acc
}

func init() {
	for size, name := range viewWalkNames {
		register("strided/walk_view_order_"+name, "go", viewSetup, func() uint64 { return viewWalk(size, false) })
		register("strided/walk_memory_order_"+name, "go", viewSetup, func() uint64 { return viewWalk(size, true) })
	}
	register("strided/compose", "go", viewSetup, viewCompose)
	register("strided/index_view", "go", viewSetup, viewIndexView)
	register("strided/index_copy", "go", viewSetup, viewIndexCopy)
}
