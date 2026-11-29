package main

// Go twins of stdlib/probabilistic/filters*.oak for the benchmark harness:
// the same algorithms, word for word (same mixing, probe sequences, bucket
// and slot layouts, eviction sequence and peeling order), written over Go
// slices with the standard library only, so every workload's count — keys
// reported present, false positives, keys removed — is identical to the Oak
// side's and the driver's checksum comparison holds. Each operation
// validates its configuration and storage length as the Oak functions do.
// The `legacy_*` workloads (the flat `filters` package) have no Go twin.

const (
	pfSeed       = 0x5eed
	pfBitsPerKey = 12
	pfProbes     = 8
	pfGolden     = 0x9E3779B97F4A7C15
)

func pfMix(x uint64) uint64 {
	x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9
	x = (x ^ (x >> 27)) * 0x94D049BB133111EB
	return x ^ (x >> 31)
}

func pfReduce(x, n uint32) uint32 { return uint32((uint64(x) * uint64(n)) >> 32) }

func pfStride(g uint64) uint64 { return (((g >> 32) | (g << 32)) * pfGolden) | 1 }

// ---- classic Bloom ----------------------------------------------------------

type pfBloom struct {
	words, probes uint32
	seed          uint64
}

func (c pfBloom) valid(storage []uint64) bool {
	return c.words > 0 && c.probes > 0 && c.probes <= 32 && uint32(len(storage)) >= c.words
}

func (c pfBloom) add(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	g := pfMix(hash ^ c.seed)
	d := pfStride(g)
	for p := uint32(0); p < c.probes; {
		storage[pfReduce(uint32(g>>32), c.words)] |= 1 << (g & 63)
		p++
		g += d
		d += uint64(p)
	}
	return true
}

func (c pfBloom) contains(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	g := pfMix(hash ^ c.seed)
	d := pfStride(g)
	all := uint64(1)
	for p := uint32(0); p < c.probes; {
		all &= storage[pfReduce(uint32(g>>32), c.words)] >> (g & 63)
		p++
		g += d
		d += uint64(p)
	}
	return all != 0
}

// ---- blocked Bloom ----------------------------------------------------------

type pfBlocked struct {
	blocks uint32
	seed   uint64
}

func (c pfBlocked) valid(storage []uint64) bool {
	return c.blocks > 0 && c.blocks <= 0x1FFFFFFF && uint32(len(storage)) >= c.blocks<<3
}

func (c pfBlocked) add(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	h := pfMix(hash ^ c.seed)
	base := pfReduce(uint32(h>>32), c.blocks) << 3
	f := h * pfGolden
	block := storage[base : base+8 : base+8]
	block[0] |= 1 << ((f >> 16) & 63)
	block[1] |= 1 << ((f >> 22) & 63)
	block[2] |= 1 << ((f >> 28) & 63)
	block[3] |= 1 << ((f >> 34) & 63)
	block[4] |= 1 << ((f >> 40) & 63)
	block[5] |= 1 << ((f >> 46) & 63)
	block[6] |= 1 << ((f >> 52) & 63)
	block[7] |= 1 << ((f >> 58) & 63)
	return true
}

func (c pfBlocked) contains(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	h := pfMix(hash ^ c.seed)
	base := pfReduce(uint32(h>>32), c.blocks) << 3
	f := h * pfGolden
	block := storage[base : base+8 : base+8]
	missing := (uint64(1)<<((f>>16)&63))&^block[0] |
		(uint64(1)<<((f>>22)&63))&^block[1] |
		(uint64(1)<<((f>>28)&63))&^block[2] |
		(uint64(1)<<((f>>34)&63))&^block[3] |
		(uint64(1)<<((f>>40)&63))&^block[4] |
		(uint64(1)<<((f>>46)&63))&^block[5] |
		(uint64(1)<<((f>>52)&63))&^block[6] |
		(uint64(1)<<((f>>58)&63))&^block[7]
	return missing == 0
}

// ---- counting Bloom ---------------------------------------------------------

type pfCounting struct {
	words, probes uint32
	seed          uint64
}

func (c pfCounting) valid(storage []uint64) bool {
	return c.words > 0 && c.probes > 0 && c.probes <= 32 && uint32(len(storage)) >= c.words
}

func (c pfCounting) add(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	g := pfMix(hash ^ c.seed)
	d := pfStride(g)
	exact := true
	for p := uint32(0); p < c.probes; {
		word := pfReduce(uint32(g>>32), c.words)
		shift := (g & 15) << 2
		old := storage[word]
		if (old>>shift)&15 == 15 {
			exact = false
		} else {
			storage[word] = old + 1<<shift
		}
		p++
		g += d
		d += uint64(p)
	}
	return exact
}

func (c pfCounting) contains(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	g := pfMix(hash ^ c.seed)
	d := pfStride(g)
	borrow := uint64(0)
	for p := uint32(0); p < c.probes; {
		borrow |= ((storage[pfReduce(uint32(g>>32), c.words)] >> ((g & 15) << 2)) & 15) - 1
		p++
		g += d
		d += uint64(p)
	}
	return borrow>>63 == 0
}

func (c pfCounting) remove(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	start := pfMix(hash ^ c.seed)
	g := start
	d := pfStride(g)
	missing := false
	p := uint32(0)
	for p < c.probes && !missing {
		word := pfReduce(uint32(g>>32), c.words)
		shift := (g & 15) << 2
		old := storage[word]
		counter := (old >> shift) & 15
		if counter == 0 {
			missing = true
		} else if counter != 15 {
			storage[word] = old - 1<<shift
		}
		p++
		g += d
		d += uint64(p)
	}
	if !missing {
		return true
	}
	done := p - 1
	g = start
	d = pfStride(g)
	for p = 0; p < done; {
		word := pfReduce(uint32(g>>32), c.words)
		shift := (g & 15) << 2
		old := storage[word]
		if (old>>shift)&15 != 15 {
			storage[word] = old + 1<<shift
		}
		p++
		g += d
		d += uint64(p)
	}
	return false
}

// ---- cuckoo -----------------------------------------------------------------

type pfCuckoo struct {
	buckets, kicks uint32
	seed           uint64
}

const (
	pfLanes = 0x0001000100010001
	pfHighs = 0x8000800080008000
)

func (c pfCuckoo) valid(storage []uint64) bool {
	return c.buckets > 0 && c.buckets <= 0x40000000 && c.buckets&(c.buckets-1) == 0 && c.kicks <= 65535 && uint32(len(storage)) >= c.buckets+1
}

func (c pfCuckoo) alt(index uint32, fp uint64) uint32 {
	return (index ^ uint32((fp*0x5BD1E9955BD1E995)>>32)) & (c.buckets - 1)
}

func pfCuckooMatch(bucket, fp uint64) uint64 {
	x := bucket ^ (fp * pfLanes)
	return (x - pfLanes) &^ x & pfHighs
}

func pfCuckooLane(bucket, fp uint64) uint64 {
	switch {
	case bucket&65535 == fp:
		return 0
	case (bucket>>16)&65535 == fp:
		return 16
	case (bucket>>32)&65535 == fp:
		return 32
	case bucket>>48 == fp:
		return 48
	}
	return 64
}

func (c pfCuckoo) place(storage []uint64, fp uint64, index uint32, chooser uint64) bool {
	first := storage[index]
	if lane := pfCuckooLane(first, 0); lane < 64 {
		storage[index] = first | fp<<lane
		return true
	}
	at := c.alt(index, fp)
	second := storage[at]
	if lane := pfCuckooLane(second, 0); lane < 64 {
		storage[at] = second | fp<<lane
		return true
	}
	held := fp
	e := chooser
	for n := uint32(0); n < c.kicks; n++ {
		e = e*6364136223846793005 + 1442695040888963407
		out := (e >> 62) << 4
		bucket := storage[at]
		evicted := (bucket >> out) & 65535
		storage[at] = (bucket ^ evicted<<out) | held<<out
		held = evicted
		at = c.alt(at, held)
		next := storage[at]
		if free := pfCuckooLane(next, 0); free < 64 {
			storage[at] = next | held<<free
			return true
		}
	}
	storage[c.buckets] = held | uint64(at)<<16
	return false
}

// add reports whether the key was stored (in a bucket or the stash).
func (c pfCuckoo) add(storage []uint64, hash uint64) bool {
	if !c.valid(storage) || storage[c.buckets] != 0 {
		return false
	}
	h := pfMix(hash ^ c.seed)
	fp := ((h&65535)*65535)>>16 + 1
	c.place(storage, fp, uint32(h>>32)&(c.buckets-1), h)
	return true
}

func (c pfCuckoo) contains(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	h := pfMix(hash ^ c.seed)
	fp := ((h&65535)*65535)>>16 + 1
	home := uint32(h>>32) & (c.buckets - 1)
	other := c.alt(home, fp)
	inBucket := pfCuckooMatch(storage[home], fp) | pfCuckooMatch(storage[other], fp)
	stash := storage[c.buckets]
	stashAt := uint32(stash >> 16)
	return inBucket != 0 || (stash&65535 == fp && (stashAt == home || stashAt == other))
}

func (c pfCuckoo) remove(storage []uint64, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	h := pfMix(hash ^ c.seed)
	fp := ((h&65535)*65535)>>16 + 1
	home := uint32(h>>32) & (c.buckets - 1)
	other := c.alt(home, fp)
	stash := storage[c.buckets]
	stashAt := uint32(stash >> 16)
	first, second := storage[home], storage[other]
	lane1, lane2 := pfCuckooLane(first, fp), pfCuckooLane(second, fp)
	if lane1 < 64 || lane2 < 64 {
		if lane1 < 64 {
			storage[home] = first ^ fp<<lane1
		} else {
			storage[other] = second ^ fp<<lane2
		}
		if stash != 0 {
			storage[c.buckets] = 0
			c.place(storage, stash&65535, stashAt, pfMix(stash^c.seed))
		}
		return true
	}
	if stash&65535 == fp && (stashAt == home || stashAt == other) {
		storage[c.buckets] = 0
		return true
	}
	return false
}

// ---- quotient ---------------------------------------------------------------

type pfQuotient struct {
	qbits, rbits uint32
	seed         uint64
}

const (
	pfOccupied     = 1
	pfContinuation = 2
	pfShifted      = 4
	pfMeta         = 7
)

func (c pfQuotient) valid(storage []uint16) bool {
	return c.qbits >= 1 && c.qbits <= 28 && c.rbits >= 1 && c.rbits <= 13 && uint32(len(storage)) >= (1<<c.qbits)+2
}

func (c pfQuotient) split(hash uint64) (q uint32, r uint16) {
	h := pfMix(hash ^ c.seed)
	return uint32(h >> (64 - c.qbits)), uint16((h >> (64 - c.qbits - c.rbits)) & (1<<c.rbits - 1))
}

func pfRunStart(table []uint16, mask, q uint32) uint32 {
	b := q
	for table[b]&pfShifted != 0 {
		b = (b - 1) & mask
	}
	s := b
	for b != q {
		s = (s + 1) & mask
		for table[s]&pfContinuation != 0 {
			s = (s + 1) & mask
		}
		b = (b + 1) & mask
		for table[b]&pfOccupied == 0 {
			b = (b + 1) & mask
		}
	}
	return s
}

func pfFind(table []uint16, mask, start uint32, r uint16) uint32 {
	s := start
	for scanning := true; scanning; {
		if table[s]>>3 >= r {
			scanning = false
		} else {
			s = (s + 1) & mask
			scanning = table[s]&pfContinuation != 0
		}
	}
	return s
}

func pfShiftIn(table []uint16, mask, at uint32, entry uint16) {
	s := at
	curr := entry
	for going := true; going; {
		prev := table[s]
		going = prev&pfMeta != 0
		if going {
			prev |= pfShifted
			if prev&pfOccupied != 0 {
				curr |= pfOccupied
				prev ^= pfOccupied
			}
		}
		table[s] = curr
		curr = prev
		s = (s + 1) & mask
	}
}

func pfShiftOut(table []uint16, mask, at, quot uint32) {
	s := at
	curr := table[s]
	sp := (s + 1) & mask
	owner := quot
	for going := true; going; {
		next := table[sp]
		currOccupied := curr&pfOccupied != 0
		if next&pfMeta == 0 || next&pfMeta == pfOccupied || sp == at {
			table[s] = 0
			going = false
		} else {
			updated := next
			if next&pfContinuation == 0 {
				owner = (owner + 1) & mask
				for table[owner]&pfOccupied == 0 {
					owner = (owner + 1) & mask
				}
				if currOccupied && owner == s {
					updated = next &^ pfShifted
				}
			}
			if currOccupied {
				table[s] = updated | pfOccupied
			} else {
				table[s] = updated &^ pfOccupied
			}
			s = sp
			sp = (sp + 1) & mask
			curr = next
		}
	}
}

func (c pfQuotient) add(storage []uint16, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	slots := uint32(1) << c.qbits
	mask := slots - 1
	count := uint32(storage[slots]) | uint32(storage[slots+1])<<16
	if count >= mask {
		return false
	}
	q, r := c.split(hash)
	home := storage[q]
	entry := r << 3
	if home&pfMeta == 0 {
		storage[q] = entry | pfOccupied
	} else {
		hadRun := home&pfOccupied != 0
		storage[q] = home | pfOccupied
		start := pfRunStart(storage, mask, q)
		s := start
		if hadRun {
			s = pfFind(storage, mask, start, r)
			if s == start {
				storage[start] |= pfContinuation
			} else {
				entry |= pfContinuation
			}
		}
		if s != q {
			entry |= pfShifted
		}
		pfShiftIn(storage, mask, s, entry)
	}
	count++
	storage[slots] = uint16(count)
	storage[slots+1] = uint16(count >> 16)
	return true
}

func (c pfQuotient) contains(storage []uint16, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	mask := uint32(1)<<c.qbits - 1
	q, r := c.split(hash)
	if storage[q]&pfOccupied == 0 {
		return false
	}
	start := pfRunStart(storage, mask, q)
	s := pfFind(storage, mask, start, r)
	return storage[s]>>3 == r && (s == start || storage[s]&pfContinuation != 0)
}

func (c pfQuotient) remove(storage []uint16, hash uint64) bool {
	if !c.valid(storage) {
		return false
	}
	slots := uint32(1) << c.qbits
	mask := slots - 1
	q, r := c.split(hash)
	if storage[q]&pfOccupied == 0 {
		return false
	}
	start := pfRunStart(storage, mask, q)
	s := pfFind(storage, mask, start, r)
	kill := storage[s]
	if kill>>3 != r || (s != start && kill&pfContinuation == 0) {
		return false
	}
	head := kill&pfContinuation == 0
	if head && storage[(s+1)&mask]&pfContinuation == 0 {
		storage[q] &^= pfOccupied
	}
	pfShiftOut(storage, mask, s, q)
	if head {
		next := storage[s]
		updated := next
		if next&pfContinuation != 0 {
			updated = next ^ pfContinuation
		}
		if s == q && updated&pfContinuation == 0 && updated&(pfOccupied|pfShifted) != 0 {
			updated &^= pfShifted
		}
		storage[s] = updated
	}
	count := (uint32(storage[slots]) | uint32(storage[slots+1])<<16) - 1
	storage[slots] = uint16(count)
	storage[slots+1] = uint16(count >> 16)
	return true
}

// ---- xor --------------------------------------------------------------------

type pfXor struct {
	block uint32
	seed  uint64
}

func (c pfXor) index0(h uint64) uint32 { return pfReduce(uint32(h), c.block) }
func (c pfXor) index1(h uint64) uint32 { return pfReduce(uint32(h<<21|h>>43), c.block) + c.block }
func (c pfXor) index2(h uint64) uint32 {
	return pfReduce(uint32(h<<42|h>>22), c.block) + c.block + c.block
}

func (c pfXor) tally(scratch []uint64, cells, at uint32, h, delta uint64) {
	scratch[at] ^= h
	scratch[cells+at] += delta
}

// solve leaves the 64-bit solution in scratch[0:cells] and reports whether
// every key was re-checked against it, as xor_solve does.
func (c pfXor) solve(scratch []uint64, keys []uint64) bool {
	cells := c.block * 3
	n := uint32(len(keys))
	queue := cells + cells
	stack := queue + cells
	for i := uint32(0); i < queue; i++ {
		scratch[i] = 0
	}
	for _, key := range keys {
		h := pfMix(key ^ c.seed)
		c.tally(scratch, cells, c.index0(h), h, 1)
		c.tally(scratch, cells, c.index1(h), h, 1)
		c.tally(scratch, cells, c.index2(h), h, 1)
	}
	tail := uint32(0)
	for i := uint32(0); i < cells; i++ {
		if scratch[cells+i] == 1 {
			scratch[queue+tail] = uint64(i)
			tail++
		}
	}
	head, depth := uint32(0), uint32(0)
	for head < tail {
		at := uint32(scratch[queue+head])
		head++
		if scratch[cells+at] == 1 && depth < n {
			h := scratch[at]
			scratch[stack+depth+depth] = h
			scratch[stack+depth+depth+1] = uint64(at)
			depth++
			for j := 0; j < 3; j++ {
				var cell uint32
				switch j {
				case 0:
					cell = c.index0(h)
				case 1:
					cell = c.index1(h)
				default:
					cell = c.index2(h)
				}
				c.tally(scratch, cells, cell, h, ^uint64(0))
				if scratch[cells+cell] == 1 && tail < cells {
					scratch[queue+tail] = uint64(cell)
					tail++
				}
			}
		}
	}
	if depth != n {
		return false
	}
	for i := uint32(0); i < cells; i++ {
		scratch[i] = 0
	}
	for depth > 0 {
		depth--
		h := scratch[stack+depth+depth]
		at := uint32(scratch[stack+depth+depth+1])
		if at < cells {
			scratch[at] = (h ^ h>>32) ^ scratch[c.index0(h)] ^ scratch[c.index1(h)] ^ scratch[c.index2(h)]
		}
	}
	for _, key := range keys {
		h := pfMix(key ^ c.seed)
		if scratch[c.index0(h)]^scratch[c.index1(h)]^scratch[c.index2(h)] != h^h>>32 {
			return false
		}
	}
	return true
}

func pfXorReady[T uint8 | uint16](c pfXor, storage []T, keys, scratch []uint64) bool {
	return c.block > 0 && c.block <= 0x55555555 && uint32(len(storage)) >= c.block*3 &&
		uint64(len(scratch)) >= uint64(c.block)*9+uint64(len(keys))*2
}

func pfXorBuild[T uint8 | uint16](c pfXor, storage []T, keys, scratch []uint64) uint32 {
	if !pfXorReady(c, storage, keys, scratch) || !c.solve(scratch, keys) {
		return 0
	}
	cells := c.block * 3
	for i := uint32(0); i < cells; i++ {
		storage[i] = T(scratch[i])
	}
	return uint32(len(keys))
}

func pfXorContains[T uint8 | uint16](c pfXor, storage []T, hash uint64) bool {
	if c.block == 0 || c.block > 0x55555555 || uint32(len(storage)) < c.block*3 {
		return false
	}
	h := pfMix(hash ^ c.seed)
	return storage[c.index0(h)]^storage[c.index1(h)]^storage[c.index2(h)] == T(h^h>>32)
}

// ---- workloads --------------------------------------------------------------

const (
	pfKindBloom = iota
	pfKindBlocked
	pfKindCounting
	pfKindCuckoo
	pfKindQuotient
	pfKindXor8
	pfKindXor16
)

const (
	pfOpAdd = iota
	pfOpHit
	pfOpMiss
	pfOpRemove
)

// pfState is the corpus and the filter of the workload being run. The
// runner calls a setup once per package, so each workload builds its own
// state on its first run (the untimed preflight), as the C bridge does in
// its per-workload setup.
type pfStateT struct {
	name            string
	kind, op        int
	present, absent []uint64
	words, snapshot []uint64
	cells, cellSnap []uint16
	bytes           []uint8
	scratch         []uint64
	bloom           pfBloom
	blocked         pfBlocked
	counting        pfCounting
	cuckoo          pfCuckoo
	quotient        pfQuotient
	xor             pfXor
}

var pfState pfStateT
var pfScale float64

func pfApply(kind, op int, keys []uint64) uint64 {
	s := &pfState
	count := uint64(0)
	tally := func(ok bool) {
		if ok {
			count++
		}
	}
	switch kind {
	case pfKindBloom:
		if op == pfOpAdd {
			for _, k := range keys {
				tally(s.bloom.add(s.words, k))
			}
		} else {
			for _, k := range keys {
				tally(s.bloom.contains(s.words, k))
			}
		}
	case pfKindBlocked:
		if op == pfOpAdd {
			for _, k := range keys {
				tally(s.blocked.add(s.words, k))
			}
		} else {
			for _, k := range keys {
				tally(s.blocked.contains(s.words, k))
			}
		}
	case pfKindCounting:
		switch op {
		case pfOpAdd:
			for _, k := range keys {
				tally(s.counting.add(s.words, k))
			}
		case pfOpRemove:
			for _, k := range keys {
				tally(s.counting.remove(s.words, k))
			}
		default:
			for _, k := range keys {
				tally(s.counting.contains(s.words, k))
			}
		}
	case pfKindCuckoo:
		switch op {
		case pfOpAdd:
			for _, k := range keys {
				tally(s.cuckoo.add(s.words, k))
			}
		case pfOpRemove:
			for _, k := range keys {
				tally(s.cuckoo.remove(s.words, k))
			}
		default:
			for _, k := range keys {
				tally(s.cuckoo.contains(s.words, k))
			}
		}
	case pfKindQuotient:
		switch op {
		case pfOpAdd:
			for _, k := range keys {
				tally(s.quotient.add(s.cells, k))
			}
		case pfOpRemove:
			for _, k := range keys {
				tally(s.quotient.remove(s.cells, k))
			}
		default:
			for _, k := range keys {
				tally(s.quotient.contains(s.cells, k))
			}
		}
	case pfKindXor8:
		if op == pfOpAdd {
			return uint64(pfXorBuild(s.xor, s.bytes, keys, s.scratch))
		}
		for _, k := range keys {
			tally(pfXorContains(s.xor, s.bytes, k))
		}
	case pfKindXor16:
		if op == pfOpAdd {
			return uint64(pfXorBuild(s.xor, s.cells, keys, s.scratch))
		}
		for _, k := range keys {
			tally(pfXorContains(s.xor, s.cells, k))
		}
	}
	return count
}

func pfSetup(name string, kind, op int, size string, scale float64) {
	n := scaled(scale, 24000000)
	if size == "l2" {
		n = scaled(scale, 750000)
	}
	s := &pfState
	*s = pfStateT{name: name, kind: kind, op: op}
	stream := splitMix{21}
	s.present = make([]uint64, n)
	for i := range s.present {
		s.present[i] = stream.next()
	}
	stream = splitMix{22}
	s.absent = make([]uint64, n)
	for i := range s.absent {
		s.absent[i] = stream.next()
	}
	storageBytes := 0
	switch kind {
	case pfKindBloom:
		s.bloom = pfBloom{uint32((n*pfBitsPerKey + 63) / 64), pfProbes, pfSeed}
		s.words = make([]uint64, s.bloom.words)
		storageBytes = len(s.words) * 8
	case pfKindBlocked:
		s.blocked = pfBlocked{uint32((n*pfBitsPerKey + 511) / 512), pfSeed}
		s.words = make([]uint64, s.blocked.blocks*8)
		storageBytes = len(s.words) * 8
	case pfKindCounting:
		s.counting = pfCounting{uint32((n*pfBitsPerKey + 15) / 16), pfProbes, pfSeed}
		s.words = make([]uint64, s.counting.words)
		storageBytes = len(s.words) * 8
	case pfKindCuckoo:
		buckets := uint32(1)
		for (uint64(buckets)*4*243)>>8 < uint64(n) {
			buckets <<= 1
		}
		s.cuckoo = pfCuckoo{buckets, 500, pfSeed}
		s.words = make([]uint64, buckets+1)
		storageBytes = len(s.words) * 8
	case pfKindQuotient:
		qbits := uint32(1)
		for (uint64(3)<<qbits)>>2 < uint64(n) {
			qbits++
		}
		s.quotient = pfQuotient{qbits, 13, pfSeed}
		s.cells = make([]uint16, (1<<qbits)+2)
		storageBytes = len(s.cells) * 2
	case pfKindXor8, pfKindXor16:
		s.xor = pfXor{uint32((32 + (n*123+99)/100 + 2) / 3), pfSeed}
		cells := int(s.xor.block) * 3
		s.scratch = make([]uint64, int(s.xor.block)*9+n*2)
		if kind == pfKindXor8 {
			s.bytes = make([]uint8, cells)
			storageBytes = cells
		} else {
			s.cells = make([]uint16, cells)
			storageBytes = cells * 2
		}
	}
	if op != pfOpAdd {
		if pfApply(kind, pfOpAdd, s.present) == 0 {
			panic(name + ": filling the filter failed")
		}
		if op == pfOpRemove {
			s.snapshot = append([]uint64(nil), s.words...)
			s.cellSnap = append([]uint16(nil), s.cells...)
		}
	}
	for _, w := range workloads {
		if w.name == name {
			w.items, w.bytes = uint64(n), uint64(storageBytes)
		}
	}
}

func pfRun() uint64 {
	s := &pfState
	switch s.op {
	case pfOpAdd:
		clear(s.words)
		clear(s.cells)
		clear(s.bytes)
		return pfApply(s.kind, pfOpAdd, s.present)
	case pfOpHit:
		return pfApply(s.kind, pfOpHit, s.present)
	case pfOpMiss:
		return pfApply(s.kind, pfOpMiss, s.absent)
	}
	copy(s.words, s.snapshot)
	copy(s.cells, s.cellSnap)
	return pfApply(s.kind, pfOpRemove, s.present)
}

func init() {
	type row struct {
		name     string
		kind, op int
	}
	rows := []row{
		{"bloom_add", pfKindBloom, pfOpAdd}, {"bloom_hit", pfKindBloom, pfOpHit}, {"bloom_miss", pfKindBloom, pfOpMiss},
		{"blocked_add", pfKindBlocked, pfOpAdd}, {"blocked_hit", pfKindBlocked, pfOpHit}, {"blocked_miss", pfKindBlocked, pfOpMiss},
		{"counting_add", pfKindCounting, pfOpAdd}, {"counting_hit", pfKindCounting, pfOpHit}, {"counting_miss", pfKindCounting, pfOpMiss}, {"counting_remove", pfKindCounting, pfOpRemove},
		{"cuckoo_add", pfKindCuckoo, pfOpAdd}, {"cuckoo_hit", pfKindCuckoo, pfOpHit}, {"cuckoo_miss", pfKindCuckoo, pfOpMiss}, {"cuckoo_remove", pfKindCuckoo, pfOpRemove},
		{"quotient_add", pfKindQuotient, pfOpAdd}, {"quotient_hit", pfKindQuotient, pfOpHit}, {"quotient_miss", pfKindQuotient, pfOpMiss}, {"quotient_remove", pfKindQuotient, pfOpRemove},
		{"xor8_build", pfKindXor8, pfOpAdd}, {"xor8_hit", pfKindXor8, pfOpHit}, {"xor8_miss", pfKindXor8, pfOpMiss},
		{"xor16_build", pfKindXor16, pfOpAdd}, {"xor16_hit", pfKindXor16, pfOpHit}, {"xor16_miss", pfKindXor16, pfOpMiss},
	}
	for _, r := range rows {
		for _, size := range []string{"l2", "mem"} {
			name := "probabilistic_filters/" + r.name + "_" + size
			r, size := r, size
			register(name, "go", func(scale float64) { pfScale = scale }, func() uint64 {
				if pfState.name != name {
					pfSetup(name, r.kind, r.op, size, pfScale)
				}
				return pfRun()
			})
		}
	}
}
