package main

import (
	"slices"
	"sort"
)

// Go twins of the crdt workloads (bridge_crdt.c). The "go" backend is a
// straightforward slice-based implementation of the same layouts as
// stdlib/crdt.oak: version vectors as []uint64, dot stores as slices of
// (key, dot) sorted by key then dot, merged with a two-pointer pass, shifted
// with copy. The "go-map" backend, for context only, keeps the counter in a
// map by actor and the dot store in maps, and pays for sorting when it has
// to produce the canonical layout the checksum is taken over. Go's standard
// library has no CRDTs and the module takes no dependency.

const (
	crdtSources = 16
	crdtActors  = 8
	crdtFnvSeed = uint64(14695981039346656037)
	crdtSeqMask = uint64(1)<<48 - 1
)

type crdtDotted struct{ key, dot uint64 }

func crdtDot(actor, seq uint64) uint64 { return actor<<48 | seq }

func crdtFnvDotted(acc uint64, entries []crdtDotted) uint64 {
	for _, e := range entries {
		acc = (acc ^ e.key) * 1099511628211
		acc = (acc ^ e.dot) * 1099511628211
	}
	return acc
}

func crdtFnvWords(acc uint64, words []uint64) uint64 {
	for _, w := range words {
		acc = (acc ^ w) * 1099511628211
	}
	return acc
}

// ---- reference implementation ------------------------------------------------

func crdtVVMerge(dst, src []uint64) bool {
	if len(dst) != len(src) {
		return false
	}
	for i, w := range src {
		dst[i] = max(dst[i], w)
	}
	return true
}

func crdtLess(a, b crdtDotted) bool {
	return a.key < b.key || (a.key == b.key && a.dot < b.dot)
}

func crdtCovers(vv []uint64, cloud []uint64, dot uint64) bool {
	actor := dot >> 48
	if actor < uint64(len(vv)) && dot&crdtSeqMask <= vv[actor] {
		return true
	}
	if len(cloud) == 0 {
		return false
	}
	_, found := slices.BinarySearch(cloud, dot)
	return found
}

// crdtDotsMerge joins two dot stores with contiguous contexts into dst and
// returns the entry count.
func crdtDotsMerge(dst []crdtDotted, dstVV []uint64, a []crdtDotted, aVV []uint64, b []crdtDotted, bVV []uint64) int {
	i, j, k := 0, 0, 0
	for i < len(a) && j < len(b) {
		x, y := a[i], b[j]
		switch {
		case crdtLess(x, y):
			if !crdtCovers(bVV, nil, x.dot) {
				dst[k] = x
				k++
			}
			i++
		case crdtLess(y, x):
			if !crdtCovers(aVV, nil, y.dot) {
				dst[k] = y
				k++
			}
			j++
		default:
			dst[k] = x
			k, i, j = k+1, i+1, j+1
		}
	}
	for ; i < len(a); i++ {
		if !crdtCovers(bVV, nil, a[i].dot) {
			dst[k] = a[i]
			k++
		}
	}
	for ; j < len(b); j++ {
		if !crdtCovers(aVV, nil, b[j].dot) {
			dst[k] = b[j]
			k++
		}
	}
	for n := range dstVV {
		dstVV[n] = max(aVV[n], bVV[n])
	}
	return k
}

// crdtRun is the live range of `key`.
func crdtRun(entries []crdtDotted, key uint64) (int, int) {
	lo := sort.Search(len(entries), func(i int) bool { return entries[i].key >= key })
	hi := lo
	for hi < len(entries) && entries[hi].key == key {
		hi++
	}
	return lo, hi
}

// crdtAdd replaces the run of `key` with one entry under the actor's next
// dot; `store` has spare capacity. The removed entries are appended to dead
// when it is non-nil.
func crdtAdd(store []crdtDotted, vv []uint64, actor, key uint64, dead *[]crdtDotted) ([]crdtDotted, crdtDotted) {
	lo, hi := crdtRun(store, key)
	if dead != nil {
		*dead = append(*dead, store[lo:hi]...)
	}
	vv[actor]++
	entry := crdtDotted{key, crdtDot(actor, vv[actor])}
	if hi == lo {
		store = store[:len(store)+1]
		copy(store[lo+1:], store[lo:])
	} else if hi-lo > 1 {
		store = store[:lo+1+copy(store[lo+1:], store[hi:])]
	}
	store[lo] = entry
	return store, entry
}

func crdtRemove(store []crdtDotted, key uint64, dead *[]crdtDotted) []crdtDotted {
	lo, hi := crdtRun(store, key)
	if dead != nil {
		*dead = append(*dead, store[lo:hi]...)
	}
	return store[:lo+copy(store[lo:], store[hi:])]
}

// crdtCtxAdd adds one dot to a compact context (vector plus sorted cloud).
func crdtCtxAdd(vv []uint64, cloud []uint64, dot uint64) []uint64 {
	actor, seq := dot>>48, dot&crdtSeqMask
	if seq <= vv[actor] {
		return cloud
	}
	at, found := slices.BinarySearch(cloud, dot)
	if seq-vv[actor] == 1 {
		vv[actor] = seq
		end := at
		for end < len(cloud) && cloud[end]>>48 == actor && cloud[end]&crdtSeqMask <= vv[actor]+1 {
			vv[actor] = max(vv[actor], cloud[end]&crdtSeqMask)
			end++
		}
		return slices.Delete(cloud, at, end)
	}
	if found {
		return cloud
	}
	return slices.Insert(cloud, at, dot)
}

// crdtApplyDelta merges one delta into a store in place.
func crdtApplyDelta(store []crdtDotted, vv []uint64, cloud []uint64, hasLive bool, live crdtDotted, dead []crdtDotted) ([]crdtDotted, []uint64) {
	fresh := hasLive && !crdtCovers(vv, cloud, live.dot)
	for _, e := range dead {
		if at, found := slices.BinarySearchFunc(store, e, crdtCompare); found {
			store = slices.Delete(store, at, at+1)
		}
		cloud = crdtCtxAdd(vv, cloud, e.dot)
	}
	if fresh {
		at, _ := slices.BinarySearchFunc(store, live, crdtCompare)
		store = slices.Insert(store, at, live)
		cloud = crdtCtxAdd(vv, cloud, live.dot)
	}
	return store, cloud
}

func crdtCompare(a, b crdtDotted) int {
	switch {
	case crdtLess(a, b):
		return -1
	case crdtLess(b, a):
		return 1
	}
	return 0
}

type crdtLWW struct{ ts, actor, value uint64 }

func crdtLWWMerge(a, b crdtLWW) crdtLWW {
	if a.ts < b.ts || (a.ts == b.ts && (a.actor < b.actor || (a.actor == b.actor && a.value < b.value))) {
		return b
	}
	return a
}

func crdtGSetMerge(dst, a, b []uint64) int {
	i, j, k := 0, 0, 0
	for i < len(a) && j < len(b) {
		x, y := a[i], b[j]
		dst[k] = min(x, y)
		if x <= y {
			i++
		}
		if y <= x {
			j++
		}
		k++
	}
	k += copy(dst[k:], a[i:])
	k += copy(dst[k:], b[j:])
	return k
}

// ---- corpora (the twins of bridge_crdt.c) -------------------------------------

var crdtCounterActors = [3]int{8, 64, 1024}
var crdtCounterSrcs, crdtCounterDst [6][]uint64
var crdtCounterReps [6]int

type crdtSet struct {
	n, opsM, deltaM, mergeReps, syncReps int
	base, work, a, b, dst, replica       []crdtDotted
	lives, dead                          []crdtDotted
	baseVV, aVV, bVV, replicaVV          []uint64
	ops, deltaOps                        []uint64
	has                                  []bool
	offsets                              []int
	// Anti-entropy (crdt_sync.go): the sender's log, the receiver's
	// storage, and the message bytes of one run.
	shipLog   crdtSyncLog
	shipB     []crdtDotted
	shipPeer  []crdtSyncSlot
	shipDead  []crdtDotted
	shipBytes uint64
}

var crdtSets [2]*crdtSet
var crdtLWWRecords []crdtLWW
var crdtMVA, crdtMVB []crdtDotted
var crdtMVAVV, crdtMVBVV []uint64
var crdtMVReps int
var crdtGSetA, crdtGSetB, crdtGSetDst []uint64
var crdtGSetReps int

func crdtFillBase(n int, seed uint64) ([]crdtDotted, []uint64) {
	state := splitMix{seed}
	entries, vv := make([]crdtDotted, n), make([]uint64, crdtActors)
	key := uint64(0)
	for i := range entries {
		r := state.next()
		key += 1 + r%16
		actor := 2 + (r>>8)%6
		vv[actor]++
		entries[i] = crdtDotted{key, crdtDot(actor, vv[actor])}
	}
	return entries, vv
}

func crdtFillOps(m int, base []crdtDotted, seed uint64) []uint64 {
	state := splitMix{seed}
	ops := make([]uint64, m)
	top := base[len(base)-1].key
	for i := range ops {
		r := state.next()
		key := (r >> 8) % (top + 1)
		if r&2 != 0 {
			key = base[(r>>8)%uint64(len(base))].key
		}
		ops[i] = key<<1 | r&1
	}
	return ops
}

func crdtSetSetup(n, opsM, deltaM, mergeReps, syncReps int) *crdtSet {
	s := &crdtSet{n: n, opsM: opsM, deltaM: deltaM, mergeReps: mergeReps, syncReps: syncReps}
	capacity := 2*n + opsM + deltaM
	s.base, s.baseVV = crdtFillBase(n, uint64(300+n))
	s.ops = crdtFillOps(opsM, s.base, uint64(400+n))
	s.deltaOps = crdtFillOps(deltaM, s.base, uint64(500+n))
	s.work = make([]crdtDotted, 0, capacity)
	s.dst = make([]crdtDotted, capacity)
	state := splitMix{uint64(600 + n)}
	s.aVV, s.bVV = slices.Clone(s.baseVV), slices.Clone(s.baseVV)
	for _, e := range s.base {
		switch state.next() % 20 {
		case 0:
			s.aVV[0]++
			s.a = append(s.a, crdtDotted{e.key, crdtDot(0, s.aVV[0])})
		case 1:
			s.bVV[1]++
			s.b = append(s.b, crdtDotted{e.key, crdtDot(1, s.bVV[1])})
		case 2:
			s.a = append(s.a, e)
		case 3:
			s.b = append(s.b, e)
		default:
			s.a, s.b = append(s.a, e), append(s.b, e)
		}
	}
	// The delta workload: a replica of the base performs deltaM mutations as
	// actor 0, recording one delta each.
	s.replica = append(make([]crdtDotted, 0, capacity), s.base...)
	s.replicaVV = slices.Clone(s.baseVV)
	s.lives, s.has = make([]crdtDotted, deltaM), make([]bool, deltaM)
	s.offsets = make([]int, deltaM+1)
	for i, op := range s.deltaOps {
		s.offsets[i] = len(s.dead)
		if op&1 != 0 {
			s.replica, s.lives[i] = crdtAdd(s.replica, s.replicaVV, 0, op>>1, &s.dead)
			s.has[i] = true
		} else {
			s.replica = crdtRemove(s.replica, op>>1, &s.dead)
		}
	}
	s.offsets[deltaM] = len(s.dead)
	crdtShipSetup(s, capacity)
	return s
}

func crdtSetItems(name string, items, bytes uint64) {
	for _, w := range workloads {
		if w.name == name {
			w.items, w.bytes = items, bytes
		}
	}
}

func crdtSetup(scale float64) {
	for w := 0; w < 6; w++ {
		words := crdtCounterActors[w%3]
		if w >= 3 {
			words *= 2
		}
		crdtCounterReps[w] = max(scaled(scale, 1<<24)/words, 1)
		state := splitMix{uint64(100 + w)}
		crdtCounterSrcs[w] = make([]uint64, crdtSources*words)
		for i := range crdtCounterSrcs[w] {
			crdtCounterSrcs[w][i] = state.next()
		}
		crdtCounterDst[w] = make([]uint64, words)
		kind := "gcounter"
		if w >= 3 {
			kind = "pncounter"
		}
		items := uint64(crdtCounterReps[w] * words)
		crdtSetItems("crdt/"+kind+"_merge_"+itoa(crdtCounterActors[w%3]), items, items*8)
	}
	count := scaled(scale, 1000000)
	state := splitMix{200}
	crdtLWWRecords = make([]crdtLWW, count)
	for i := range crdtLWWRecords {
		crdtLWWRecords[i] = crdtLWW{state.next() % 4096, state.next() % 64, state.next()}
	}
	crdtSetItems("crdt/lww_merge", uint64(count), uint64(count)*24)

	crdtMVReps = scaled(scale, 1000000)
	state = splitMix{700}
	crdtMVAVV, crdtMVBVV = make([]uint64, 64), make([]uint64, 64)
	crdtMVA, crdtMVB = make([]crdtDotted, 8), make([]crdtDotted, 8)
	for i := uint64(0); i < 8; i++ {
		crdtMVA[i] = crdtDotted{2000*i + 1000 + state.next()%1000, crdtDot(i, 5)}
		crdtMVAVV[i] = 5
		crdtMVB[i] = crdtDotted{2000*i + state.next()%1000, crdtDot(8+i, 5)}
		crdtMVBVV[8+i] = 5
		if i < 4 {
			crdtMVBVV[i] = 5
		}
	}
	crdtSetItems("crdt/mvreg_merge", uint64(crdtMVReps), uint64(crdtMVReps)*2*8*16)

	n := scaled(scale, 100000)
	crdtGSetReps = 20
	crdtGSetA, crdtGSetB, crdtGSetDst = make([]uint64, n), make([]uint64, n), make([]uint64, 2*n)
	state = splitMix{800}
	x, y := uint64(0), uint64(0)
	for i := 0; i < n; i++ {
		x += 1 + state.next()%4
		y += 1 + state.next()%4
		crdtGSetA[i], crdtGSetB[i] = x, y
	}
	crdtSetItems("crdt/gset_merge_100k", uint64(crdtGSetReps*2*n), uint64(crdtGSetReps*2*n)*8)

	crdtSets[0] = crdtSetSetup(scaled(scale, 1000), scaled(scale, 100000), scaled(scale, 1000), 2000, 2000)
	crdtSets[1] = crdtSetSetup(scaled(scale, 100000), scaled(scale, 2000), scaled(scale, 1000), 20, 20)
	for k, suffix := range []string{"1k", "100k"} {
		s := crdtSets[k]
		crdtSetItems("crdt/orset_ops_"+suffix, uint64(s.opsM), uint64(s.opsM)*16)
		merged := uint64(s.mergeReps * (len(s.a) + len(s.b)))
		crdtSetItems("crdt/orset_merge_"+suffix, merged, merged*16)
		crdtSetItems("crdt/orset_delta_"+suffix, uint64(s.deltaM), uint64(s.deltaM)*16)
		crdtSetItems("crdt/orset_sync_full_"+suffix, uint64(s.syncReps), uint64(s.syncReps*(s.n+len(s.replica)))*16)
		crdtSetItems("crdt/sync_ship_"+suffix, s.shipLog.next, s.shipBytes)
	}
	crdtSeqSetup(scale)
	crdtCodecSetup()
}

func itoa(n int) string {
	if n == 0 {
		return "0"
	}
	var digits []byte
	for ; n > 0; n /= 10 {
		digits = append([]byte{byte('0' + n%10)}, digits...)
	}
	return string(digits)
}

// ---- workloads ----------------------------------------------------------------

func crdtCounterRun(w int) uint64 {
	dst, srcs := crdtCounterDst[w], crdtCounterSrcs[w]
	clear(dst)
	done := uint64(0)
	for r := 0; r < crdtCounterReps[w]; r++ {
		at := (r % crdtSources) * len(dst)
		if crdtVVMerge(dst, srcs[at:at+len(dst)]) {
			done++
		}
	}
	return crdtFnvWords(crdtFnvSeed^done, dst)
}

// The map-based counter: actor -> word.
func crdtCounterMapRun(w int) uint64 {
	srcs, words := crdtCounterSrcs[w], len(crdtCounterDst[w])
	state := make(map[uint32]uint64, words)
	done := uint64(0)
	for r := 0; r < crdtCounterReps[w]; r++ {
		at := (r % crdtSources) * words
		for i, word := range srcs[at : at+words] {
			if state[uint32(i)] < word {
				state[uint32(i)] = word
			}
		}
		done++
	}
	dst := make([]uint64, words)
	for actor, word := range state {
		dst[actor] = word
	}
	return crdtFnvWords(crdtFnvSeed^done, dst)
}

func crdtLWWRun() uint64 {
	var acc crdtLWW
	for _, record := range crdtLWWRecords {
		acc = crdtLWWMerge(acc, record)
	}
	return crdtFnvWords(crdtFnvSeed^uint64(len(crdtLWWRecords)), []uint64{acc.ts, acc.actor, acc.value})
}

func crdtMVRun() uint64 {
	dst, dstVV := make([]crdtDotted, 16), make([]uint64, 64)
	count := 0
	for r := 0; r < crdtMVReps; r++ {
		count = crdtDotsMerge(dst, dstVV, crdtMVA, crdtMVAVV, crdtMVB, crdtMVBVV)
	}
	return crdtFnvWords(crdtFnvDotted(crdtFnvSeed^uint64(count), dst[:count]), dstVV)
}

func crdtSetChecksum(entries []crdtDotted, vv []uint64) uint64 {
	return crdtFnvWords(crdtFnvDotted(crdtFnvSeed^uint64(len(entries)), entries), vv)
}

func crdtOpsRun(s *crdtSet) uint64 {
	work := append(s.work[:0], s.base...)
	vv := slices.Clone(s.baseVV)
	for _, op := range s.ops {
		if op&1 != 0 {
			work, _ = crdtAdd(work, vv, 0, op>>1, nil)
		} else {
			work = crdtRemove(work, op>>1, nil)
		}
	}
	return crdtSetChecksum(work, vv)
}

func crdtMergeRun(s *crdtSet) uint64 {
	dstVV := make([]uint64, crdtActors)
	count := 0
	for r := 0; r < s.mergeReps; r++ {
		count = crdtDotsMerge(s.dst, dstVV, s.a, s.aVV, s.b, s.bVV)
	}
	return crdtSetChecksum(s.dst[:count], dstVV)
}

// The map-based dot store: entries and contexts as maps, joined by
// definition, then sorted into the canonical layout for the checksum.
func crdtMergeMapRun(s *crdtSet) uint64 {
	type side struct {
		entries map[crdtDotted]struct{}
		vv      []uint64
	}
	build := func(entries []crdtDotted, vv []uint64) side {
		m := make(map[crdtDotted]struct{}, len(entries))
		for _, e := range entries {
			m[e] = struct{}{}
		}
		return side{m, vv}
	}
	a, b := build(s.a, s.aVV), build(s.b, s.bVV)
	var out []crdtDotted
	for r := 0; r < s.mergeReps; r++ {
		joined := make(map[crdtDotted]struct{}, len(a.entries))
		for e := range a.entries {
			if _, both := b.entries[e]; both || !crdtCovers(b.vv, nil, e.dot) {
				joined[e] = struct{}{}
			}
		}
		for e := range b.entries {
			if _, both := a.entries[e]; both || !crdtCovers(a.vv, nil, e.dot) {
				joined[e] = struct{}{}
			}
		}
		out = out[:0]
		for e := range joined {
			out = append(out, e)
		}
		slices.SortFunc(out, crdtCompare)
	}
	dstVV := make([]uint64, crdtActors)
	for i := range dstVV {
		dstVV[i] = max(s.aVV[i], s.bVV[i])
	}
	return crdtSetChecksum(out, dstVV)
}

func crdtDeltaRun(s *crdtSet) uint64 {
	work := append(s.work[:0], s.base...)
	vv := slices.Clone(s.baseVV)
	var cloud []uint64
	for i := range s.lives {
		work, cloud = crdtApplyDelta(work, vv, cloud, s.has[i], s.lives[i], s.dead[s.offsets[i]:s.offsets[i+1]])
	}
	if len(cloud) != 0 {
		return 0
	}
	return crdtSetChecksum(work, vv)
}

func crdtSyncRun(s *crdtSet) uint64 {
	dstVV := make([]uint64, crdtActors)
	count := 0
	for r := 0; r < s.syncReps; r++ {
		count = crdtDotsMerge(s.dst, dstVV, s.base, s.baseVV, s.replica, s.replicaVV)
	}
	return crdtSetChecksum(s.dst[:count], dstVV)
}

func crdtGSetRun() uint64 {
	count := 0
	for r := 0; r < crdtGSetReps; r++ {
		count = crdtGSetMerge(crdtGSetDst, crdtGSetA, crdtGSetB)
	}
	return crdtFnvWords(crdtFnvSeed^uint64(count), crdtGSetDst[:count])
}

func init() {
	for w, name := range []string{"gcounter_merge_8", "gcounter_merge_64", "gcounter_merge_1024", "pncounter_merge_8", "pncounter_merge_64", "pncounter_merge_1024"} {
		register("crdt/"+name, "go", crdtSetup, func() uint64 { return crdtCounterRun(w) })
		if w < 3 {
			register("crdt/"+name, "go-map", crdtSetup, func() uint64 { return crdtCounterMapRun(w) })
		}
	}
	register("crdt/lww_merge", "go", crdtSetup, crdtLWWRun)
	register("crdt/mvreg_merge", "go", crdtSetup, crdtMVRun)
	for k, suffix := range []string{"1k", "100k"} {
		register("crdt/orset_ops_"+suffix, "go", crdtSetup, func() uint64 { return crdtOpsRun(crdtSets[k]) })
		register("crdt/orset_merge_"+suffix, "go", crdtSetup, func() uint64 { return crdtMergeRun(crdtSets[k]) })
		register("crdt/orset_merge_"+suffix, "go-map", crdtSetup, func() uint64 { return crdtMergeMapRun(crdtSets[k]) })
		register("crdt/orset_delta_"+suffix, "go", crdtSetup, func() uint64 { return crdtDeltaRun(crdtSets[k]) })
		register("crdt/orset_sync_full_"+suffix, "go", crdtSetup, func() uint64 { return crdtSyncRun(crdtSets[k]) })
		register("crdt/sync_ship_"+suffix, "go", crdtSetup, func() uint64 { return crdtShipRun(crdtSets[k]) })
	}
	register("crdt/gset_merge_100k", "go", crdtSetup, crdtGSetRun)
}
