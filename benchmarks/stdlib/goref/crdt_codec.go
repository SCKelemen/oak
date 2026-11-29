package main

import "encoding/binary"

// The Go twins of the crdt package's canonical encoding
// (stdlib/crdt_codec.oak; docs/spec/106-crdt.md section 14): the same
// algorithms over slices, with encoding/binary for the integers. An
// encoder validates the state, sizes the encoding, then writes it; a
// decoder checks the whole input before it stores anything. The checksums
// must equal the Oak side's, so the bytes are compared across the two
// implementations on every run.

const (
	crdtEncGSet  = 6
	crdtEncDots  = 8
	crdtEncSeq   = 9
	crdtSeqMax   = uint64(1)<<48 - 1
	crdtActorMax = 65536
)

func crdtEncSize(v uint64) int {
	n := 1
	for v >= 128 {
		v >>= 7
		n++
	}
	return n
}

// crdtEncOpen is the position after the header, or 0.
func crdtEncOpen(src []byte, tag byte) int {
	if len(src) >= 2 && src[0] == 1 && src[1] == tag {
		return 2
	}
	return 0
}

// crdtEncGet reads one minimal LEB128 integer at `at`; position 0 is the
// failed reader and stays failed.
func crdtEncGet(src []byte, at int) (uint64, int) {
	if at == 0 || at >= len(src) {
		return 0, 0
	}
	if b := src[at]; b < 128 {
		return uint64(b), at + 1
	}
	v, n := binary.Uvarint(src[at:])
	if n <= 0 || src[at+n-1] == 0 {
		return 0, 0
	}
	return v, at + n
}

func crdtEncHead(dst []byte, tag byte) int {
	dst[0], dst[1] = 1, tag
	return 2
}

// ---- G-Set -------------------------------------------------------------------

func crdtGSetGap(items []uint64, i int) uint64 {
	if i == 0 {
		return items[0]
	}
	return items[i] - items[i-1] - 1
}

func crdtGSetEncode(dst []byte, items []uint64) int {
	for i := 1; i < len(items); i++ {
		if items[i-1] >= items[i] {
			return -1
		}
	}
	size := 2 + crdtEncSize(uint64(len(items)))
	for i := range items {
		size += crdtEncSize(crdtGSetGap(items, i))
	}
	if size > len(dst) {
		return -1
	}
	at := crdtEncHead(dst, crdtEncGSet)
	at += binary.PutUvarint(dst[at:], uint64(len(items)))
	for i := range items {
		at += binary.PutUvarint(dst[at:], crdtGSetGap(items, i))
	}
	return at
}

func crdtGSetDecode(items []uint64, src []byte) int {
	count, at := crdtEncGet(src, crdtEncOpen(src, crdtEncGSet))
	body := at
	ok, prev := true, uint64(0)
	for i := uint64(0); ok && at != 0 && i < count; i++ {
		var gap uint64
		gap, at = crdtEncGet(src, at)
		if i == 0 {
			prev = gap
		} else {
			ok = prev != ^uint64(0) && gap <= ^uint64(0)-prev-1
			prev += gap + 1
		}
	}
	if !ok || at == 0 || at != len(src) || count > uint64(len(items)) {
		return -1
	}
	at, prev = body, 0
	for i := 0; i < int(count); i++ {
		var gap uint64
		gap, at = crdtEncGet(src, at)
		if i == 0 {
			prev = gap
		} else {
			prev += gap + 1
		}
		items[i] = prev
	}
	return int(count)
}

// ---- dot store -----------------------------------------------------------------

func crdtDotsValid(entries []crdtDotted, vv, cloud []uint64) bool {
	if len(vv) > crdtActorMax {
		return false
	}
	for _, w := range vv {
		if w > crdtSeqMax {
			return false
		}
	}
	for i, d := range cloud {
		actor := d >> 48
		if actor >= uint64(len(vv)) || (i > 0 && cloud[i-1] >= d) || d&crdtSeqMax <= vv[actor]+1 {
			return false
		}
	}
	for i, e := range entries {
		if e.dot&crdtSeqMax == 0 || e.dot>>48 >= uint64(len(vv)) || !crdtCovers(vv, cloud, e.dot) {
			return false
		}
		if i > 0 && !crdtLess(entries[i-1], e) {
			return false
		}
	}
	return true
}

func crdtDotsEncode(dst []byte, entries []crdtDotted, vv, cloud []uint64) int {
	if !crdtDotsValid(entries, vv, cloud) {
		return -1
	}
	size := 2 + crdtEncSize(uint64(len(vv))) + crdtEncSize(uint64(len(cloud))) + crdtEncSize(uint64(len(entries))) + 8*(len(vv)+len(cloud))
	key := uint64(0)
	for _, e := range entries {
		size += crdtEncSize(e.key-key) + crdtEncSize(e.dot>>48) + crdtEncSize(e.dot&crdtSeqMax)
		key = e.key
	}
	if size > len(dst) {
		return -1
	}
	at := crdtEncHead(dst, crdtEncDots)
	at += binary.PutUvarint(dst[at:], uint64(len(vv)))
	at += binary.PutUvarint(dst[at:], uint64(len(cloud)))
	at += binary.PutUvarint(dst[at:], uint64(len(entries)))
	for _, w := range vv {
		binary.LittleEndian.PutUint64(dst[at:], w)
		at += 8
	}
	for _, d := range cloud {
		binary.LittleEndian.PutUint64(dst[at:], d)
		at += 8
	}
	key = 0
	for _, e := range entries {
		at += binary.PutUvarint(dst[at:], e.key-key)
		at += binary.PutUvarint(dst[at:], e.dot>>48)
		at += binary.PutUvarint(dst[at:], e.dot&crdtSeqMax)
		key = e.key
	}
	return at
}

// crdtDotsDecode returns the entry and cloud counts, or -1.
func crdtDotsDecode(entries []crdtDotted, vv, cloud []uint64, src []byte) (int, int) {
	actors, at := crdtEncGet(src, crdtEncOpen(src, crdtEncDots))
	clouded, at := crdtEncGet(src, at)
	count, at := crdtEncGet(src, at)
	if at == 0 || actors > crdtActorMax || clouded > uint64(len(src)) || count > uint64(len(src)) || 8*(actors+clouded) > uint64(len(src)-at) {
		return -1, -1
	}
	vvAt := at
	cloudAt := vvAt + 8*int(actors)
	word := func(at int) uint64 { return binary.LittleEndian.Uint64(src[at:]) }
	seen := func(dot uint64) bool {
		if dot&crdtSeqMax <= word(vvAt+8*int(dot>>48)) {
			return true
		}
		lo, hi := 0, int(clouded)
		for lo < hi {
			mid := lo + (hi-lo)/2
			if word(cloudAt+8*mid) < dot {
				lo = mid + 1
			} else {
				hi = mid
			}
		}
		return lo < int(clouded) && word(cloudAt+8*lo) == dot
	}
	for i := 0; i < int(actors); i++ {
		if word(vvAt+8*i) > crdtSeqMax {
			return -1, -1
		}
	}
	below := uint64(0)
	for i := 0; i < int(clouded); i++ {
		d := word(cloudAt + 8*i)
		if d>>48 >= actors || (i > 0 && below >= d) || d&crdtSeqMax <= word(vvAt+8*int(d>>48))+1 {
			return -1, -1
		}
		below = d
	}
	body := cloudAt + 8*int(clouded)
	at = body
	key, last := uint64(0), uint64(0)
	for i := uint64(0); at != 0 && i < count; i++ {
		var delta, actor, seq uint64
		delta, at = crdtEncGet(src, at)
		actor, at = crdtEncGet(src, at)
		seq, at = crdtEncGet(src, at)
		if delta > ^uint64(0)-key || actor >= actors || seq == 0 || seq > crdtSeqMax {
			return -1, -1
		}
		dot := actor<<48 | seq
		if (i != 0 && delta == 0 && last >= dot) || !seen(dot) {
			return -1, -1
		}
		key += delta
		last = dot
	}
	if at != len(src) || int(actors) != len(vv) || count > uint64(len(entries)) || clouded > uint64(len(cloud)) {
		return -1, -1
	}
	for i := range vv {
		vv[i] = word(vvAt + 8*i)
	}
	for i := 0; i < int(clouded); i++ {
		cloud[i] = word(cloudAt + 8*i)
	}
	at, key = body, 0
	for i := 0; i < int(count); i++ {
		var delta, actor, seq uint64
		delta, at = crdtEncGet(src, at)
		actor, at = crdtEncGet(src, at)
		seq, at = crdtEncGet(src, at)
		key += delta
		entries[i] = crdtDotted{key, actor<<48 | seq}
	}
	return int(count), int(clouded)
}

// ---- sequence -------------------------------------------------------------------

func crdtSeqFind(nodes []crdtSeqNode, id uint64) int {
	lo, hi := 0, len(nodes)
	for lo < hi {
		mid := lo + (hi-lo)/2
		if nodes[mid].id < id {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	if lo < len(nodes) && nodes[lo].id == id {
		return lo
	}
	return len(nodes)
}

func crdtSeqNodeOK(n crdtSeqNode) bool {
	actor := n.id >> 48
	earlierParent := n.parent < n.id || n.parent>>48 != actor
	earlierRight := n.right < n.id || n.right>>48 != actor
	shape := n.parent != 0 && n.right == n.parent
	if n.flags&1 != 0 {
		shape = n.right == 0 || n.right != n.parent
	}
	return n.id&crdtSeqMax != 0 && n.flags <= 3 && n.parent != n.id && n.right != n.id && earlierParent && earlierRight && shape
}

func crdtSeqValid(nodes []crdtSeqNode, vv []uint64) bool {
	if len(vv) > crdtActorMax || len(nodes) > 1<<31-1 {
		return false
	}
	for _, w := range vv {
		if w > crdtSeqMax {
			return false
		}
	}
	for i, n := range nodes {
		actor := n.id >> 48
		if !crdtSeqNodeOK(n) || actor >= uint64(len(vv)) || (i > 0 && nodes[i-1].id >= n.id) || n.id&crdtSeqMax > vv[actor] {
			return false
		}
		if n.parent != 0 && !(i > 0 && nodes[i-1].id == n.parent) && crdtSeqFind(nodes, n.parent) == len(nodes) {
			return false
		}
		if n.right != 0 && n.right != n.parent && crdtSeqFind(nodes, n.right) == len(nodes) {
			return false
		}
	}
	return true
}

// crdtSeqRef is ref(id) for the node of rank i.
func crdtSeqRef(nodes []crdtSeqNode, i int, id uint64) uint64 {
	if id == 0 {
		return 0
	}
	r := i - 1
	if i == 0 || nodes[r].id != id {
		r = crdtSeqFind(nodes, id)
	}
	if r < i {
		return uint64(i-r)*2 - 1
	}
	return uint64(r-i) * 2
}

// crdtSeqWalk sizes the encoding, and writes it when dst is not nil.
func crdtSeqWalk(dst []byte, nodes []crdtSeqNode, vv []uint64) int {
	at := 2
	put := func(v uint64) {
		if dst != nil {
			at += binary.PutUvarint(dst[at:], v)
		} else {
			at += crdtEncSize(v)
		}
	}
	put(uint64(len(vv)))
	put(uint64(len(nodes)))
	i := 0
	for actor := range vv {
		end := i
		for end < len(nodes) && nodes[end].id>>48 == uint64(actor) {
			end++
		}
		put(vv[actor])
		put(uint64(end - i))
		prev := uint64(0)
		for ; i < end; i++ {
			n := nodes[i]
			seq := n.id & crdtSeqMax
			skip := seq - prev - 1
			origin := n.flags&1 != 0 && n.right != 0
			link := crdtSeqRef(nodes, i, n.parent)*16 + n.flags&3
			if skip != 0 {
				link += 4
			}
			if origin {
				link += 8
			}
			put(link)
			if skip != 0 {
				put(skip - 1)
			}
			if origin {
				put(crdtSeqRef(nodes, i, n.right) - 1)
			}
			put(n.value)
			prev = seq
		}
	}
	return at
}

func crdtSeqEncode(dst []byte, nodes []crdtSeqNode, vv []uint64) int {
	if !crdtSeqValid(nodes, vv) || crdtSeqWalk(nil, nodes, vv) > len(dst) {
		return -1
	}
	crdtEncHead(dst, crdtEncSeq)
	return crdtSeqWalk(dst, nodes, vv)
}

func crdtSeqRefOK(code, rank, end, total uint64) bool {
	if code == 0 {
		return true
	}
	d := code / 2
	if code&1 != 0 {
		return d < rank
	}
	return d >= end-rank && d < total-rank
}

func crdtSeqUnref(code uint64, rank int) uint64 {
	if code == 0 {
		return 0
	}
	if code&1 != 0 {
		return uint64(rank) - code/2
	}
	return uint64(rank) + code/2 + 1
}

// crdtSeqRow reads one node: its link, the sequence numbers it skips, the
// ref of its right origin (0: none), its value, and the position after it
// (0: failed).
func crdtSeqRow(src []byte, at int) (link, skip, origin, value uint64, next int) {
	link, at = crdtEncGet(src, at)
	if link&4 != 0 {
		skip, at = crdtEncGet(src, at)
		if skip == ^uint64(0) {
			at = 0
		}
		skip++
	}
	if link&8 != 0 {
		origin, at = crdtEncGet(src, at)
		if origin == ^uint64(0) {
			at = 0
		}
		origin++
	}
	value, at = crdtEncGet(src, at)
	return link, skip, origin, value, at
}

func crdtSeqDecode(nodes []crdtSeqNode, vv []uint64, src []byte) int {
	actors, at := crdtEncGet(src, crdtEncOpen(src, crdtEncSeq))
	total, at := crdtEncGet(src, at)
	body := at
	ok := actors <= crdtActorMax && total <= 1<<31-1
	rank := uint64(0)
	for actor := uint64(0); ok && at != 0 && actor < actors; actor++ {
		var word, block uint64
		word, at = crdtEncGet(src, at)
		block, at = crdtEncGet(src, at)
		ok = word <= crdtSeqMax && block <= total-rank
		end, seq := rank+block, uint64(0)
		for ; ok && at != 0 && rank < end; rank++ {
			var link, skip, origin uint64
			link, skip, origin, _, at = crdtSeqRow(src, at)
			parent := link >> 4
			ok = skip < word-seq && crdtSeqRefOK(parent, rank, end, total)
			if link&1 != 0 {
				ok = ok && (origin == 0 || (origin != parent && crdtSeqRefOK(origin, rank, end, total)))
			} else {
				ok = ok && parent != 0 && origin == 0
			}
			seq += skip + 1
		}
	}
	if !ok || at == 0 || at != len(src) || rank != total || int(actors) != len(vv) || total > uint64(len(nodes)) {
		return -1
	}
	at = body
	at2 := 0
	for actor := range vv {
		var word, block uint64
		word, at = crdtEncGet(src, at)
		block, at = crdtEncGet(src, at)
		vv[actor] = word
		seq := uint64(0)
		for end := at2 + int(block); at2 < end; at2++ {
			var link, skip, origin, value uint64
			link, skip, origin, value, at = crdtSeqRow(src, at)
			seq += skip + 1
			parent := crdtSeqUnref(link>>4, at2)
			from := parent
			if link&1 != 0 {
				from = crdtSeqUnref(origin, at2)
			}
			nodes[at2] = crdtSeqNode{uint64(actor)<<48 | seq, parent, from, value, link & 3}
		}
	}
	for i := 0; i < int(total); i++ {
		if p := nodes[i].parent; p != 0 {
			nodes[i].parent = nodes[p-1].id
		}
		if r := nodes[i].right; r != 0 {
			nodes[i].right = nodes[r-1].id
		}
	}
	return int(total)
}

// ---- corpora and runs (the twins of bridge_crdt.c) ----------------------------------

type crdtWire struct {
	bytes, work    []byte
	elements, reps int
	// The decode destinations.
	items   []uint64
	entries []crdtDotted
	nodes   []crdtSeqNode
	vv      []uint64
}

var crdtWires [4]*crdtWire
var crdtCodecEdited *crdtSeq
var crdtCodecNames = [4]string{"gset_100k", "orset_100k", "seq_typed_100k", "seq_edited_1k"}

func crdtCodecEncode(k int, dst []byte) int {
	switch k {
	case 0:
		return crdtGSetEncode(dst, crdtGSetA)
	case 1:
		return crdtDotsEncode(dst, crdtSets[1].base, crdtSets[1].baseVV, nil)
	case 2:
		return crdtSeqEncode(dst, crdtSeqs[1].base.nodes, crdtSeqs[1].base.vv)
	}
	return crdtSeqEncode(dst, crdtCodecEdited.nodes, crdtCodecEdited.vv)
}

// crdtCodecSetup runs after the sets and the sequences are built.
func crdtCodecSetup() {
	c := crdtSeqs[0]
	crdtCodecEdited = newCrdtSeq(c.capacity)
	crdtCodecEdited.copyFrom(c.base)
	crdtCodecEdited.edit(1, c.ops)
	elements := [4]int{len(crdtGSetA), len(crdtSets[1].base), len(crdtSeqs[1].base.nodes), len(crdtCodecEdited.nodes)}
	reps := [4]int{20, 20, 20, 500}
	for k := range crdtWires {
		w := &crdtWire{bytes: make([]byte, 40*elements[k]+128), elements: elements[k], reps: reps[k]}
		n := crdtCodecEncode(k, w.bytes)
		if n < 0 {
			panic("crdt: encoding a corpus failed")
		}
		w.bytes = w.bytes[:n]
		w.work = make([]byte, n+64)
		w.vv = make([]uint64, crdtActors)
		switch k {
		case 0:
			w.items = make([]uint64, elements[k])
		case 1:
			w.entries = make([]crdtDotted, elements[k])
		default:
			w.nodes = make([]crdtSeqNode, elements[k])
		}
		crdtWires[k] = w
		for _, direction := range []string{"encode", "decode"} {
			crdtSetItems("crdt/"+direction+"_"+crdtCodecNames[k], uint64(w.reps*w.elements), uint64(w.reps*n))
		}
	}
}

func crdtFnvBytes(acc uint64, b []byte) uint64 {
	for _, x := range b {
		acc = (acc ^ uint64(x)) * 1099511628211
	}
	return acc
}

func crdtCodecEncodeRun(k int) uint64 {
	w := crdtWires[k]
	dst := w.work
	n := 0
	for r := 0; r < w.reps; r++ {
		n = crdtCodecEncode(k, dst)
	}
	if n < 0 {
		return 0
	}
	return crdtFnvBytes(crdtFnvSeed^uint64(n), dst[:n])
}

func crdtCodecDecodeRun(k int) uint64 {
	w := crdtWires[k]
	vv := w.vv
	switch k {
	case 0:
		items := w.items
		n := 0
		for r := 0; r < w.reps; r++ {
			n = crdtGSetDecode(items, w.bytes)
		}
		if n < 0 {
			return 0
		}
		return crdtFnvWords(crdtFnvSeed^uint64(n), items[:n])
	case 1:
		entries := w.entries
		n := 0
		for r := 0; r < w.reps; r++ {
			n, _ = crdtDotsDecode(entries, vv, nil, w.bytes)
		}
		if n < 0 {
			return 0
		}
		return crdtSetChecksum(entries[:n], vv)
	}
	nodes := w.nodes
	n := 0
	for r := 0; r < w.reps; r++ {
		n = crdtSeqDecode(nodes, vv, w.bytes)
	}
	if n < 0 {
		return 0
	}
	acc := crdtFnvSeed ^ uint64(n)
	for _, node := range nodes[:n] {
		acc = (acc ^ node.id) * 1099511628211
		acc = (acc ^ node.parent) * 1099511628211
		acc = (acc ^ node.right) * 1099511628211
		acc = (acc ^ node.value) * 1099511628211
		acc = (acc ^ node.flags) * 1099511628211
	}
	return crdtFnvWords(acc, vv)
}

func init() {
	for k, name := range crdtCodecNames {
		register("crdt/encode_"+name, "go", crdtSetup, func() uint64 { return crdtCodecEncodeRun(k) })
		register("crdt/decode_"+name, "go", crdtSetup, func() uint64 { return crdtCodecDecodeRun(k) })
	}
}
