package main

import "slices"

const sliceRowWidth = 40
const slicePatternLen = 32

func setupSliceRows(scale float64, varying bool, pattern *[slicePatternLen]uint32, job *workload) []uint32 {
	count := scaled(scale, 32768)
	rows := make([]uint32, count*sliceRowWidth)
	rng := splitMix{42}
	for j := range pattern {
		pattern[j] = uint32(rng.next())
	}
	elements := 0
	for i := range count {
		at := i*sliceRowWidth + i%9
		copy(rows[at:], pattern[:])
		n := len(pattern)
		if varying {
			n = i % (len(pattern) + 1)
		}
		if n > 0 {
			switch i % 4 {
			case 2:
				rows[at] ^= 0x10000
			case 3:
				rows[at+n-1] ^= 0x10000
			}
		}
		elements += n
	}
	job.items, job.bytes = uint64(count), uint64(elements*4)
	return rows
}

func init() {
	var pattern [slicePatternLen]uint32
	var rows, equalRows, searchRows []uint32
	const moveWidth = 256
	type move struct{ dst, src, n uint32 }
	var moves []move
	var matchJob, equalJob, mismatchJob, orderJob, firstJob, lastJob, moveJob, copyJob, fillJob *workload
	setup := func(scale float64) {
		rows = setupSliceRows(scale, false, &pattern, matchJob)
		equalRows = setupSliceRows(scale, true, &pattern, equalJob)
		mismatchJob.items, mismatchJob.bytes = equalJob.items, equalJob.bytes
		orderJob.items, orderJob.bytes = equalJob.items, equalJob.bytes
		count := scaled(scale, 32768)
		searchRows = make([]uint32, count*sliceRowWidth)
		elements := 0
		for i := range count {
			n := i % (sliceRowWidth + 1)
			row := searchRows[i*sliceRowWidth : i*sliceRowWidth+n]
			key := 0x80000000 + uint32(i)
			for j := range row {
				row[j] = key ^ uint32(j+1)
			}
			if n > 0 {
				switch i % 4 {
				case 1:
					row[0] = key
				case 2:
					row[n-1] = key
				case 3:
					row[n/4], row[n-1-n/4] = key, key
				}
			}
			elements += n
		}
		firstJob.items, firstJob.bytes = uint64(count), uint64(elements*4)
		lastJob.items, lastJob.bytes = firstJob.items, firstJob.bytes
		moves = make([]move, count)
		rng := splitMix{42}
		elements = 0
		for i := range moves {
			n := uint32(1 + rng.next()%128)
			gap := uint32(128)
			if i%4 < 2 {
				gap = 1
			}
			lo := uint32(rng.next() % uint64(moveWidth+1-n-gap))
			dst, src := lo, lo+gap
			if i%2 == 1 {
				dst, src = src, dst
			}
			moves[i] = move{dst, src, n}
			elements += int(n)
		}
		moveJob.items, moveJob.bytes = uint64(count), uint64(elements*4)
		copyJob.items, copyJob.bytes = moveJob.items, moveJob.bytes
		fillJob.items, fillJob.bytes = moveJob.items, moveJob.bytes
	}
	matchJob = register("slices/match_u32", "go", setup, func() uint64 {
		var sum uint64
		for i, pos := 0, 0; pos < len(rows); i, pos = i+1, pos+sliceRowWidth {
			row := rows[pos : pos+sliceRowWidth]
			at := i % 9
			sum *= 31
			if slices.Equal(row[at:at+len(pattern)], pattern[:]) {
				sum++
			}
		}
		return sum
	})
	equalJob = register("slices/equal_u32", "go", setup, func() uint64 {
		var sum uint64
		for i, pos := 0, 0; pos < len(equalRows); i, pos = i+1, pos+sliceRowWidth {
			at := pos + i%9
			n := i % (len(pattern) + 1)
			m := n
			if i%5 == 0 {
				m = (n + 1) % (len(pattern) + 1)
			}
			sum *= 31
			if slices.Equal(equalRows[at:at+n], pattern[:m]) {
				sum++
			}
		}
		return sum
	})
	mismatchJob = register("slices/mismatch_u32", "go", setup, func() uint64 {
		var sum uint64
		for i, pos := 0, 0; pos < len(equalRows); i, pos = i+1, pos+sliceRowWidth {
			at := pos + i%9
			n := i % (len(pattern) + 1)
			m := n
			if i%5 == 0 {
				m = (n + 1) % (len(pattern) + 1)
			}
			a, b := equalRows[at:at+n], pattern[:m]
			j := 0
			limit := min(len(a), len(b))
			for j < limit && a[j] == b[j] {
				j++
			}
			sum *= 31
			if j != n || j != m {
				sum += uint64(j + 1)
			}
		}
		return sum
	})
	orderJob = register("slices/order_u32", "go", setup, func() uint64 {
		var sum uint64
		for i, pos := 0, 0; pos < len(equalRows); i, pos = i+1, pos+sliceRowWidth {
			at := pos + i%9
			n := i % (len(pattern) + 1)
			m := n
			if i%5 == 0 {
				m = (n + 1) % (len(pattern) + 1)
			}
			sign := slices.Compare(equalRows[at:at+n], pattern[:m])
			sum = 31*sum + uint64(sign+1)
		}
		return sum
	})
	firstJob = register("slices/find_u32", "go", setup, func() uint64 {
		var sum uint64
		for i, pos := 0, 0; pos < len(searchRows); i, pos = i+1, pos+sliceRowWidth {
			n := i % (sliceRowWidth + 1)
			at := slices.Index(searchRows[pos:pos+n], 0x80000000+uint32(i))
			sum = 31*sum + uint64(at+1)
		}
		return sum
	})
	lastJob = register("slices/find_last_u32", "go", setup, func() uint64 {
		var sum uint64
		for i, pos := 0, 0; pos < len(searchRows); i, pos = i+1, pos+sliceRowWidth {
			n := i % (sliceRowWidth + 1)
			row := searchRows[pos : pos+n]
			key := 0x80000000 + uint32(i)
			sum *= 31
			for j := len(row); j > 0; j-- {
				if row[j-1] == key {
					sum += uint64(j)
					break
				}
			}
		}
		return sum
	})
	moveJob = register("slices/move_u32", "go", setup, func() uint64 {
		var row [moveWidth]uint32
		for j := range row {
			row[j] = uint32(j)
		}
		var sum uint64
		for i, m := range moves {
			row[m.src] = uint32(i)
			moved := copy(row[m.dst:m.dst+m.n], row[m.src:m.src+m.n])
			sum = 31*sum + uint64(moved) + uint64(row[m.dst+m.n-1])
		}
		for _, value := range row {
			sum = 31*sum + uint64(value)
		}
		return sum
	})
	copyJob = register("slices/copy_u32", "go", setup, func() uint64 {
		var src, dst [moveWidth]uint32
		for j := range src {
			src[j] = uint32(j + 1)
		}
		var sum uint64
		for i, m := range moves {
			src[m.src] = uint32(i)
			n := copy(dst[m.dst:], src[m.src:m.src+m.n])
			sum = 31*sum + uint64(n) + uint64(dst[m.dst+m.n-1])
		}
		for _, value := range dst {
			sum = 31*sum + uint64(value)
		}
		return sum
	})
	fillJob = register("slices/fill_u32", "go", setup, func() uint64 {
		var row [moveWidth]uint32
		var sum uint64
		for i, m := range moves {
			value := uint32(i) * 0x9e3779b9
			window := row[m.dst : m.dst+m.n]
			for j := range window {
				window[j] = value
			}
			sum = 31*sum + uint64(len(window)) + uint64(row[m.src])
		}
		for _, value := range row {
			sum = 31*sum + uint64(value)
		}
		return sum
	})
}
