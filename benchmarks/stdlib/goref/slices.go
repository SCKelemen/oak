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
	var rows, equalRows []uint32
	var matchJob, equalJob *workload
	setup := func(scale float64) {
		rows = setupSliceRows(scale, false, &pattern, matchJob)
		equalRows = setupSliceRows(scale, true, &pattern, equalJob)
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
}
