package main

import "slices"

func init() {
	const width = 40
	var pattern [32]uint32
	var rows []uint32
	var job *workload
	job = register("slices/match_u32", "go", func(scale float64) {
		count := scaled(scale, 32768)
		rows = make([]uint32, count*width)
		rng := splitMix{42}
		for j := range pattern {
			pattern[j] = uint32(rng.next())
		}
		for i := range count {
			at := i*width + i%9
			copy(rows[at:], pattern[:])
			switch i % 4 {
			case 2:
				rows[at] ^= 0x10000
			case 3:
				rows[at+len(pattern)-1] ^= 0x10000
			}
		}
		job.items, job.bytes = uint64(count), uint64(count*len(pattern)*4)
	}, func() uint64 {
		var sum uint64
		for i, pos := 0, 0; pos < len(rows); i, pos = i+1, pos+width {
			row := rows[pos : pos+width]
			at := i % 9
			sum *= 31
			if slices.Equal(row[at:at+len(pattern)], pattern[:]) {
				sum++
			}
		}
		return sum
	})
}
