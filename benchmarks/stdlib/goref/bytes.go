package main

import "bytes"

func init() {
	widths := [...]int{17, 1025}
	var corpus [2][]byte
	var jobs [2]*workload
	sizes := [...]int{9, 257}
	var patterns, records [2][]byte
	var matches [2]*workload
	offsets := [...]int{0, 3, 7}
	setup := func(scale float64) {
		for j, size := range sizes {
			width := size + 7
			count := scaled(scale, 4194304/width)
			patterns[j] = fillBytes(size, 42)
			records[j] = make([]byte, count*width)
			for i := range count {
				at := i*width + offsets[i%3]
				copy(records[j][at:at+size], patterns[j])
				switch i % 4 {
				case 2:
					records[j][at] ^= 0xff
				case 3:
					records[j][at+size-1] ^= 0xff
				}
			}
			matches[j].items, matches[j].bytes = uint64(count), uint64(count*size)
		}
		for j, width := range widths {
			count := scaled(scale, 4194304/width)
			data := make([]byte, count*width)
			for i := range count {
				row := data[i*width : (i+1)*width]
				needle := byte(1 + i%255)
				switch i % 4 {
				case 0:
					row[width-1] = needle
				case 1:
					row[width/2] = needle
				case 2:
					row[0] = needle
				}
			}
			corpus[j] = data
			jobs[j].items, jobs[j].bytes = uint64(count), uint64(len(data))
		}
	}
	for j, name := range []string{"bytes/find_last_short", "bytes/find_last_long"} {
		jobs[j] = register(name, "go", setup, func() uint64 {
			width, data := widths[j], corpus[j]
			var sum uint64
			for i, at := 0, 0; at < len(data); i, at = i+1, at+width {
				index := bytes.LastIndexByte(data[at:at+width], byte(1+i%255))
				sum = sum*31 + uint64(index+1)
			}
			return sum
		})
	}
	for j, name := range []string{"bytes/match_short", "bytes/match_long"} {
		matches[j] = register(name, "go", setup, func() uint64 {
			p, data := patterns[j], records[j]
			width := len(p) + 7
			var sum uint64
			for i, at := 0, 0; at < len(data); i, at = i+1, at+width {
				row := data[at : at+width]
				var yes bool
				switch i % 3 {
				case 0:
					yes = bytes.HasPrefix(row, p)
				case 1:
					yes = bytes.HasPrefix(row[3:], p)
				case 2:
					yes = bytes.HasSuffix(row, p)
				}
				sum *= 31
				if yes {
					sum++
				}
			}
			return sum
		})
	}
}
