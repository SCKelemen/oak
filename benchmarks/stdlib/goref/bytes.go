package main

import "bytes"

func init() {
	widths := [...]int{17, 1025}
	var corpus [2][]byte
	var jobs [2]*workload
	setup := func(scale float64) {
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
}
