package main

import (
	"bufio"
	"bytes"
)

func init() {
	var input [2][]byte
	var cases [2]*workload
	setup := func(scale float64) {
		for i, width := range [...]int{32, 4096} {
			count := scaled(scale, 4194304/width)
			data := bytes.Repeat([]byte{'x'}, count*width)
			for row := range count {
				end := (row + 1) * width
				data[end-1] = '\n'
				if row%2 == 1 {
					data[end-2] = '\r'
				}
			}
			input[i] = data
			cases[i].items, cases[i].bytes = uint64(count), uint64(len(data))
		}
	}
	for i, name := range [...]string{"bufio/short", "bufio/long"} {
		cases[i] = register(name, "go", setup, func() uint64 {
			var sum uint64
			for rest := input[i]; len(rest) > 0; {
				n, token, _ := bufio.ScanLines(rest, true)
				sum = sum*31 + uint64(len(token))
				rest = rest[n:]
			}
			return sum
		})
	}
}
