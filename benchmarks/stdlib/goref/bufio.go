package main

import (
	"bufio"
	"bytes"
)

func init() {
	mixed := []int{1, 15, 31, 32, 33, 63, 64, 65, 95, 96, 97, 255, 1025, 4097}
	formats := [...]struct {
		name   string
		widths []int
	}{
		{"bufio/short", []int{32}},
		{"bufio/long", []int{4096}},
		{"bufio/mixed", mixed},
		{"bufio/reader_mixed", mixed},
	}
	var inputs [len(formats)][]byte
	var cases [len(formats)]*workload
	setup := func(scale float64) {
		for j, tc := range formats {
			cycle := 0
			for _, width := range tc.widths {
				cycle += width
			}
			repeats := scaled(scale, 4194304/cycle)
			input := bytes.Repeat([]byte{'x'}, repeats*cycle)
			end := 0
			for i := range repeats * len(tc.widths) {
				width := tc.widths[i%len(tc.widths)]
				end += width
				input[end-1] = '\n'
				if i%2 == 1 && width > 1 {
					input[end-2] = '\r'
				}
			}
			inputs[j] = input
			cases[j].items, cases[j].bytes = uint64(repeats*len(tc.widths)), uint64(len(input))
		}
	}
	for j, tc := range formats {
		cases[j] = register(tc.name, "go", setup, func() uint64 {
			var sum uint64
			if tc.name == "bufio/reader_mixed" {
				var scratch [8192]byte
				scanner := bufio.NewScanner(bytes.NewReader(inputs[j]))
				scanner.Buffer(scratch[:], len(scratch))
				for scanner.Scan() {
					sum = sum*31 + uint64(len(scanner.Bytes()))
				}
				if err := scanner.Err(); err != nil {
					panic(err)
				}
				return sum
			}
			for rest := inputs[j]; len(rest) > 0; {
				n, token, _ := bufio.ScanLines(rest, true)
				sum = sum*31 + uint64(len(token))
				rest = rest[n:]
			}
			return sum
		})
	}
}
