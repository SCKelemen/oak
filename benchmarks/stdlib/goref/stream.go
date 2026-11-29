package main

import (
	"bytes"
	"io"
)

func init() {
	var input []byte
	var w *workload
	w = register("stream/limited_frames", "go", func(scale float64) {
		frames := scaled(scale, 16384)
		input = fillBytes(frames*257, 42)
		w.items, w.bytes = uint64(frames), uint64(len(input))
	}, func() uint64 {
		src := bytes.NewReader(input)
		var chunk [64]byte
		var sum uint64
		for src.Len() > 0 {
			frame := io.LimitedReader{R: src, N: 257}
			for {
				n, err := frame.Read(chunk[:])
				if n > 0 {
					sum = sum*31 + uint64(chunk[0]) + uint64(chunk[n-1])
				}
				if err == io.EOF {
					break
				}
				if err != nil {
					panic(err)
				}
			}
		}
		return sum
	})
}
