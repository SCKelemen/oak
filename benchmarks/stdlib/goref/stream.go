package main

import (
	"bytes"
	"io"
	"strconv"
)

func init() {
	var input []byte
	var w *workload
	writers := []writeBench{{width: 17}, {width: 4096}}
	setup := func(scale float64) {
		for i := range writers {
			writers[i].setup(scale)
		}
		frames := scaled(scale, 16384)
		input = fillBytes(frames*257, 42)
		w.items, w.bytes = uint64(frames), uint64(len(input))
	}
	w = register("stream/limited_frames", "go", setup, func() uint64 {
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
	for i := range writers {
		b := &writers[i]
		b.work = register("stream/write_"+strconv.Itoa(b.width), "go", setup, b.run)
	}
}

type writeBench struct {
	width    int
	work     *workload
	src, dst []byte
	checked  bool
}

func (b *writeBench) setup(scale float64) {
	blocks := scaled(scale, 4194304/b.width)
	b.src = fillBytes(blocks*b.width, 42)
	b.dst = make([]byte, 5+len(b.src)-3)
	for i := range b.dst {
		b.dst[i] = 0xa5
	}
	b.checked = false
	b.work.items, b.work.bytes = uint64(blocks), uint64(len(b.src)-3)
}

func (b *writeBench) run() uint64 {
	pos := 5
	var sum uint64
	for off := 0; off < len(b.src); off += b.width {
		n := copy(b.dst[pos:], b.src[off:off+b.width])
		pos += n
		sum = sum*31 + uint64(b.dst[pos-1]) + uint64(n)
	}
	if !b.checked {
		if pos != len(b.dst) || !bytes.Equal(b.dst[5:], b.src[:len(b.src)-3]) || !bytes.Equal(b.dst[:5], []byte{0xa5, 0xa5, 0xa5, 0xa5, 0xa5}) {
			panic("stream write preflight")
		}
		b.checked = true
	}
	return sum
}
