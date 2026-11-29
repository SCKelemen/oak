package main

import (
	"bytes"
	"io"
	"strconv"
)

func init() {
	var input []byte
	var w, headers *workload
	var headerSrc, headerDst []byte
	var checkedHeaders bool
	writers := []writeBench{{width: 17}, {width: 4096}}
	setup := func(scale float64) {
		for i := range writers {
			writers[i].setup(scale)
		}
		headerFrames := scaled(scale, 65536)
		headerSrc = fillBytes(headerFrames*61, 42)
		headerDst = make([]byte, len(headerSrc))
		checkedHeaders = false
		headers.items, headers.bytes = uint64(headerFrames), uint64(headerFrames)*8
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
	headers = register("stream/positioned_headers", "go", setup, func() uint64 {
		r := bytes.NewReader(headerSrc)
		var sum uint64
		var header [4]byte
		for at := 0; at < len(headerSrc); at += 61 {
			_, err := r.ReadAt(header[:], int64(at+3))
			if err != nil {
				panic(err)
			}
			to := len(headerDst) - 61 - at + 3
			copy(headerDst[to:to+4], header[:])
			sum = sum*31 + uint64(header[0]) + uint64(header[3])
		}
		if !checkedHeaders {
			var expected [61]byte
			for at := 0; at < len(headerDst); at += 61 {
				from := len(headerSrc) - 61 - at + 3
				copy(expected[3:7], headerSrc[from:from+4])
				if !bytes.Equal(headerDst[at:at+61], expected[:]) {
					panic("positioned headers preflight")
				}
			}
			checkedHeaders = true
		}
		return sum
	})

	var limited *workload
	var src, dst []byte
	var checked bool
	limited = register("stream/limited_writes", "go", func(scale float64) {
		frames := scaled(scale, 65536)
		src = fillBytes(frames*64, 42)
		dst = bytes.Repeat([]byte{0xa5}, len(src))
		limited.items, limited.bytes = uint64(frames), 0
		for at := 0; at < len(src); at += 64 {
			limited.bytes += uint64(src[at] % 65)
		}
		checked = false
	}, func() uint64 {
		var sum uint64
		for at := 0; at < len(src); at += 64 {
			n := copy(dst[at:at+int(src[at]%65)], src[at:at+64])
			sum = sum*31 + uint64(n) + uint64(dst[at])
		}
		if !checked {
			for at := 0; at < len(dst); at += 64 {
				n := int(src[at] % 65)
				if !bytes.Equal(dst[at:at+n], src[at:at+n]) {
					panic("limited write prefix")
				}
				for _, b := range dst[at+n : at+64] {
					if b != 0xa5 {
						panic("limited write suffix")
					}
				}
			}
			checked = true
		}
		return sum
	})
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
