package main

import "encoding/binary"

var fixedFields []uint32
var fixedValues []uint64
var fixedWire []byte

func fixedSetup(scale float64) {
	numbers := [...]uint32{1, 16, 2048, 262144, 536870911}
	count := scaled(scale, 262144)
	state := splitMix{71}
	fixedFields = make([]uint32, count)
	fixedValues = make([]uint64, count)
	size := 0
	for i := range fixedFields {
		slot := i % len(numbers)
		fixedFields[i] = numbers[slot]
		fixedValues[i] = state.next()
		size += 9 + slot
	}
	fixedWire = make([]byte, size)
	for _, w := range workloads {
		if w.name == "protobuf/put_fixed64" {
			w.items, w.bytes = uint64(count), uint64(size)
		}
	}
}

func putFixed64() uint64 {
	at := 0
	var header [binary.MaxVarintLen32]byte
	for i, field := range fixedFields {
		if field == 0 || field > 536870911 {
			return 0
		}
		n := binary.PutUvarint(header[:], uint64(field)<<3|1)
		if len(fixedWire)-at < n+8 {
			return 0
		}
		copy(fixedWire[at:], header[:n])
		at += n
		binary.LittleEndian.PutUint64(fixedWire[at:], fixedValues[i])
		at += 8
	}
	if at != len(fixedWire) {
		return 0
	}
	return fnvBytes(fixedWire)
}
