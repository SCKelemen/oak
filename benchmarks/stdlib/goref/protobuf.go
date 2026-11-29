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

var repeatedWire []byte

func repeatedSetup(scale float64) {
	records := scaled(scale, 131072)
	repeatedWire = make([]byte, 0, records*9)
	for i := range records {
		repeatedWire = append(repeatedWire, 16, 7, 10, 0, 10, 3, byte(i), byte(i>>8), byte(i>>16))
	}
	for _, w := range workloads {
		if w.name == "protobuf/next_bytes" {
			w.items, w.bytes = uint64(records*2), uint64(len(repeatedWire))
		}
	}
}

func nextBytes() uint64 {
	var checksum uint64
	for at := 0; at < len(repeatedWire); {
		tag, n := binary.Uvarint(repeatedWire[at:])
		if n <= 0 || tag < 8 || tag > 0xffffffff {
			return 0
		}
		at += n
		var width uint64
		switch tag & 7 {
		case 0:
			_, n := binary.Uvarint(repeatedWire[at:])
			if n <= 0 {
				return 0
			}
			width = uint64(n)
		case 1:
			width = 8
		case 2:
			width, n = binary.Uvarint(repeatedWire[at:])
			if n <= 0 {
				return 0
			}
			at += n
		case 5:
			width = 4
		default:
			return 0
		}
		if width > uint64(len(repeatedWire)-at) {
			return 0
		}
		end := at + int(width)
		if tag == 10 {
			checksum += uint64(end)
			if width > 0 {
				checksum += uint64(repeatedWire[at])
			}
		}
		at = end
	}
	return checksum
}
