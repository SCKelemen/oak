package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"regexp"
	"unsafe"
)

var patterns handles[*regexp.Regexp]

//export oak_regex_compile
func oak_regex_compile(p unsafe.Pointer, n C.size_t) C.int64_t {
	// Regexp retains its expression. Take an owned copy across the FFI.
	re, err := regexp.Compile(textAt(p, n))
	if err != nil {
		return -1
	}
	return C.int64_t(patterns.add(re))
}

//export oak_regex_match
func oak_regex_match(id C.int64_t, p unsafe.Pointer, n C.size_t) C.int64_t {
	re, ok := patterns.get(int64(id))
	if !ok {
		return -1
	}
	if re.Match(bytesAt(p, n)) {
		return 1
	}
	return 0
}

//export oak_regex_find
func oak_regex_find(id C.int64_t, p unsafe.Pointer, n C.size_t, out unsafe.Pointer, count C.size_t) C.int64_t {
	re, ok := patterns.get(int64(id))
	if !ok || count != 2 {
		return -1
	}
	loc := re.FindIndex(bytesAt(p, n))
	if loc == nil {
		return 0
	}
	*(*[2]uint32)(out) = [2]uint32{uint32(loc[0]), uint32(loc[1])}
	return 1
}

//export oak_regex_close
func oak_regex_close(id C.int64_t) { patterns.remove(int64(id)) }
