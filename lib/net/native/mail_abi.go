package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import "unsafe"

//export oak_mail_parse
func oak_mail_parse(single C.uint32_t, text unsafe.Pointer, size C.size_t, rows unsafe.Pointer, count C.size_t, out unsafe.Pointer, capacity C.size_t) C.int64_t {
	// Oak keeps the string borrowed and the output spans exclusive for this call.
	n, err := writeMailAddresses(addressText(text, size), single != 0, unsafe.Slice((*mailRow)(rows), int(count)), bytesAt(out, capacity))
	if err == tooLarge {
		return -2
	}
	if err != nil {
		return -1
	}
	return C.int64_t(n)
}

//export oak_mail_validate_mailto
func oak_mail_validate_mailto(text unsafe.Pointer, size C.size_t) C.int64_t {
	n, ok := validateMailto(addressText(text, size))
	if !ok {
		return -1
	}
	return C.int64_t(n)
}
