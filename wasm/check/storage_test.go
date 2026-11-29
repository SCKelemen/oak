package check

import "testing"

// Assemble independently of the Oak emitter. The fixture has one void
// function, one unshared memory, and 16 reserved bytes before public memory.
func storageFixture(instructions, global, data []byte) []byte {
	out := []byte{0, 97, 115, 109, 1, 0, 0, 0}
	out = append(out, fixtureSection(1, []byte{1, 0x60, 0, 0})...)
	out = append(out, fixtureSection(3, []byte{1, 0})...)
	out = append(out, fixtureSection(5, []byte{1, 0, 1})...)
	out = append(out, fixtureSection(6, global)...)
	exports := append([]byte{3, 6}, "memory"...)
	exports = append(exports, 2, 0, 11)
	exports = append(exports, "__heap_base"...)
	exports = append(exports, 3, 0, 1, 'f', 0, 0)
	out = append(out, fixtureSection(7, exports)...)
	body := append([]byte{0}, instructions...)
	body = append(body, 0x0b)
	code := append([]byte{1}, testU32(uint32(len(body)))...)
	out = append(out, fixtureSection(10, append(code, body...))...)
	return append(out, fixtureSection(11, data)...)
}

func TestWasmStorageValidation(t *testing.T) {
	global := []byte{1, 0x7f, 0, 0x41, 16, 0x0b}
	data := []byte{1, 0, 0x41, 0, 0x0b, 1, 42}
	// v128.load, splat, swizzle, any_true, drop
	valid := []byte{0x41, 0, 0xfd, 0, 0, 0, 0x41, 15, 0xfd, 15, 0xfd, 14, 0xfd, 83, 0x1a}
	module := storageFixture(valid, global, data)
	if _, err := ValidateProfile(module, StorageProfile); err != nil {
		t.Fatal(err)
	}
	for _, profile := range []string{Profile, TailCallProfile, MemoryProfile} {
		if _, err := ValidateProfile(module, profile); err == nil {
			t.Errorf("%s accepted storage sections", profile)
		}
	}
	for _, tc := range []struct {
		name               string
		code, global, data []byte
	}{
		{"scalar as vector", []byte{0x41, 0, 0xfd, 83, 0x1a}, global, data},
		{"nonzero copy index", []byte{0, 0xfc, 10, 0, 1}, global, data},
		{"out-of-range shuffle lane", append([]byte{0, 0xfd, 13, 32}, make([]byte, 15)...), global, data},
		{"short shuffle", []byte{0, 0xfd, 13, 0, 1, 2}, global, data},
		{"short vector constant", []byte{0xfd, 12, 42}, global, data},
		{"missing shuffle input", append(append([]byte{0x41, 0, 0xfd, 15, 0xfd, 13}, make([]byte, 16)...), 0x1a), global, data},
		{"integer operand to lane mask", []byte{0x41, 0, 0xfd, 100, 0x1a}, global, data},
		{"wide operand to i32.ctz", []byte{0x42, 0, 0x68, 0x1a}, global, data},
		{"wide operand to i32.popcnt", []byte{0x42, 0, 0x69, 0x1a}, global, data},
		{"unknown vector", []byte{0, 0xfd, 77}, global, data},
		{"unapproved vector memarg", []byte{0, 0xfd, 0, 0, 1}, global, data},
		{"mutable heap base", nil, []byte{1, 0x7f, 1, 0x41, 16, 0x0b}, data},
		{"heap base outside memory", nil, []byte{1, 0x7f, 0, 0x41, 0x80, 0x80, 4, 0x0b}, data},
		{"static bytes in public memory", nil, []byte{1, 0x7f, 0, 0x41, 0, 0x0b}, data},
		{"truncated static bytes", nil, global, data[:len(data)-1]},
		{"passive segment", nil, global, []byte{1, 1, 0}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ValidateProfile(storageFixture(tc.code, tc.global, tc.data), StorageProfile); err == nil {
				t.Fatal("invalid module accepted")
			}
		})
	}
}
