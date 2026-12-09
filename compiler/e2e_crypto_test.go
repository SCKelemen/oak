package compiler

import (
	"bytes"
	"crypto/hkdf"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// Expected RFC outputs are literal public vectors, independent of the Go
// differential oracle. Both the interpreter and compiled Oak must match.
// Sources: https://www.rfc-editor.org/rfc/rfc4231#section-4
//
//	https://www.rfc-editor.org/rfc/rfc5869#appendix-A
func cryptoHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func cryptoSequence(start, count int) []byte {
	b := make([]byte, count)
	for i := range b {
		b[i] = byte(start + i)
	}
	return b
}

type cryptoMACVector struct{ key, message, tag []byte }

func cryptoMACProgram(vectors []cryptoMACVector) string {
	var s strings.Builder
	s.WriteString("import(\"crypto/hmac\")\nimport(\"crypto/subtle\")\nprefix_equal: (a: []u8, b: []u8): Bool = subtle.equal(subslice(a, u32(0), len(b)), b)\nmain: (): i32 {\n")
	for _, v := range vectors {
		s.WriteString("true ? {\n")
		writeBytes(&s, "key", v.key)
		writeBytes(&s, "message", v.message)
		writeBytes(&s, "want", v.tag)
		s.WriteString("out: [33]u8\nout[32] = u8(91)\nassert(hmac.sum256(key, message, span(&out)))\n")
		s.WriteString("assert(prefix_equal(view(&out), want))\n")
		s.WriteString("assert(out[32] == u8(91))\ntrue ? { out_view: []u8 = view(&out)\nassert(hmac.verify256(key, message, subslice(out_view, u32(0), u32(32)))) }\n")
		s.WriteString("out[31] = out[31] ^ u8(1)\ntrue ? { out_view: []u8 = view(&out)\nassert(!hmac.verify256(key, message, subslice(out_view, u32(0), u32(32)))) }\n")
		s.WriteString("true ? { out_view: []u8 = view(&out)\nassert(!hmac.verify256(key, message, subslice(out_view, u32(0), u32(31)))) }\nassert(!hmac.verify256(key, message, view(&out)))\n")
		a, b := len(v.message)/3, 2*len(v.message)/3
		fmt.Fprintf(&s, "assert(hmac.sum256_parts(key, subslice(message, u32(0), u32(%d)), subslice(message, u32(%d), u32(%d)), subslice(message, u32(%d), u32(%d)), span(&out)))\n", a, a, b-a, b, len(v.message)-b)
		s.WriteString("assert(prefix_equal(view(&out), want))\n")
		s.WriteString("small: [31]u8\ni: u32 = 0\nwhile i < u32(31) { small[i] = u8(91)\ni = i + u32(1) }\nassert(!hmac.sum256(key, message, span(&small)))\ni = u32(0)\nwhile i < u32(31) { assert(small[i] == u8(91))\ni = i + u32(1) }\n}\n")
	}
	s.WriteString("42\n}\n")
	return s.String()
}

func TestE2ECryptoHMACRFC4231(t *testing.T) {
	repeat := func(b byte, n int) []byte { return bytes.Repeat([]byte{b}, n) }
	v := []cryptoMACVector{
		{repeat(0x0b, 20), []byte("Hi There"), cryptoHex(t, "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")},
		{[]byte("Jefe"), []byte("what do ya want for nothing?"), cryptoHex(t, "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")},
		{repeat(0xaa, 20), repeat(0xdd, 50), cryptoHex(t, "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe")},
		{cryptoSequence(1, 25), repeat(0xcd, 50), cryptoHex(t, "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b")},
		{repeat(0x0c, 20), []byte("Test With Truncation"), cryptoHex(t, "a3b6167473100ee06e0c796c2955552b")},
		{repeat(0xaa, 131), []byte("Test Using Larger Than Block-Size Key - Hash Key First"), cryptoHex(t, "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54")},
		{repeat(0xaa, 131), []byte("This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm."), cryptoHex(t, "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2")},
	}
	runHashProgram(t, "crypto_hmac_rfc4231", cryptoMACProgram(v))
}

func TestE2ECryptoHMACDifferential(t *testing.T) {
	rng := rand.New(rand.NewSource(4231))
	var v []cryptoMACVector
	for i, n := range []int{0, 1, 31, 32, 55, 56, 63, 64, 65, 127, 128, 129} {
		key := make([]byte, []int{0, 1, 32, 63, 64, 65, 131}[i%7])
		message := make([]byte, n)
		rng.Read(key)
		rng.Read(message)
		oracle := hmac.New(sha256.New, key)
		oracle.Write(message)
		v = append(v, cryptoMACVector{key, message, oracle.Sum(nil)})
	}
	runHashProgram(t, "crypto_hmac_go", cryptoMACProgram(v))
}

type cryptoKDFVector struct{ ikm, salt, info, prk, okm []byte }

func cryptoKDFProgram(vectors []cryptoKDFVector) string {
	var s strings.Builder
	s.WriteString("import(\"crypto/hkdf\")\nimport(\"crypto/subtle\")\nprefix_equal: (a: []u8, b: []u8): Bool = subtle.equal(subslice(a, u32(0), len(b)), b)\nmain: (): i32 {\n")
	for _, v := range vectors {
		s.WriteString("true ? {\n")
		writeBytes(&s, "ikm", v.ikm)
		writeBytes(&s, "salt", v.salt)
		writeBytes(&s, "info", v.info)
		writeBytes(&s, "want_prk", v.prk)
		writeBytes(&s, "want_okm", v.okm)
		s.WriteString("prk: [33]u8\nprk[32] = u8(91)\nassert(hkdf.extract256(salt, ikm, span(&prk)))\nassert(prk[32] == u8(91))\nassert(prefix_equal(view(&prk), want_prk))\nprk_view: []u8 = view(&prk)\n")
		fmt.Fprintf(&s, "out: [%d]u8\nassert(hkdf.expand256(subslice(prk_view, u32(0), u32(32)), info, span(&out)))\nassert(subtle.equal(view(&out), want_okm))\n", len(v.okm))
		s.WriteString("assert(hkdf.key256(salt, ikm, info, span(&out)))\nassert(subtle.equal(view(&out), want_okm))\n}\n")
	}
	s.WriteString("42\n}\n")
	return s.String()
}

func TestE2ECryptoHKDFRFC5869(t *testing.T) {
	ikm := bytes.Repeat([]byte{0x0b}, 22)
	v := []cryptoKDFVector{
		{ikm, cryptoSequence(0, 13), cryptoSequence(0xf0, 10), cryptoHex(t, "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"), cryptoHex(t, "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865")},
		{cryptoSequence(0, 80), cryptoSequence(0x60, 80), cryptoSequence(0xb0, 80), cryptoHex(t, "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"), cryptoHex(t, "b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71cc30c58179ec3e87c14c01d5c1f3434f1d87")},
		{ikm, nil, nil, cryptoHex(t, "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"), cryptoHex(t, "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8")},
	}
	runHashProgram(t, "crypto_hkdf_rfc5869", cryptoKDFProgram(v))
}

func TestE2ECryptoHKDFLimits(t *testing.T) {
	// Exercise the 255-block boundary in compiled Oak and compare every byte
	// with Go. The smaller RFC cases also execute in the interpreter.
	prk := cryptoSequence(0, 32)
	var s strings.Builder
	s.WriteString("import(\"crypto/hkdf\")\nmain: (): i32 {\n")
	writeBytes(&s, "prk", prk)
	s.WriteString("empty: []u8 = subslice(prk, u32(0), u32(0))\n")
	for _, n := range []int{0, 1, 31, 32, 33, 8160} {
		want, err := hkdf.Expand(sha256.New, prk, "", n)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&s, "true ? {\nout: [%d]u8\nout[%d] = u8(91)\nassert(hkdf.expand256(prk, empty, span(&out)[u32(0):u32(%d)]))\nassert(out[%d] == u8(91))\n", n+1, n, n, n)
		// A generated expected array keeps the final full-length comparison a
		// loop rather than thousands of control-flow nodes.
		writeBytes(&s, "want", want)
		s.WriteString("i: u32 = 0\nwhile i < len(want) { assert(out[i] == want[i])\ni = i + u32(1) }\n}\n")
	}
	s.WriteString(`
too_long: [8161]u8
i: u32 = 0
while i < u32(8161) { too_long[i] = u8(91)
i = i + u32(1) }
assert(!hkdf.expand256(prk, empty, span(&too_long)))
assert(!hkdf.key256(empty, prk, empty, span(&too_long)))
i = u32(0)
while i < u32(8161) { assert(too_long[i] == u8(91))
i = i + u32(1) }
small: [31]u8
i = u32(0)
while i < u32(31) { small[i] = u8(91)
i = i + u32(1) }
assert(!hkdf.extract256(empty, prk, span(&small)))
assert(!hkdf.expand256(subslice(prk, u32(0), u32(31)), empty, span(&small)))
assert(!hkdf.expand256(empty, empty, span(&small)[u32(0):u32(0)]))
i = u32(0)
while i < u32(31) { assert(small[i] == u8(91))
i = i + u32(1) }
42
}
`)
	root := writeModule(t, map[string]string{"oak.mod": "module example.com/crypto_limits\noak 0.1.0\n", "main.oak": "package main\n" + s.String()})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("crypto boundary program exited %d, abnormal=%v", code, abnormal)
	}
}

func TestE2ECryptoSubtle(t *testing.T) {
	runHashProgram(t, "crypto_subtle", `import("crypto/subtle")
main: (): i32 {
a: [32]u8
b: [32]u8
assert(subtle.equal(view(&a), view(&b)))
true ? {
av: []u8 = view(&a)
bv: []u8 = view(&b)
assert(subtle.equal(subslice(av, u32(0), u32(0)), subslice(bv, u32(0), u32(0))))
assert(!subtle.equal(av, subslice(bv, u32(0), u32(31))))
}
i: u32 = 0
while i < u32(32) {
  b[i] = u8(128)
  assert(!subtle.equal(view(&a), view(&b)))
  b[i] = u8(0)
  i = i + u32(1)
}
42
}`)
}

func TestE2ECryptoVolatileZero(t *testing.T) {
	// (a) Runtime correctness across interpreter and C backend at --opt 0..3.
	program := `import("crypto/drbg")
import("crypto/subtle")

pub scoped: (seed: []u8, out: [*]u8): Bool {
  st: [1]drbg.Drbg
  none: [1]u8
  noneview: []u8 = view(&none)
  empty: []u8 = subslice(noneview, u32(0), u32(0))
  ok: Bool = drbg.drbg_instantiate(span(&st), seed) && drbg.drbg_generate(span(&st), out, empty)
  drbg.drbg_uninstantiate(span(&st))
  ok
}

main: (): i32 {
  buf: [32]u8
  i: u32 = 0
  while i < u32(32) {
    buf[i] = u8_trunc_u32(i + u32(1))
    i = i + u32(1)
  }
  subtle.zero(span(&buf)[u32(0):u32(0)])
  assert(buf[0] == u8(1))
  subtle.zero(span(&buf))
  i = u32(0)
  while i < u32(32) {
    assert(buf[i] == u8(0))
    i = i + u32(1)
  }
  seed: [48]u8
  i = u32(0)
  while i < u32(48) {
    seed[i] = u8_trunc_u32(i + u32(7))
    i = i + u32(1)
  }
  out1: [32]u8
  out2: [32]u8
  assert(scoped(view(&seed), span(&out1)))
  st: [1]drbg.Drbg
  none: [1]u8
  noneview: []u8 = view(&none)
  empty: []u8 = subslice(noneview, u32(0), u32(0))
  assert(drbg.drbg_instantiate(span(&st), view(&seed)))
  assert(drbg.drbg_generate(span(&st), span(&out2), empty))
  assert(subtle.equal(view(&out1), view(&out2)))
  drbg.drbg_uninstantiate(span(&st))
  assert(!st[0].instantiated && st[0].reseed_counter == u64(0))
  i = u32(0)
  while i < u32(32) {
    assert(st[0].k[i] == u8(0) && st[0].v[i] == u8(0))
    i = i + u32(1)
  }
  assert(!drbg.drbg_generate(span(&st), span(&out2), empty))
  assert(!drbg.drbg_reseed(span(&st), view(&seed)))
  42
}
`
	runHashProgram(t, "crypto_volatile_zero", program)

	// (b) Emitted C + disassembly check at --opt 0, 1, 2, 3: Clang must retain
	// volatile zeroization in `scoped` even at -O2 and -O3.
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/zeroize\noak 0.1.0\n",
		"main.oak": "package main\n" + program,
	})
	emitted, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"volatile u8 *p", "oak_volatile_zero_bytes", "oak_volatile_zero_"} {
		if !strings.Contains(emitted, want) {
			t.Fatalf("emitted C missing %q", want)
		}
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, "zeroize.c")
	if err := os.WriteFile(cPath, []byte(emitted), 0o644); err != nil {
		t.Fatal(err)
	}
	// Negative control: the same function with the uninstantiate call
	// removed. Its zeroing stores are the initializer noise that the real
	// check must not mistake for the wipe.
	controlC := withoutScopedUninstantiate(t, emitted)
	controlCPath := filepath.Join(dir, "zeroize_control.c")
	if err := os.WriteFile(controlCPath, []byte(controlC), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, opt := range []string{"-O0", "-O1", "-O2", "-O3"} {
		binPath := filepath.Join(dir, "zeroize_"+opt[1:])
		cmd := exec.Command(cc, "-std=c99", opt, "-ffp-contract=off", keepPrivateSymbols, "-o", binPath, cPath, "-lm")
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("cc %s failed: %v\n%s", opt, err, out)
		}
		_, code, abnormal := runE2EBinary(t, binPath)
		if abnormal || code != 42 {
			t.Fatalf("zeroize %s exited (%d, abnormal=%v), want 42", opt, code, abnormal)
		}
		if opt == "-O2" || opt == "-O3" {
			disasm, ok := disassembleE2EBinary(t, binPath)
			if !ok {
				continue
			}
			body := extractDisasmSymbol(disasm, "oak_scoped")
			if body == "" {
				t.Fatalf("oak_scoped symbol not found in %s disassembly", opt)
			}
			if !strings.Contains(body, "drbg_ugenerate") {
				t.Fatalf("drbg_ugenerate call not found in oak_scoped (%s):\n%s", opt, body)
			}
			// GCC may place the wipe's cleanup block before the generate
			// call in the function's linear layout, so inspect the whole
			// body. Compare against the control to avoid counting the
			// function's ordinary initializer stores as the wipe.
			controlBin := filepath.Join(dir, "zeroize_control_"+opt[1:])
			cmd := exec.Command(cc, "-std=c99", opt, "-ffp-contract=off", keepPrivateSymbols, "-o", controlBin, controlCPath, "-lm")
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("cc control %s failed: %v\n%s", opt, err, out)
			}
			controlDisasm, ok := disassembleE2EBinary(t, controlBin)
			if !ok {
				continue
			}
			controlBody := extractDisasmSymbol(controlDisasm, "oak_scoped")
			if controlBody == "" {
				t.Fatalf("oak_scoped symbol not found in control %s disassembly", opt)
			}
			if got, control := zeroizationScore(body), zeroizationScore(controlBody); got <= control {
				t.Fatalf("dead-store elimination removed drbg_uninstantiate wipe in oak_scoped at %s (score %d, initializer-only control %d):\n%s", opt, got, control, body)
			}
		}
	}

	// (c) Negative type checks: volatile_zero rejects read-only views and
	// refined element types.
	for _, bad := range []struct {
		name string
		src  string
	}{
		{"view", "main: (): i32 { a: [4]u8; volatile_zero(view(&a)); 0 }"},
		{"arity", "main: (): i32 { volatile_zero(); 0 }"},
		{"refined", "Pos: type = u8 where value > u8(0)\nmain: (): i32 { a: [2]Pos = [2]Pos{ Pos(u8(1)), Pos(u8(2)) }; volatile_zero(span(&a)); 0 }"},
	} {
		if _, err := New().WithSource("bad_"+bad.name+".oak", bad.src).EmitC().Get(); err == nil {
			t.Fatalf("volatile_zero case %s should have been rejected", bad.name)
		}
	}
}

func TestE2ECryptoDRBGNistCAVP(t *testing.T) {
	// Official NIST CAVP HMAC_DRBG.rsp, [SHA-256], no prediction resistance,
	// 256-bit entropy, 128-bit nonce, COUNT = 0: two 1024-bit generations
	// after instantiation, executed directly in Oak (interpreted + compiled).
	entropy := cryptoHex(t, "ca851911349384bffe89de1cbdc46e6831e44d34a4fb935ee285dd14b71a7488")
	nonce := cryptoHex(t, "659ba96c601dc69fc902940805ec0ca8")
	seed := append(append([]byte{}, entropy...), nonce...)
	wantSecond := cryptoHex(t, "e528e9abf2dece54d47c7e75e5fe302149f817ea9fb4bee6f4199697d04d5b89d54fbb978a15b5c443c9ec21036d2460b6f73ebad0dc2aba6e624abf07745bc107694bb7547bb0995f70de25d6b29e2d3011bb19d27676c07162c8b5ccde0668961df86803482cb37ed6d5c0bb8d50cf1f50d476aa0458bdaba806f48be9dcb8")

	var s strings.Builder
	s.WriteString("import(\"crypto/drbg\")\nimport(\"crypto/subtle\")\nmain: (): i32 {\n")
	writeBytes(&s, "seed", seed)
	writeBytes(&s, "want", wantSecond)
	s.WriteString(`
  none: [1]u8
  none_view: []u8 = view(&none)
  empty: []u8 = subslice(none_view, u32(0), u32(0))
  st: [1]drbg.Drbg
  state: [*]drbg.Drbg = span(&st)
  state[0] = drbg.drbg_empty()
  // Uninstantiated generator refuses without mutating output.
  first: [128]u8
  i: u32 = 0
  while i < u32(128) { first[i] = u8(90); i = i + u32(1) }
  assert(!drbg.drbg_generate(state, span(&first), empty))
  i = u32(0)
  while i < u32(128) { assert(first[i] == u8(90)); i = i + u32(1) }
  // 31-byte seed is refused; 48-byte NIST seed succeeds.
  assert(!drbg.drbg_instantiate(state, subslice(seed, u32(0), u32(31))))
  assert(!state[0].instantiated)
  assert(drbg.drbg_instantiate(state, seed))
  assert(state[0].instantiated && state[0].reseed_counter == u64(1))
  // First 128-byte generate, then second 128-byte generate must match NIST CAVP COUNT=0.
  assert(drbg.drbg_generate(state, span(&first), empty))
  second: [128]u8
  assert(drbg.drbg_generate(state, span(&second), empty))
  assert(subtle.equal(view(&second), want))
  assert(state[0].reseed_counter == u64(3))
  // Reseed interval boundary: 2^48 succeeds, 2^48 + 1 refuses without mutating output.
  state[0].reseed_counter = u64(281474976710656)
  probe: [16]u8
  assert(drbg.drbg_generate(state, span(&probe), empty))
  assert(state[0].reseed_counter == u64(281474976710657))
  i = u32(0)
  while i < u32(16) { probe[i] = u8(91); i = i + u32(1) }
  assert(!drbg.drbg_generate(state, span(&probe), empty))
  i = u32(0)
  while i < u32(16) { assert(probe[i] == u8(91)); i = i + u32(1) }
  // Short reseed refused; valid 32-byte reseed resets reseed_counter to 1.
  assert(!drbg.drbg_reseed(state, subslice(seed, u32(0), u32(31))))
  assert(drbg.drbg_reseed(state, subslice(seed, u32(0), u32(32))))
  assert(state[0].reseed_counter == u64(1))
  assert(drbg.drbg_generate(state, span(&probe), empty))
  // Failed re-instantiation with a short seed wipes prior K/V state cleanly.
  assert(!drbg.drbg_instantiate(state, subslice(seed, u32(0), u32(31))))
  assert(!state[0].instantiated && state[0].reseed_counter == u64(0))
  i = u32(0)
  while i < u32(32) {
    assert(state[0].k[i] == u8(0) && state[0].v[i] == u8(0))
    i = i + u32(1)
  }
  42
}
`)
	runHashProgram(t, "crypto_drbg_cavp", s.String())

	// Compiled-only request-size boundary: 65536 bytes succeeds, 65537 bytes
	// refuses without mutating output.
	var lim strings.Builder
	lim.WriteString("package main\nimport(\"crypto/drbg\")\nmain: (): i32 {\n")
	writeBytes(&lim, "seed", seed)
	lim.WriteString(`
  none: [1]u8
  none_view: []u8 = view(&none)
  empty: []u8 = subslice(none_view, u32(0), u32(0))
  st: [1]drbg.Drbg
  state: [*]drbg.Drbg = span(&st)
  state[0] = drbg.drbg_empty()
  assert(drbg.drbg_instantiate(state, seed))
  max_buf: [65536]u8
  assert(drbg.drbg_generate(state, span(&max_buf), empty))
  over: [65537]u8
  over[0] = u8(91)
  over[65536] = u8(91)
  assert(!drbg.drbg_generate(state, span(&over), empty))
  assert(over[0] == u8(91) && over[65536] == u8(91))
  drbg.drbg_uninstantiate(state)
  42
}
`)
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/crypto_drbg_limits\noak 0.1.0\n",
		"main.oak": lim.String(),
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("drbg request-limit program exited %d, abnormal=%v", code, abnormal)
	}
}

func extractDisasmSymbol(disasm, symbol string) string {
	lines := strings.Split(disasm, "\n")
	var out []string
	capturing := false
	for _, line := range lines {
		if !capturing {
			if strings.HasPrefix(line, "_"+symbol+":") || strings.HasPrefix(line, symbol+":") || strings.Contains(line, "<"+symbol+">:") {
				capturing = true
				out = append(out, line)
			}
			continue
		}
		// Next symbol header ends the function.
		if strings.HasSuffix(line, ":") && !strings.HasPrefix(line, " ") && !strings.HasPrefix(line, "\t") {
			break
		}
		if strings.Contains(line, ">:") && !strings.HasPrefix(line, " ") && !strings.HasPrefix(line, "\t") {
			break
		}
		out = append(out, line)
	}
	return strings.Join(out, "\n")
}

// disassembleE2EBinary returns the native disassembly of binPath. The
// boolean is false when the host has no disassembler; callers keep their
// runtime checks but skip the assembly assertion.
func disassembleE2EBinary(t *testing.T, binPath string) (string, bool) {
	t.Helper()
	var (
		out []byte
		err error
	)
	if runtime.GOOS == "darwin" {
		out, err = exec.Command("otool", "-tV", binPath).CombinedOutput()
	} else if _, lookErr := exec.LookPath("objdump"); lookErr == nil {
		out, err = exec.Command("objdump", "-d", binPath).CombinedOutput()
	} else {
		return "", false
	}
	if err != nil {
		t.Fatalf("disassemble %s: %v\n%s", binPath, err, out)
	}
	return string(out), true
}

// zeroizationScore counts byte-store instructions and calls to the
// zeroization helpers. The caller compares a function with its control so
// ordinary initialization stores cancel out; an additional loop store,
// unrolled stores, or a helper call means the wipe survived.
func zeroizationScore(body string) int {
	score := 0
	for _, line := range strings.Split(body, "\n") {
		if strings.Contains(line, "strb") || strings.Contains(line, "sturb") ||
			strings.Contains(line, "movb") || strings.Contains(line, "byte ptr") {
			score++
		}
	}
	if strings.Contains(body, "volatile_zero") || strings.Contains(body, "drbg_uuninstantiate") {
		score += 1000
	}
	return score
}

// withoutScopedUninstantiate removes the uninstantiate call from the
// emitted oak_scoped function while leaving the rest of the translation
// unit untouched. It provides the negative control for the wipe check.
func withoutScopedUninstantiate(t *testing.T, emitted string) string {
	t.Helper()
	def := strings.LastIndex(emitted, "Bool oak_scoped(")
	if def < 0 {
		t.Fatal("emitted oak_scoped definition not found")
	}
	callRel := strings.Index(emitted[def:], "oak_crypto_sdrbg__drbg_uuninstantiate")
	if callRel < 0 {
		t.Fatal("oak_scoped has no drbg_uninstantiate call")
	}
	call := def + callRel
	lineStart := strings.LastIndex(emitted[:call], "\n") + 1
	lineEndRel := strings.IndexByte(emitted[call:], '\n')
	if lineEndRel < 0 {
		t.Fatal("unterminated drbg_uninstantiate call in emitted oak_scoped")
	}
	return emitted[:lineStart] + emitted[call+lineEndRel+1:]
}
