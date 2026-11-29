# stdlib-crypto: cryptography, hashing and randomness (v1.0.0 readiness)

Reviewer `stdlib-crypto`. Snapshot `specification` @ `6152059b` (`$REPO`), every
reproduction re-run with `$OAK_HEAD` (`specification` @ `40d236d3`).
**All findings reproduce at head; none is fixed at head.** Head changes no file in
scope (`git -C $REPO diff --stat 6152059b origin/specification -- stdlib codegen spec/tamarin tools/hosttests compiler/e2e_crypto_test.go compiler/e2e_hash_test.go compiler/e2e_stdlib_crc_sha_hw_test.go host_capabilities_cli_test.go`
shows one unrelated paragraph in `stdlib/README.md`; `crypto.yml` and `arm64-hosts.yml` are unchanged).

Probe programs and outputs are under
`probes/stdlib-crypto`
(called `$WORK` below). Host: darwin/arm64, Apple clang 21.0.0; also Homebrew clang 23.1.1, zig cc 0.16, deno 2.9.6.

## Bottom line

- **I found no functional defect in any primitive.** SHA-256, BLAKE3, CRC-32C, HMAC-SHA-256,
  HKDF-SHA-256 and HMAC_DRBG agree with independent references on every input I tried, on
  the hardware and the portable path, at `--opt 0..3` and on `wasip1/wasm32`; the hashes and
  the generator also through the native lane. The X25519 of PR #662, built with the head
  compiler in one configuration, passes RFC 7748 §6.1.
- **Everything around the primitives is not ready for a compatibility promise**: secrets
  are plain public records, zeroization is deleted by the optimizer, failures can be
  dropped without a diagnostic, the only UUID generator is predictable from one output,
  nothing guarantees or tests constant time, the code that actually runs on arm64 is not
  exercised by its own tests in CI, and no part of the call tree passes the verified
  native profile.
- **Recommendation (detail in section 10):** the v1 promise should cover `hash`
  (SHA-256, CRC-32C, BLAKE3 as digests with a functional-correctness contract only) and
  OS entropy (`entropynative_fill`), after the P0 items below. `crypto/subtle`, `hmac`,
  `hkdf`, `drbg` and X25519 stay outside the promise, visibly labelled experimental,
  until the evidence bar in section 10 is met.

## 1. Scope covered

**Read in full:** `stdlib/crypto/{subtle,hmac,hkdf,drbg}.oak`, `stdlib/CRYPTO.md`, `stdlib/hash.oak`,
`stdlib/hash.arm64.oakasm`, `stdlib/random.oak`, `stdlib/entropynative.oak`, `stdlib/entropysim.oak`,
`.github/workflows/crypto.yml`, `.github/workflows/checked-bitwise-bundle.yml`,
`compiler/e2e_crypto_test.go`, `compiler/e2e_hash_test.go`, `compiler/e2e_stdlib_crc_sha_hw_test.go`,
`spec/tamarin/crypto/{README.md,RESULTS.json,signed_dh.spthy,unauthenticated_dh.spthy}`,
`docs/notes/security-protocol-pocs.md`, PR #662 (description, `x25519.oak`, the test file).
**Read in part:** `stdlib/uuid.oak` (generation), `stdlib/source.go` (prelude composition),
`codegen/codegen.go:2756-2781` (entropy shim), `codegen/dispatch.go:1-140` (feature probe),
`host_capabilities_cli_test.go:210-440,590-760` (DRBG and entropy tests), `docs/spec/75-standard-library.md`
§6/§12/§15/§16, `docs/spec/83-modules.md` §6.2 and derivation, `docs/spec/93-simd.md` §6.2,
`stdlib/VERIFICATION.md` (hash/random/crypto rows), `bitwisecheck/README.md`, `tools/hosttests/main.go`,
`arm64-hosts.yml`, `stdlib.yml`, `stdlib-benchmark.yml`, `lib/rpc/tls/tls.oak`, `lib/rpc/native/{network,transport}.go` imports.

**Ran:** 14 probe modules (hash edge lengths, CAVP DRBG vector, HMAC/HKDF/DRBG cross-check, misuse,
zeroization disassembly, entropy failure on darwin and WASI, UUID seed recovery, forged hash state,
flat prelude, simulated entropy in a production build, derive on key records, unseeded generator,
verified native profile, PR #662 X25519 as a scratch package); `go run ./tools/hosttests` (list only);
`oak vet`; `oak build --verified`; `oak build --native`.

**Not covered:** execution on linux/arm64 (no user-mode QEMU; I built for it and inspected symbols only),
RV64, big-endian, the interpreter for my own probes (the repository tests cover it), building the Lean
library, running Tamarin (tools absent; I read `RESULTS.json`), `acme_request.spthy`, `stdlib/crypto/X25519.md`
of PR #662, Wycheproof files (no downloads), any statistical timing measurement (only static inspection
of generated code), `stdlib/hash_table.oak` (not a cryptographic hash).

## 2. What is solid

### 2.1 Inventory (assignment question 1)

| Primitive | Where | Declared status | Vectors and oracles in the tree | Cross-check in this review |
| --- | --- | --- | --- | --- |
| SHA-256, incremental and one-shot | `stdlib/hash.oak:142-222`; FEAT_SHA256 unit `hash.arm64.oakasm:43-194`, selected at startup (`hash.oak:102`) | tested; Lean streaming laws only | FIPS `""`, `"abc"`, the 56-byte message; Go differential at 12 lengths; hardware-vs-portable at 19 lengths | 38 lengths from 0 to 1 MiB vs `hashlib`/`shasum`: match on the hardware and portable paths; the eight edge lengths (0, 1, 55, 56, 63, 64, 65, 1 MiB) also at `--opt 0..3` and through the native lane; eleven lengths on wasm |
| BLAKE3, hash mode, 32-byte output (no keyed, derive-key or XOF mode) | `hash.oak:333-594` | tested | in-test Go reference anchored at 2 official vectors; 13 lengths | the 35 official test-vector lengths plus 55, 56 and 1 MiB vs an independent recursive Python reference: match; at lengths 0, 1, 1024, 1025, 2048 and 102400 the output equals the official digest (two are in the tree; the other four I recalled from the upstream `test_vectors.json`, not fetched) |
| CRC-32C | `hash.oak:224-331`; FEAT_CRC32 unit | tested; Lean append law | RFC 3720 check value, Go differential | bit-serial reference at the same 38 lengths: match |
| `crypto/subtle.equal` | `crypto/subtle.oak:7` | experimental, "no machine-level timing guarantee" | `TestE2ECryptoSubtle` | generated code inspected (F5) |
| HMAC-SHA-256 (`sum256`, `sum256_parts`, `verify256`) | `crypto/hmac.oak` | experimental | RFC 4231 all 7 cases, 12 Go-differential cases | 77 key/message length pairs vs Python `hmac`: match |
| HKDF-SHA-256 (`extract256`, `expand256`, `key256`) | `crypto/hkdf.oak` | experimental | RFC 5869 A.1-A.3; Go at L = 0, 1, 31, 32, 33, 8160; 8161 rejected | 24 cases incl. L = 255 and 8160: match |
| HMAC_DRBG, SP 800-90A Rev. 1 §10.1.2 | `crypto/drbg.oak` | experimental | Go reference vs one CAVP vector; Oak vs the Go reference on a 10-step script (F9) | the CAVP vector run directly through Oak: match; 65536 accepted, 65537 refused, reseed, uninstantiate |
| xoshiro256** + SplitMix64 (`random`), not cryptographic | `stdlib/random.oak` | tested; Lean step law | Go transliteration | matches the published algorithms by reading; transliterated in Python for F1 |
| OS entropy | `stdlib/entropynative.oak`, `codegen/codegen.go:2756-2781` | implemented | two runs differ (native, WASI under wasmtime) | failure injection on darwin and WASI (F2) |
| X25519 (PR #662, not merged) | `stdlib/crypto/x25519.oak` in the PR | experimental | RFC 7748 §5.2, §6.1, 1000 iterations; 64 random + 38 noncanonical + 10 low-order cases vs Go `crypto/ecdh`; field ops vs `math/big`. No Wycheproof | built as a scratch package with the head compiler: RFC 7748 §6.1 passes; ladder inspected (F5) |

There is **no AEAD, signature, SHA-512/SHA-3 or password hash** on `specification`, so assignment
question 6 has nothing to review for nonce handling or tag truncation beyond HMAC (`verify256` accepts only
a full 32-byte tag, `crypto/hmac.oak:59`). `lib/rpc` uses no Oak cryptography: `lib/rpc/tls/tls.oak` is a
three-variant version enum, and TLS 1.2/1.3 and QUIC come from Go's `crypto/tls`, `crypto/x509` and
`quic-go` v0.62.0 in the Go host `lib/rpc/native` (`network.go:6-17,41-58,164-172`).

### 2.2 Checked and found sound

- **Correctness** as in the table. Commands: `$WORK/hashprobe`, `$WORK/b3all`, `$WORK/kat`, `$WORK/drbgprobe`, references `$WORK/ref/ref.py` and `$WORK/kat/ref.py`.
- **The hardware and portable SHA-256/CRC paths agree** at every length tried, at `--opt 0..3` (`OAK_CFLAGS=-DOAK_PORTABLE_INTRINSICS` selects the Oak bodies).
- **Forged hash states trap, they do not corrupt memory.** `Sha256State.filled = 64` or `0xffffffff` then `sha256_update`/`sha256_final` exits 133 (`$WORK/forge`); the first store is checked (`oak_store( next.block.v, 64, next.filled, ... )`).
- **The entropy source fails closed inside the library.** `oak_host_entropy` returns -1 on any `getentropy` failure, requests are split at 256 bytes, a freestanding build without the hook returns -1, and there is no time-, pid- or address-based fallback anywhere (searched). WASI goes through wasi-libc to `random_get` (import present in the module). `--link oak` refuses the program rather than omit the source.
- **No ambient randomness.** HMAC, HKDF and the DRBG are effect-free; `Host.Entropy` enters only through `entropynative`, and `forbids { Host.Entropy }` is enforced.
- **Simulated entropy cannot reach a production build silently** (it fails to link; see F13 for how).
- **Documentation is honest.** `CRYPTO.md:9-14,46-51,178-184` and `VERIFICATION.md:44-49` state that constant time, erasure and refinement are not established. Most findings below are consequences of limits the documents already admit; the issue is what a v1 promise would freeze.

## 3. Findings

Shared helper used by the probes (Oak):

```oak
hex_digit: (n: u8): u8 = n < u8(10) ? { u8(48) + n } | { u8(87) + n }

emit: (bytes: []u8): () effects { Host.Write } {
  pair: [2]u8
  i: u32 = 0
  while i < len(bytes) {
    pair[0] = hex_digit(bytes[i] >> u8(4))
    pair[1] = hex_digit(bytes[i] & u8(15))
    _ = host.host_write_all(host.host_stdout(), view(&pair))
    i = i + u32(1)
  }
  _ = host.host_write_all(host.host_stdout(), text_literal("\n"))
}
```

### F1. One `uuid_v4` value reveals the generator's seed and every other UUID; the weak generator is the only one `uuid` accepts and the one the flat prelude hands out

Severity **high** (freeze). Status **CONFIRMED**, reproduces at head.

`uuid.uuid_v4` and `uuid_v7` take `[*]random.Xoshiro` (`stdlib/uuid.oak:53,67`). xoshiro256**'s output
scrambler is invertible and `random_seed` expands a 64-bit seed through a bijection, so the first eight
bytes of one UUID determine the seed up to the four bits the version nibble overwrites.

```oak
package main
import("uuid")
import("random")
import("entropynative")
import("host")
// hex_digit, emit as above
// The pattern stdlib/entropynative.oak documents: seed a random.Xoshiro from the OS, then draw.
main: (): i32 {
  okb: [1]Bool
  x: [1]random.Xoshiro
  x[0] = random.random_seed(entropynative.entropynative_u64(span(&okb)))
  id: [16]u8
  n: u32 = 0
  while n < u32(4) {
    _ = uuid.uuid_v4(span(&x), span(&id))
    emit(view(&id))
    n = n + u32(1)
  }
  okb[0] ? i32(0) | i32(1)
}
```

`$WORK/uuid/recover.py` (51 lines, in full at that path) inverts `rotl(s1*5,7)*9`, inverts SplitMix64's
finalizer, tries the 16 nibble values and checks the candidate against the whole UUID:

```
$ cd $WORK/uuid && $OAK_HEAD build -o h_probe . && ./h_probe | python3 recover.py
observed first uuid : 973c2d63c450450695967c7f2e2c7308
recovered seed      : 0x6eb0566098f443d5
predicted uuid #2   : d2db2cc8421442f9956612ac448ef872  == program output
predicted uuid #3   : 9adf0943d85a47239a4377b2ea2cd154  == program output
predicted uuid #4   : 699f6c2e5bfd487587d9230367c07dbb  == program output
```

The package comment says a v4 UUID "must not stand in for a secret or a capability token"
(`uuid.oak:8-10`), so this is the documented behavior, not a bug. It matters for the freeze because:
(a) RFC 9562 §6.9 says implementations SHOULD use a CSPRNG and users widely assume v4 is unguessable;
(b) the signature leaves no way to supply better randomness, so fixing it later is a breaking change;
(c) `random` and `uuid` are spliced into the flat prelude (`stdlib/source.go:388`), so a program with only
`import(std)` gets `random_seed`, `random_fill` and `uuid_v4` unqualified (`$WORK/flat` builds), while the
cryptographic generator needs `import("crypto/drbg")` plus `import("entropynative")` and is labelled
experimental. The name `random` does not say "not for secrets"; the comment does.

### F2. A failed entropy source or an uninstantiated generator yields an all-zero key in a program that builds without a diagnostic

Severity **high** (freeze). Status **CONFIRMED**, reproduces at head.

Every fallible function returns `Bool`, a call used as a statement discards it, and neither `oak build`,
`oak build --profile strict` nor `oak vet` says anything. `entropynative_u64` returns the value and reports
failure through an out-parameter (`entropynative.oak:32-37`), so on failure it returns 0.

```oak
// $WORK/entropy/main.oak (imports crypto/drbg, entropynative, random, host; hex_digit, emit as above)
main: (): i32 {
  none: [1]u8
  noneview: []u8 = view(&none)
  empty: []u8 = subslice(noneview, u32(0), u32(0))
  okb: [1]Bool
  x: [1]random.Xoshiro
  x[0] = random.random_seed(entropynative.entropynative_u64(span(&okb)))
  token: [16]u8
  random.random_fill(span(&x), span(&token))
  _ = host.host_write_all(host.host_stdout(), text_literal("xoshiro token (ok flag ignored): "))
  emit(view(&token))
  st: [1]drbg.Drbg
  label: [3]u8 = [3]u8{ u8(111), u8(97), u8(107) }
  entropynative.entropynative_drbg(span(&st), view(&label))
  key: [16]u8
  drbg.drbg_generate(span(&st), span(&key), empty)
  _ = host.host_write_all(host.host_stdout(), text_literal("drbg key (results ignored):       "))
  emit(view(&key))
  big: [300]u8
  filled: Bool = entropynative.entropynative_fill(span(&big))
  _ = host.host_write_all(host.host_stdout(), filled ? text_literal("fill(300) ok\n") | text_literal("fill(300) FAILED\n"))
  okb[0] ? i32(0) | i32(1)
}
```

```
$ cat fail_hook.c
int64_t oak_host_entropy(uint8_t *buf, size_t len) { (void)buf; (void)len; return -1; }
$ $OAK_HEAD build -o h_entropy.c . && cc -O1 -o h_fail h_entropy.c fail_hook.c && ./h_fail
xoshiro token (ok flag ignored): b4f275cb365fec992a455649781f6ebf
drbg key (results ignored):       00000000000000000000000000000000
fill(300) FAILED
```

The same two lines appear on `wasip1/wasm32` when `random_get` returns an error (`$WORK/entropy/run_fail.mjs`).
`b4f275cb...` is the public xoshiro stream for seed 0. `$WORK/misuse1` shows the generator case alone:
`drbg.drbg_generate(span(&cold), span(&key), empty)` on a never-instantiated generator leaves `key` zero.

The library never substitutes weak randomness itself (section 2.2), so the answer to "does it fall back
silently" is: **not inside the library, but the API lets the caller do it without noticing.** `CRYPTO.md:34-35`
already calls the Bool surface provisional; it must not be frozen. `uuid` already returns `Result`.

### F3. The generator's secret state and every hash state are plain `pub` records: readable, forgeable and copyable outside their package

Severity **high** (freeze). Status **CONFIRMED**, reproduces at head.

`pub Drbg: type = struct { k: [32]u8, v: [32]u8, reseed_counter: u64, instantiated: Bool }`
(`crypto/drbg.oak:22`); likewise `hash.Sha256State` (`hash.oak:142`), `hash.Blake3State` (`hash.oak:445`),
`random.Xoshiro` (`random.oak:8`). The language has `pub(opaque)` (`83-modules.md` §6.2); none uses it.

```oak
// $WORK/misuse1/main.oak, the relevant part (seed is 48 bytes 0..47; emit as above)
  st: [1]drbg.Drbg
  drbg.drbg_instantiate(span(&st), view(&seed))
  twin: [1]drbg.Drbg
  twin[0] = st[0]                                   // an ordinary copy
  a: [16]u8
  b: [16]u8
  drbg.drbg_generate(span(&st), span(&a), empty)
  drbg.drbg_generate(span(&twin), span(&b), empty)
  k: [32]u8 = st[0].k                               // the working key, read outside the package
  forged: [1]drbg.Drbg
  forged[0] = drbg.Drbg { k: k, v: k, reseed_counter: u64(1), instantiated: true }
  c: [16]u8
  ok: Bool = drbg.drbg_generate(span(&forged), span(&c), empty)
```

```
original: 0ffb80875a3e9022a4941a3fa1b0d361
copy:     0ffb80875a3e9022a4941a3fa1b0d361
K read from outside crypto/drbg: 55db9b6aff9a5b99a8ecb35edf3042156b08f38bc7131e961617aa92eaf6cf1d
forged state accepted, output: 9d2923434328ccd07f48c7783861581c
```

Why it matters: (a) a copied generator replays its stream, the classic duplicate-nonce failure, and
nothing marks the copy; (b) a non-opaque type's representation is public API (`83-modules.md:447-449`),
so the freeze would fix `Drbg`'s four fields, `Sha256State`'s layout and `Blake3State`'s 432-word stack
forever: no keyed BLAKE3 (needs key words and flags in the state), no fork/reseed bookkeeping in `Drbg`;
(c) `CRYPTO.md:49-51` says the APIs "deliberately do not expose a forgeable public incremental MAC state",
which is true of HMAC and false of the DRBG beside it.

### F4. The C optimizer deletes zeroization: `drbg_uninstantiate` on a local generator leaves K on the stack at the default `--opt 1` and leaves the whole state at `--opt 2` and `--opt 3`

Severity **high** if the DRBG or any keyed API is in the v1 cut, otherwise medium. Status **CONFIRMED**, reproduces at head.

```oak
// $WORK/ct/main.oak
pub scoped: (seed: []u8, out: [*]u8): Bool {
  st: [1]drbg.Drbg
  none: [1]u8
  noneview: []u8 = view(&none)
  empty: []u8 = subslice(noneview, u32(0), u32(0))
  ok: Bool = drbg.drbg_instantiate(span(&st), seed) && drbg.drbg_generate(span(&st), out, empty)
  drbg.drbg_uninstantiate(span(&st))
  ok
}
```

The state is at `sp+0x10` (`add x0, sp, #16` before the call), so K is `[sp+0x10, sp+0x30)`, V is
`[sp+0x30, sp+0x50)`, the counter and flag follow (`sizeof == 80`, k first, in the emitted C).

```
$ $OAK_HEAD build --opt 1 -o bin_O1 . && otool -tV bin_O1     # _oak_scoped, after the generate call
   bl      _oak_crypto_sdrbg__drbg_ugenerate
   ...
   movi.2d v0, #0000000000000000
   stur    q0, [sp, #0x4c]        ; counter, flag
   stp     q0, q0, [sp, #0x30]    ; V
   ...                            ; no store to [sp+0x10, sp+0x30): K is left
   ret
$ $OAK_HEAD build --opt 2 -o bin_O2 . && otool -tV bin_O2
   bl      _oak_crypto_sdrbg__drbg_ugenerate
   b       0x1000040c4
   mov     w0, #0x0
   ldur    x8, [x29, #-0x38]      ; stack-protector epilogue only: no zeroing store at all
   ...
   ret
```

Beyond that function, nothing else is ever cleared: HMAC's key block and pads (`crypto/hmac.oak:14,29-30`),
the DRBG's per-call copies of K and V (`drbg.oak:44-81`), the 112-byte seed buffer holding fresh OS entropy
(`entropynative.oak:50`), and the by-value `Sha256State` copies the C ABI makes. `CRYPTO.md:46-48` and
`drbg.oak:162-164` say no erasure is claimed, so the documents are accurate; but SP 800-90A requires
uninstantiate to erase the internal state, the function exists under that name, and there is no primitive
in the language or runtime with which a correct one could be written. Assignment question 3 ("can the
optimizer remove it?") is answered: yes, and it does at the default level.

### F5. Nothing guarantees or tests constant time: no secret types, no barrier in the C path, no timing or taint test in CI

Severity **high** as a gate on putting any keyed primitive in the promise. Status **CONFIRMED** (absence read in the spec and the tree; the generated code inspected).

- The spec makes no claim about secret-dependent branches or indices (`75-standard-library.md:474-477`: "An ordinary equality, hash, sort, encoding, or memory operation makes no side-channel promise"). There is no secret qualifier, no constant-time effect, no value barrier, no `PSTATE.DIT` handling (searched `codegen/`, `compiler/`, `asm/`, `stdlib/`).
- `subtle.equal` is an ordinary loop in the emitted C:
  `while ( i < a.len ) { difference = difference | ( a.base[i] ^ oak_view_index_u8( b, i ) ); ... }`.
  What the C compiler does with it is its own decision. Today it is fine: Apple clang 21 at `-O1/-O2/-O3/-Os`,
  Homebrew clang 23 at `-O3` and `zig cc -target aarch64-linux-gnu -O2` all branch only on the lengths
  and the public index check (assembly in `$WORK/ct/ct_O*.s`); at `-O2` and above the loop is vectorized, still without an early exit.
- PR #662's ladder: `select` is inlined into `shared` at every level; on arm64 (Apple clang 21) at `-O1/-O2/-O3/-Os` I classified every conditional branch in `shared` (101, 15, 44 and 22 of them): each tests a loop counter, a length or index bound, or the final all-zero result; none tests the swap bit. The standalone `select` has at most its loop branch on arm64, x86-64 and riscv64 (`$WORK/x25519probe/*.s`). I did not classify the inlined ladder on x86-64 or riscv64. No division, modulo or table lookup touches secret data in merged code or in the PR.
- No constant-time test of any kind exists (no dudect, ctgrind/Valgrind, or binary taint check; searched).
- `derive.equal` on a record generates a short-circuit chain, and `derive.format`/`derive.hash` are derivable on any record of scalars, key material included (`$WORK/derive`):
  `return ( ( ( ( ( a.id == b.id ) && ( a.k0 == b.k0 ) ) && ( a.k1 == b.k1 ) ) && ( a.k2 == b.k2 ) ) && ( a.k3 == b.k3 ) );`
  `derive.format` on a record holding a `drbg.Drbg` is rejected only because `[32]u8` is not renderable
  (`OAK-M0203 ... member k has a type the generator cannot render`), not because the type holds secrets; the generator did recurse into the other package's record.

These are observations about three compilers on one day, which is exactly what `CRYPTO.md:182-183` says is
insufficient. The C path is where the risk sits: a future clang may turn a mask-select into a branch (it has
done so to other libraries), and `--opt` is user-controlled.

### F6. The SHA-256 AArch64 unit, the code that runs on both arm64 tier-1 targets, is not exercised by its own tests in CI and is checked by no tool

Severity **medium** (the fix is small; it is P0 because tier 1 is arm64). Status **CONFIRMED**, unchanged at head.

- Verdict "trusted": the SHA-2 and CRC instructions have no semantics in the verifier (`hash.arm64.oakasm:8-11`).
- The on-processor claim check skips it: "A realization that writes through a span (the hash package's `sha256_block_asm`) ... is transferred unchecked" (`93-simd.md:728-730`).
- The differential test that ties it to the portable body, and every hash/HMAC/HKDF/DRBG vector test, run only on x86-64 runners (`ci.yml` shards and `crypto.yml:16` are `ubuntu-latest`), where the unit is compiled out (`#if (defined(__aarch64__)) && !defined(OAK_PORTABLE_INTRINSICS)`) and both arms of `TestE2EStdlibCrcShaHardwareMatchesPortable` run the same portable body. The arm64 host inventory does not select them:

```
$ cd $REPO && go run ./tools/hosttests | grep -i 'crypto\|hash\|sha\|crc\|blake3\|drbg\|entropy\|hmac'
./compiler  TestE2ENativeBlake3CompressionBoundaries        arm64
./compiler  TestE2ENativeBlake3PackageAgreesWithReference   arm64
./compiler  TestE2ENativeSha256Path                         arm64      (three of the 205 tests the inventory lists)
```

  `TestE2ENativeSha256Path` compiles its own record program, not the `hash` package.
  `TestLeanStdlibFaithful` ("on AArch64 the compiled side is the hardware path", `VERIFICATION.md:65`) runs on `ubuntu-24.04` in `formal.yml`.
- The only arm64-hardware coverage I found is the benchmark smoke on `macos-15` (`stdlib-benchmark.yml`), one bulk input whose checksum is compared with Go. Nothing on linux/arm64.

My local runs found the unit correct. The finding is that CI would not notice if it stopped being so.

### F7. No hash or keyed function passes the verified native profile, and the area has no theorem and no Oak-native test

Severity **medium**. Status **CONFIRMED**, identical at head.

```oak
// $WORK/verified/main.oak
package main
import("hash")
import("crypto/hmac")
import("crypto/hkdf")
import("crypto/subtle")
main: (): i32 {
  key: [32]u8
  msg: [3]u8 = [3]u8{ 97, 98, 99 }
  tag: [32]u8
  okm: [42]u8
  d: [32]u8
  e: [32]u8
  ok: Bool = hmac.sum256(view(&key), view(&msg), span(&tag))
  ok = ok && hmac.verify256(view(&key), view(&msg), view(&tag))
  ok = ok && hkdf.key256(view(&key), view(&msg), view(&msg), span(&okm))
  ok = ok && hash.sha256(view(&msg), span(&d))
  ok = ok && hash.blake3(view(&msg), span(&e))
  ok = ok && subtle.equal(view(&d), view(&d))
  ok = ok && hash.crc32c(view(&msg)) == u32(910901175)
  ok ? i32(0) | i32(1)
}
```

```
$ $OAK_HEAD build --verified -o probe .          # 1m22s wall, 147 s CPU
oak build: verified profile: 23 bodies are not proven (docs/spec/94-assembler.md §9):
  proven, resting on a callee that is not proven (7): hash__blake3_uupdate (via hash__blake3_upush_uchunk), hash__crc32c (via hash__crc32c_uupdate), hash__crc32c_uchunk (via hash__crc32c_ustep7), hash__crc32c_uupdate (via hash__crc32c_uchunk), hash__sha256 (via hash__sha256_ufinal), hash__sha256_ublock (via hash__sha256_ublock_uhw), hash__sha256_uupdate (via hash__sha256_ublock_uhw)
  trusted: a call to crypto_shmac__sum256 whose body contains a call to crypto_shmac__sum256_uparts whose body contains an expression statement in a loop body (3): crypto_shkdf__extract256, crypto_shmac__verify256, main
  trusted: no Oak fallback body (2): hash__crc32c_ustep7_uasm, hash__sha256_ublock_uasm
  left to the C backend: a frame of 5648 bytes (1): hash__blake3
  left to the C backend: it dispatches on crc; the C backend keeps the selection between its realizations (1): hash__crc32c_ustep7
  left to the C backend: it dispatches on sha2; the C backend keeps the selection between its realizations (1): hash__sha256_ublock_uhw
  trusted: a call to crypto_shkdf__extract256 whose body contains ... an expression statement in a loop body (1): crypto_shkdf__key256
  trusted: a call to crypto_shmac__sum256_uparts whose body contains an expression statement in a loop body (1): crypto_shmac__sum256
  trusted: a call to hash__blake3_ucompress: the record argument cv is not a record parameter of the caller (in a loop body) (1): hash__blake3_ufinal
  trusted: a call to hash__sha256_ublock_uhw: the span argument block is not one of the caller's span parameters passed whole (its base is not a frame address) (1): hash__sha256_ucompress
  trusted: a frame load at a data-dependent index (the guard's bound or the scale is outside the subset) (in a loop body) (1): hash__blake3_upush_uchunk
  trusted: a frame slot written in a loop body at a width other than 4 or a multiple of 8 bytes, or unaligned (1): crypto_shkdf__expand256
  trusted: the Oak body contains an expression statement in a loop body (1): crypto_shmac__sum256_uparts
  witnessed: the conditions for reaching loop 2 were not proven equal (1): hash__sha256_ufinal
```

(The refusal is verbatim except one elided repetition; full log `$WORK/verified/verified_head.log`; the same 23 bodies at the snapshot.)
Of the entry points the program calls, only `subtle.equal` is proven (`asm unit crypto_ssubtle__equal: proven equal to its Oak body at the bit level`); some leaves are too (see section 9). There is also no `theorem` in `stdlib/hash.oak` or `stdlib/crypto/`, and every known-answer
test lives in a Go file that generates an Oak program; none is an Oak test or a decided theorem. Section 9
covers what is checked natively and what a native replacement for the Lean and Tamarin evidence needs.

### F8. The DRBG is seeded once and never again: no reseed policy, no prediction resistance, no protection against a duplicated process image, and the nonce requirement is not enforced

Severity **medium**. Status **CONFIRMED** by reading; the duplicate-stream consequence reproduced in F3.

- Construction: HMAC_DRBG over HMAC-SHA-256, SP 800-90A Rev. 1 §10.1.2. Update, instantiate, reseed and generate match the standard step for step (`drbg.oak:64-160`): K = 0x00.., V = 0x01.., the second update round only when data is provided, the update after generation always, `reseed_counter > 2^48` refuses, 2^19 bits per request.
- Seeding: `entropynative_drbg` draws 48 bytes (32 entropy + 16 nonce) and appends a label (`entropynative.oak:49-62`). The design is "the operating system only seeds" (`docs/notes/host-capabilities-2026-11.md:55`).
- Reseeding: only when the application calls `drbg_reseed`; the only automatic limit is 2^48 requests. No prediction-resistance mode.
- Fork and VM snapshot: no handling and no documentation (searched `CRYPTO.md`, `drbg.oak`, `entropynative.oak`, the host-capabilities note). The standard library has no `fork`, so duplication arrives through FFI, a C host, a VM or container snapshot, or a cloned Wasm instance; both images then emit the same bytes (F3 shows the same effect with a copy).
- `drbg_instantiate` accepts a 32-byte seed (`drbg.oak:94`). SP 800-90A §8.6.7 requires a nonce of at least half the security strength in addition to the entropy input, so the minimum for this instantiation is 48 bytes (or the API should take entropy and nonce separately).
- No health test at instantiation; not needed without a validation claim, but then "SP 800-90A" in the docs should read "the construction of", not conformance.

### F9. The vector evidence is thinner than the documents say, and the "crypto" CI gate omits the generator, the entropy tests and the hashes

Severity **medium**. Status **CONFIRMED**.

- `CRYPTO.md:27` and `stdlib/README.md` (section `crypto/drbg`) say the generator "reproduces the NIST CAVP `HMAC_DRBG.rsp` SHA-256 vector". In `host_capabilities_cli_test.go:271-362` the CAVP vector is checked against the **Go** reference only (`ref.generate(128, nil)` twice); the Oak program runs a script whose seed has `"oak personalization"` appended and is compared with that Go reference. I ran the CAVP vector through Oak directly (`$WORK/drbgprobe`): it matches, so the claim is true but untested.
- One CAVP vector out of the file's SHA-256 groups (no additional-input, personalization, reseed or prediction-resistance groups). No test of the 2^48 limit, of 65536/65537, or of generate after uninstantiate (my `$WORK/kat` covers the last two).
- BLAKE3: the in-test Go reference is anchored to 2 of the 35 official vectors (`TestBlake3ReferenceAnchors`); the Oak code is compared with that reference at 13 lengths.
- No Wycheproof anywhere (`hmac_sha256_test.json` and `hkdf_sha256_test.json` exist upstream today; `x25519_test.json` for the PR). No NIST SHA-256 short/long/Monte Carlo files.
- `crypto.yml:23` runs `go test ./compiler -run '^TestE2ECrypto'`: HMAC, HKDF and `subtle` only. `TestDRBGMatchesNIST...`, `TestEntropySeedsAGeneratorAtTheEdge` and `TestE2EHash*` run in the general shards, on x86-64 (F6).

### F10. A declared but unseeded `random.Xoshiro` produces zeros forever, with no trap and no flag

Severity **medium**. Status **CONFIRMED**, reproduces at head.

```oak
// $WORK/zeroseed/main.oak (imports uuid, random, host; emit as above)
main: (): i32 {
  g: [1]random.Xoshiro      // declared, never seeded: the language zero-initializes it
  id: [16]u8
  n: u32 = 0
  while n < u32(3) {
    _ = uuid.uuid_v4(span(&g), span(&id))
    emit(view(&id))
    n = n + u32(1)
  }
  random.random_below(span(&g), u64(1000)) == u64(0) ? i32(0) | i32(1)
}
```

```
00000000000040008000000000000000
00000000000040008000000000000000
00000000000040008000000000000000        (exit 0)
```

The all-zero state is xoshiro's fixed point. `Drbg` has an `instantiated` flag and refuses; `Xoshiro` has
nothing. Zero initialization is the language's rule (`10-syntax.md:51`), so the type must defend itself:
make it opaque with a seeding constructor, or assert a non-zero state.

### F11. In hosted builds the entropy shim is a weak definition, so any strong `oak_host_entropy` in the link replaces the operating system's source silently

Severity **low**. Status **CONFIRMED**.

`codegen/codegen.go:2762`: `int64_t oak_host_entropy(uint8_t *buf, size_t len) __attribute__((weak));` followed by the
`getentropy` definition. Linking `$WORK/entropy/const_hook.c` (fills with 0x41, returns `len`) with the emitted C
builds without a warning and every "random" value becomes deterministic. Weak is right for freestanding
(the firmware supplies it); in a hosted build the definition should be `static`.

### F12. The assembly unit assumes little-endian AArch64 and tolerates unaligned 16-byte loads; round constants sit in writable data on the hardware path

Severity **low**. Status: endianness and alignment **SUSPECTED** (read, not run), the writable table **CONFIRMED**.

- `ldr q16, [x2]` reads the block through a byte view of any alignment, and `rev32`/lane order assume little-endian; the unit is gated on `__aarch64__` only. Hosted Linux and macOS never enable alignment faults and are little-endian, so tier 1 is unaffected. A freestanding kernel that sets `SCTLR_EL1.A`, or an `aarch64_be` build, would fault or compute a wrong digest. Confirm by building `freestanding/arm64` with strict alignment enabled under `qemu-system-aarch64`.
- The emitted C declares tables as `static oak_arr_u32_64 hash__SHA256_uK = ...` (not `const`). The optimizer moves never-written tables to read-only data when it sees every use; `SHA256_K`, whose address goes to the assembly unit, stays in `__DATA,__data` (`nm`: `d _hash__SHA256_uK`, while `s _hash__CRC32C_uTABLE`).

### F13. A production build that imports `entropysim` is stopped only by the C linker

Severity **low**. Status **CONFIRMED**.

`$WORK/simprod` (a `main` that seeds a generator from `entropysim.entropysim_drbg`) fails with
`"_oak_test_host_trace", referenced from: ... ld: symbol(s) not found` and `oak build: C compilation for darwin/arm64 failed`.
The outcome is right (`CRYPTO.md:90-91`: production cannot select test randomness silently) but it rests on
missing test-host symbols, not on a rule. A front-end diagnostic ("`testing` and simulated realizations are
admitted only under `oak test`") would make it a guarantee and a readable error.

### F14. `sha256_update` stays on the byte-at-a-time path for the rest of a call once the state holds a partial block

Severity **low** (performance). Status **CONFIRMED**.

`hash.oak:163-175`: the bulk loop runs only while `filled == 0` at entry and is not re-entered after the
partial block fills. 64 MiB in 1 MiB updates: 0.03 s user aligned, 0.07 s after a one-byte prefix
(`$WORK/perf`), 2.3 times slower for any stream that starts with a short header.

## 4. Freeze risks

| # | Surface | Why it is painful to keep | Decision needed | Recommendation |
| --- | --- | --- | --- | --- |
| R1 | `Drbg`, `Sha256State`, `Blake3State`, `Xoshiro` as public records (F3) | layout becomes API; secrets readable; copies replay | opaque or not | `pub(opaque)` for all four before the freeze; export only constructors and operations |
| R2 | `Bool` failure results, out-parameter flags (F2) | failures are droppable; cannot become `Result` compatibly | error model for fallible calls | `Result[T, E]` (as `uuid` already does) plus a rule that a discarded result needs `_ =` |
| R3 | `uuid_v4`/`uuid_v7` take `[*]random.Xoshiro` (F1) | cannot accept a CSPRNG later | randomness parameter | take the random bytes (`[]u8`, 16 or 10 of them) or a byte-source; keep a `Xoshiro` convenience only under a name that says deterministic |
| R4 | `random` and `uuid` in the flat prelude under the names `random_*` (F1) | the weak generator is ambient and the name promises more than it gives | prelude membership and name | take both out of the prelude; consider `prng` or a doc-visible "not for secrets" in the type name |
| R5 | Where SHA-256 lives: `hash.sha256` today, `crypto/sha256` planned (`CRYPTO.md:62`, "reuse existing `hash.sha256` during migration") | a post-1.0 move is a rename of the most used digest | one home | keep `hash` as the permanent home of digests and checksums; `crypto/*` imports it |
| R6 | Value-passing streaming API (`st = sha256_update(st, src)`) | every call copies the state (112 bytes; BLAKE3 about 1.9 KiB), which multiplies secret copies and cannot be erased | value or in-place | offer the in-place form over `[*]State` as canonical for keyed uses; keep the value form for digests if wanted |
| R7 | Redundant qualified names (`drbg.drbg_generate`, `entropynative.entropynative_fill`, `random.random_next`) | frozen stutter, a by-product of prelude flattening | final spellings | `drbg.generate`, `entropy.fill`, once the flat prelude no longer needs unique unqualified names |
| R8 | `oak_host_entropy` as part of the freestanding host boundary (`90-backend.md` §2a) | a C ABI contract: return value, partial fill, blocking, quality | freeze the contract text | state: returns `len` or -1, never a short count, blocks until the source is seeded, must be a cryptographic source; hosted definition not weak (F11) |
| R9 | Plain `+`/`*` wrap, which SHA-256, BLAKE3, xoshiro and the X25519 PR rely on; issue #110 proposes a profile that rejects unspelled wrapping | the standard library's own crypto would fail that profile | sequencing with #110 | give the wrapping intent a spelling before the profile exists, and convert `hash.oak` then |
| R10 | `drbg_instantiate`'s single `seed` view with a 32-byte minimum (F8) | under-seeding is accepted | minimum or split parameters | 48 bytes, or `(entropy, nonce, personalization)` |

## 5. Gaps vs. a 1.0 user's expectations

| Gap | Can it be added compatibly after 1.0? |
| --- | --- |
| A one-call way to get cryptographically secure random bytes without ceremony (today: two imports, a state record, a label, three Bool results) | Yes, if `entropynative_fill`'s signature is fixed first (R2) |
| AEAD (AES-GCM, ChaCha20-Poly1305), signatures (Ed25519, ECDSA), key agreement, SHA-512, SHA-3, password hashing | Yes, all additive; none should gate 1.0 |
| Keyed BLAKE3, derive-key, XOF output | Only if `Blake3State` is opaque first (R1) |
| HMAC and HKDF over other digests; incremental HMAC | Yes |
| Typed keys and secrets (`Secret[T]`, `SharedSecret`, key types per algorithm) | Additive as new types; but the byte-view APIs frozen beside them would stay forever, a reason to keep `crypto/*` out of the cut |
| Secure erasure | The primitive is additive; retrofitting it into frozen value-passing APIs is not (R6) |
| TLS in Oak | Additive; `lib/rpc` delegates to Go today |
| SHA-256 hardware acceleration on RV64 (Zknh) and Wasm SIMD | Yes |
| A vulnerability-reporting path and a statement of what is and is not a security bug in experimental packages | Yes; cheap; should exist at 1.0 |

## 6. Debt and maintainability

- **Vectors live in Go generators.** `compiler/e2e_crypto_test.go` and friends print Oak source with thousands of `x_data[i] = u8(n)` lines. The standard library has no Oak test file for `hash` or `crypto`. This ties the evidence to the Go bootstrap and keeps the vectors away from `oak test`'s targets, lanes and the on-processor dispatch check.
- **The DRBG test sits in a file named for host capabilities** in the root package, outside the crypto gate (F9).
- **Three BLAKE3 implementations by the same author** (Oak, the Go test reference, the Lean extraction) check each other; only two official digests anchor them.
- **`crypto.yml` downloads Tamarin and Maude on every push** to re-prove three hand-written models that no Oak code implements (section 9).
- **The asm unit duplicates the dispatch claim in prose** ("the differential tests ... compare this path with the portable one", `hash.arm64.oakasm:9-11`) while CI does not run them on the hardware (F6).
- **`stdlib/CRYPTO.md` is a plan, a contract and a status page at once** (baseline commit `7c8a08ba`, a 21-row scope table of unimplemented packages). At 1.0 the contract part belongs in `docs/spec/`, the plan in `docs/notes/`.
- **F14** and the per-call copies of K and V in `drbg.oak:44-81` (forced by the borrow rule the comment at `drbg.oak:32-34` describes) are small costs worth removing when the state becomes opaque.
- **PR #662** has been open since 2026-10-07 with green checks. Its API returns the raw shared secret into caller bytes, which contradicts `CRYPTO.md:123` ("The output is a `SharedSecret`"). It should land, if at all before 1.0, only as experimental.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| C1 | Decide and record the v1 crypto cut | Everything else is sized by it | `docs/spec/STABILITY.md` lists `hash` and `entropynative_fill` with a status, and `crypto/*`, `random`, `uuid` generation with theirs; `oak mod api` snapshot for the stable set excludes `crypto/*`; importing an experimental package is visible in the import path or a note | S | P0 | — |
| C2 | Make `Drbg`, `Sha256State`, `Blake3State`, `Xoshiro` `pub(opaque)` | F3, F10, R1 | `$WORK/misuse1/main.oak` is rejected with `OAK-M0110` at `st[0].k` and at the `drbg.Drbg { ... }` literal; `$WORK/forge` no longer compiles; existing e2e tests pass | S | P0 | — |
| C3 | Typed, undroppable failures | F2, R2 | `$WORK/entropy/main.oak` is rejected by `oak build` (a discarded `Result`/`Bool` from `crypto/*`, `entropynative`, `hash.*_final` needs `_ =`); `entropynative_u64` returns `Result` or `Option`, not a value plus a flag | M | P0 | C1 |
| C4 | Decouple `uuid` from xoshiro | F1, R3 | `uuid_v4` accepts caller-supplied random bytes; the documented example draws them from `entropynative_fill`; `$WORK/uuid/recover.py` cannot recover anything from that path | S | P0 | — |
| C5 | Take `random` and `uuid` out of the flat prelude; refuse an unseeded generator | F1, F10, R4 | `$WORK/flat/main.oak` fails to resolve `random_seed`; `$WORK/zeroseed/main.oak` fails to compile or traps on first draw | S | P0 | C2 |
| C6 | Run the hash, crypto and generator tests on arm64 hardware | F6 | `go run ./tools/hosttests` lists `TestE2EStdlibCrcShaHardwareMatchesPortable`, `TestE2EStdlibCrcShaVectorsBothPaths`, `TestE2EHash*`, `TestE2ECrypto*`, `TestDRBG*`, `TestEntropy*`; the test fails when run on arm64 with `oak_cpu_features` lacking SHA2; `crypto.yml` has `ubuntu-24.04-arm` and `macos-15` legs | S | P0 | — |
| C7 | Official vector corpora in CI | F9 | NIST CAVP SHA-256 (short, long, Monte Carlo), the 35 BLAKE3 vectors, and for experimental packages CAVP `HMAC.rsp`, the SHA-256 groups of `HMAC_DRBG.rsp`, Wycheproof `hmac_sha256`, `hkdf_sha256` (and `x25519` with PR #662), pinned by upstream commit and SHA-256; the job fails on zero executed cases or an unknown flag; runs on all three tier-1 targets, hardware and portable | M | P0 for `hash`, P1 for `crypto/*` | C6 |
| C8 | Fix the DRBG test and its claim | F9 | the CAVP vector is asserted on the Oak generator's output; tests for 65536/65537, generate and reseed after uninstantiate, 31/32/47/48-byte seeds, and the 2^48 refusal (through a package-internal test hook once the type is opaque) | S | P1 | C2 |
| C9 | A wipe that survives optimization | F4 | a builtin (for example `secret.wipe(span)`) lowered so no backend may remove it; used in `drbg_uninstantiate`, HMAC, HKDF, `entropynative_drbg`; a test disassembles `scoped` at `--opt 0..3` on both arm64 hosts and finds stores covering all 80 bytes, and the same for the native lane | M | P1 (P0 if a keyed API is in the cut) | — |
| C10 | Secret types and a leakage verdict | F5, section 9 | a `Secret[T]` (or qualifier) whose values cannot be a `?`/`while` condition, an index, a divisor, or an argument to `derive.*`, with explicit declassification; the native lane reports a verdict that no branch condition or memory address depends on a secret input, and `--verified` requires it for functions that take secrets; `subtle.equal`, `hmac.verify256` and the X25519 ladder carry it | L | P1 | — |
| C11 | Constant-time regression test for the C path | F5 | on linux/arm64 CI, `subtle.equal`, `verify256` and (with the PR) `x25519.shared` run under Valgrind memcheck with the secret inputs marked undefined, at `--opt 0..3`, and the job fails on a conditional jump or address that depends on them | M | P1 | C6 |
| C12 | DRBG lifecycle | F8, R10 | 48-byte minimum or split parameters; an `entropynative` generate that mixes 32 fresh OS bytes as additional input per request (a forked or snapshotted image then diverges, tested by copying the state before the call); the seed-once behavior and its fork/snapshot consequence documented at the API | M | P1 | C3 |
| C13 | Prove the assembly units equal to their Oak bodies natively | F6, F7 | bit-vector semantics for `sha256h`, `sha256h2`, `sha256su0`, `sha256su1`, `crc32cx` in the asm verifier; `hash__sha256_ublock_uasm` and `hash__crc32c_ustep7_uasm` reach "proven"; until then the on-processor check covers span-writing realizations by copy-in/copy-out | L | P1 | — |
| C14 | Get the hash and crypto call tree through `--verified` | F7 | `oak build --verified` on `$WORK/verified/main.oak` succeeds, or refuses only for bodies with an open item in C13 | M | P1 | C13 |
| C15 | Known answers as Oak tests and decided theorems | F7, section 6 | `stdlib/hash_test.oak` and `stdlib/crypto/*_test.oak` hold the vectors; `oak test` runs them on darwin/arm64, linux/arm64 and Wasm, C and native lanes; the Go generators shrink to differential fuzzing | M | P1 | — |
| C16 | Hosted entropy shim not overridable | F11, R8 | linking `$WORK/entropy/const_hook.c` into a hosted build is a duplicate-symbol error or has no effect; the freestanding contract text is in `90-backend.md` | S | P1 | — |
| C17 | Front-end rule for simulated realizations | F13 | `$WORK/simprod` fails with an Oak diagnostic naming `entropysim`, before C is emitted | S | P2 | — |
| C18 | Unit hygiene | F12 | block loads use byte-element loads or the unit asserts alignment; the unit is gated on little-endian; never-written top-level tables are emitted `static const` (`nm` shows `SHA256_K` in a read-only section on the hardware path) | S | P2 | — |
| C19 | Re-enter the bulk path in `sha256_update` | F14 | `$WORK/perf/offset1` within 10% of `aligned` | S | P2 | — |
| C20 | Dispose of PR #662 | section 6 | merged as experimental with Wycheproof `x25519_test.json` and C11 coverage, or closed with a note; not in the stable API snapshot | S | P1 | C1, C7 |

## 8. Open questions for the maintainer

1. **Is any cryptography inside the v1 promise?** Recommended: digests and checksums in `hash`, and OS entropy. Nothing keyed.
2. **Should the default source of secret random bytes be the operating system on every call**, with the DRBG reserved for deterministic simulation and freestanding boards? Recommended: yes. It removes the fork, snapshot, reseed and state-copy problems (F3, F8) for hosted programs, and `getentropy` costs about a microsecond.
3. **One home for SHA-256** (R5)? Recommended: `hash`, permanently.
4. **Is "a discarded result needs `_ =`" a language rule or a library attribute?** Recommended: a language rule for `Result` and for functions marked must-use; it is cheap before the freeze and impossible after. Coordinate with the type-system reviewer, since it touches every package.
5. **Constant time: language feature or convention plus binary checks?** Recommended: both, in this order: a library `Secret[T]` with a restricted operation set, a native-lane leakage verdict, then a qualifier if the library type proves too clumsy. The C path can only ever be tested, never guaranteed; say so in the spec.
6. **Is SP 800-90A conformance a goal?** If not, write "the HMAC_DRBG construction of SP 800-90A" and drop the conformance tone; if yes, F4 and F8 are requirements, not suggestions.
7. **What is Tamarin's role after the direction change?** Recommended: move the three models and their CI job out of the required set until an Oak protocol implementation exists to refine; do not count them as v1 evidence (section 9).
8. **`random` in the prelude and under that name** (R4)? Recommended: out of the prelude; keep the package name only if the type is opaque and the docs lead with "deterministic, not for secrets".

## 9. Native verification status (coordinator update 1)

**Checked by Oak's own tools today, for this area:**

| Property | Mechanism | Coverage here |
| --- | --- | --- |
| Memory safety of every index in the hash and crypto code | type checker, extent facts, checked stores | all of it; forged states trap (section 2.2) |
| No hidden entropy, clock or I/O | effect checker (`effects { }`, `forbids { Host.Entropy }`) | HMAC, HKDF, DRBG, hashes; the asm declarations declare no effects, which is asserted, not checked |
| Inputs and outputs do not alias; a generator has one writer | borrow checker (`[]u8` vs `[*]u8`, `[*]Drbg`) | all APIs |
| Emitted machine code equals the Oak body | native lane verdicts (proven / witnessed / trusted) | 19 bodies of the F7 program are proven individually (among them `subtle.equal`, `sha256_rounds`, `sha256_update`, `blake3_compress`, `blake3_update`, `crc32c_word`), 7 of them resting on an unproven callee; HMAC, HKDF, `sha256_final`, `blake3_final` and both assembly units are not (F7) |
| Memory safety of the assembly units | asm checker: every load and store under a proven length guard | both units |
| Assembly unit equals its Oak body | on-processor comparison under `oak test` (`OAK_CHECK_DISPATCH`) | `crc32c_step7_asm` only; `sha256_block_asm` is exempt because it writes through a span |
| Functional correctness against the standard | none natively (`oak prove`: no theorems here) | Go-generated tests only |

**Checked through external tools:**

- **Lean** (about 3,100 lines for this area): `Sha256Laws.lean` (streaming: `update a; update b` equals `update (a ++ b)`, with compression treated as an opaque total function), `HashLaws.lean` (CRC append), `Blake3UpdateLaws.lean` and `Blake3AbsorbLaws.lean` (two refactorings preserve the transition), `RandomLaws.lean` (the xoshiro step and the bound of `random_below`). Nothing relates SHA-256 compression to FIPS 180-4, the CRC table to the polynomial, or BLAKE3 to its specification; nothing covers HMAC, HKDF, the DRBG or `subtle`.
- **Tamarin + Maude** (`spec/tamarin/crypto`): three hand-written symbolic models (signed DH, an unauthenticated-DH negative control, an ACME request). `README.md` there says they are not generated from Oak and no Oak code implements them. They prove properties of protocols Oak does not ship.
- **The checked bitwise bundle** is not about cryptography: it is a Lean-kernel-checked end-to-end admission of one two-operand AND/OR/XOR declaration compiled to Wasm and two ELF objects. It is the shape of evidence `CRYPTO.md` gate C7 asks for, demonstrated on a program with no loop.

**What a native replacement needs, in order of value per effort:**

1. **Known answers as decided theorems or Oak tests** (C15). No new machinery; it moves the oracle from Go into the language and makes every target and lane run it.
2. **Semantics for five instructions** (C13). `sha256h` is four rounds of the compression the Oak body already defines; with that definition the unit's equivalence is compositional (sixteen groups of four rounds), not a monolithic bit-blast. This closes the one "trusted" verdict that tier-1 hashing rests on.
3. **Reference-equivalence theorems inside `oak prove`**: "the table equals the bit-serial polynomial" (256 decided cases) and "one compression equals the FIPS round function" replace the two gaps `VERIFICATION.md:65` lists and need only bounded evaluation.
4. **A leakage verdict in the native lane** (C10). The verifier already executes each body symbolically; tracking which registers and frame slots depend on parameters marked secret, and rejecting a branch condition or address that does, is the relational property `CRYPTO.md:178-184` describes, for the lane Oak controls. It also yields the erasure check (no secret-dependent slot live at return) that C9 needs. This is the one item that makes "verified" mean something for cryptography that Lean never gave.
5. **Loop and frame shapes** that keep HMAC, HKDF and the finals out of the proven set today are listed verbatim in F7; some are one-line source changes (bind the discarded `hash.sha256` result in `hmac.oak:21`).
6. **Protocol properties**: a native stand-in for Tamarin is an unbounded-session symbolic checker with equational theories. That is far outside v1. Until Oak has a protocol implementation, the honest native statement is the typestate and invariant checks `docs/notes/security-protocol-pocs.md` describes, and the Tamarin models are research.

Speed: `--verified` on the 20-line program in F7 took 82 s wall (147 s CPU) with an empty verdict cache, and
`--native` on the hash probe took 2 min 26 s. If the verified profile is to gate standard-library crypto in CI
on three targets, the verdict cache has to be shared and keyed by source digest.

## 10. Recommendation for the v1 cut (assignment question 7)

**Inside the promise (after the P0 items):**

- `hash`: SHA-256 (one-shot and incremental), CRC-32C, BLAKE3 hash mode. Contract: bit-exact digests on every supported target, no allocation, failure only for a short output. Explicitly no side-channel claim and no "use this as a MAC" claim. States opaque (C2), tested on arm64 hardware (C6), official vectors in CI (C7).
- OS entropy: `entropynative_fill` with a typed failure (C3) and a frozen host-hook contract (R8, C16).
- `random` (xoshiro) as a deterministic generator, opaque, out of the prelude, documented as not for secrets (C5). `uuid` parsing and formatting; UUID generation only in the decoupled form (C4).

**Outside the promise, shipped and labelled experimental:** `crypto/subtle`, `crypto/hmac`, `crypto/hkdf`, `crypto/drbg`,
X25519. The label should be visible where the user types the import, not only in `CRYPTO.md`.

**Evidence bar to promote a keyed primitive:**

1. Complete official vectors and Wycheproof, pinned, on all three tier-1 targets, hardware and portable, every lane (C7).
2. Nightly differential fuzzing against a mature implementation.
3. Constant time at two levels: enforced in the source by types (C10), and tested on the binaries CI ships at every supported `--opt` (C11); for the native lane, a leakage verdict.
4. Erasure that survives optimization, with a binary-level test (C9).
5. Opaque key and state types, typed failures, no droppable results (C2, C3).
6. The call tree passes `--verified`, assembly units included (C13, C14).
7. A written threat model and a review by an outside cryptographer of the API and the implementation.

## Outside my scope

- **Diagnostics:** `error[OAK-B0000]: subslice() first argument must be a view or span variable` is printed with no file or line (five times for `$WORK/kat` before I changed `subslice(span(&out), ...)` to `span(&out)[a:b]`).
- **Native lane cost:** see the timings at the end of section 9; `main` with a 1 MiB local array is "left to the C backend (a frame of 1048688 bytes)".
- **Borrow checker:** with a mutable top-level array, a call to any function while a view of the array is live is rejected as a possible write (`OAK-B0103`), which makes module-level buffers awkward; conservative, not wrong.
