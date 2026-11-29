# verify-stdlib: findings re-run at tip (`da15f551`)

Verifier `verify-stdlib`. Compiler under test: `$OAK_TIP`, built from `specification` @ `da15f551`
(15 commits past `40d236d3`). Host: darwin/arm64. Every row below is about `$OAK_TIP`.

**Result.** 33 findings were assigned. 32 were re-run (5 of them only in part, see the list below).
31 reproduce as claimed. One reproduces but is overstated (stdlib-core F7, the `sort` dispute).
None is fixed and none has changed behavior. One was not run (lib-networking 6, which needs the Go
transport archive).

**The `sort` dispute is settled in favor of language-design-freeze F3.** A record with an
`operator(<)` binding does sort through `sort.sort_span`. stdlib-core F7 is right that a record
without the binding fails with errors located inside the library, and wrong that there is no
comparator form.

**The three later commits change no verdict.**

- `b3da74ac` moved the networking library from `lib/rpc` to `stdlib/net/*`. Findings 2 and 3
  reproduce against the new location with only the import paths changed; finding 6's code is still
  there.
- `f644dc51` adds upload functions whose externs declare the same two effects as the rest.
- `df791979` (#826) turns three specific C-stage failures into Oak diagnostics (a record with no
  layout, an ELF section name on darwin, an export that spells an internal C name). None of the
  C-stage failures in these findings is among them: they are still raw C compiler or linker errors.

## How the runs were done

- One job at a time, 120 to 175 second timeouts, private caches. The repository snapshot was only
  read (`git show`, `git grep`, `git diff`, `git archive` to scratch); `git status` there is clean.
- Reviewers' probe files were copied into my scratch directory and built with `$OAK_TIP`. Where a
  report pastes a program and the reviewer's file exists, I used the file.
- Not available to me: a linux/arm64 container, a WASI host, and the Go transport archive
  (`liboaknet.a`). Parts that need them are marked NOT RUN.
- Stress inputs: only the two that findings depend on. stdlib-text 5's own probes (200 KB and
  800 KB static arrays, about 10 s of CPU in total) and stdlib-hosted F2's sparse 5 GiB file (no
  memory; the probe removes it).
- Scratch directory with every probe, binary and log:
  `probes/verify-stdlib`
  (logs under `logs/`, one file per run).

## Table

| Report | ID | Title | Claimed severity | Verdict at tip | Observed | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| stdlib-core | F1 | `rings.mpsc_push` and `mpmc_push` accept a push into a full one-slot ring; the item is lost | high | REPRODUCES | The report's program exits 130 under `oak build` and `oak run` (a correct ring gives 132). `oak test` on the reviewer's suite: `TestMpscCapacityOne` fails `invariant:2`, `TestMpmcCapacityOne` fails `invariant:12`; the capacity-2 control passes. | `rings.oak` is unchanged since the snapshot. The source comment promises "false when the ring is full (nothing changes)" and the README asks only for a power of two, which admits 1. The ticket producers (SUSPECTED in the report) were not run. |
| stdlib-core | F2 | Slicing a view or span whose element is a record from another package emits C that does not compile | high | REPRODUCES | `error: unknown type name 'oak_view_oak_slab__SlabSlot'; did you mean 'oak_view_oak_slab_SlabSlot'?` (3 errors), then `oak build: C compilation for darwin/arm64 failed`, exit 1. Same for `hash_table.HashSetSlot`, `array_list.Cursor`, a span (`oak_span_oak_slab__SlabSlot`), a record from a user package, and under `--native` (`main` is left to the C backend). | Control: the same slice over a record declared in `package main` builds and exits 2. |
| stdlib-core | F3 | Importing any library package puts the whole prelude in scope unqualified and reserves its 77 names | high | REPRODUCES | With only `import("bytes")`, `Option`, `option_or`, `RingCursor`, `ring_push` and `CollectionError` resolve (exit 0). A user `ring_push` gives `import: declaration "ring_push" conflicts with a standard library export`, exit 1, with no code, file or line; the private `id_pool_storage_bytes` is reserved too. With no import: `OAK-T1002 … ADT type Option not found`. | `std.oak` at tip has 76 `pub` declarations and 1 private. `75-standard-library.md` §5 lists four core types only. |
| stdlib-core | F4 | A writable span cannot be passed where a read-only view is expected | high | REPRODUCES | All five spellings are rejected with the report's diagnostics: `OAK-T1101 … expected []u8, got [*]u8` (three forms), `OAK-T0000 … view argument must be &owner of an owned array`, `OAK-T0000 … view requires an owned array [N]T or a Buffer[T]`. | The spec has no span-to-view form for a plain element span; `50-borrowing.md` §8c item 5 covers only a view of an array field of a span's element. |
| stdlib-core | F5 | The `rings` example in the README does not compile; a span of a global cannot be live across a call that does an atomic operation | high | REPRODUCES | README example: two `OAK-B0102` errors at `readme.oak:13:25` (`owner "data"` and `owner "state" cannot be used while writable access is active`), exit 1. Minimal `Atomic` form: four `OAK-B0102` errors at `inline:bump:1:9:31` and `inline:bump:1:11:23` (the report shows the first two). The no-`Atomic` control builds; a ring over local storage builds and exits 5. | Same four errors with `$OAK_HEAD`. |
| stdlib-core | F7 | `sort` orders only types with a built-in `<`; a record sort fails inside the library; there is no comparator or key form | medium | OVERSTATED | The report's program reproduces: 14 errors `OAK-T1103: <stdlib>/sort.oak:29:34 … operator < requires numeric types, got P and P`, none at the call. But with `operator(<)` declared on the record, `sort.sort_span` sorts: probe `r01` exits 40. A 300-record check ordered by the second field, descending, through the binding exits 0: sorted, same elements, and `sort_is_sorted`, `sort_lower_bound` and `sort_search` agree. Two controls (sort call removed; binding flipped) fail as they should. | The operator binding is the comparator form. Still true: the requirement is not declared, so the errors point into the library; there is no function-valued comparator or key, so a type has one order. `sort.oak`'s own header says "generic in the element type through `<`". |
| stdlib-text | 1 | String literals are miscompiled when an escaped byte is followed by a hex digit | critical | REPRODUCES | `str_bytes("\0001")`: the program prints `01006f61` and exits 0, with the default build and with `--native` (the spec's bytes are `00303031`). Emitted C: `static const u8 str_lit_1[] = "\x00001";`. Emitted C under ASan and UBSan: `global-buffer-overflow … READ of size 1 … 0 bytes after global variable 'str_lit_1' … of size 2`, exit 134. `str_bytes("\x012")`: exit 218 (spec: 201). `str_bytes("éa")`: `error: hex escape sequence out of range`, exit 1; `"über-café: 42€ée"` fails the same way. | `escapeCString` is identical to the snapshot (now `codegen/codegen.go:616`). `10-syntax.md` §2a confirms the expected bytes (`\0` is NUL, `\xHH` takes exactly two digits). `text_literal("\x012")` is correct (exit 201). |
| stdlib-text | 2 | Text cannot be stored: no `string` or `[]u8` in a record, array or ADT payload | high | REPRODUCES | `OAK-B0109 … cannot store borrowed access in an aggregate without a proven destination lifetime` for a record with a `string` field, for `[3][]u8`, and for a sum type with a `string` payload. | One part of the title is too broad: a local record with a `[]u8` field built from a named view builds and exits 39, as `50-borrowing.md` §8b allows. The same shape with a `string` field is rejected. Such a record still cannot be returned, passed or stored (§8b; not re-run). |
| stdlib-text | 3 | `import(std)` plus any package import breaks the text builder, and the two views define distinct types | high | REPRODUCES | `fluent call .finish_text: finish_text belongs to the standard library package "strings"; add import("strings")` (no code or position), exit 1. After adding the import: `OAK-T1101 … expected strings.TextBuilder, got TextBuilder` and `… expected Result[u32, TextError], got Result[u32, strings.TextError]`. | The spec sentence the report cites (`75-standard-library.md` §5, "one nominal identity") is about the four core types; the spec says nothing else about mixing the flat and qualified views. The non-fluent spelling builds under the same imports. |
| stdlib-text | 4 | `float_parse` returns a wrong value when the integer part has more than 800 digits | medium | REPRODUCES | Exit 1: `"1"` + 800 zeros + `"e-800"` parses as 0.1. Python gives 1.0. | The package header promises agreement with `strconv.ParseFloat`. |
| stdlib-text | 5 | Quadratic work on ordinary inputs: split and fields iteration, prefix checks, substring search | medium | REPRODUCES | User time at `--opt 2`: `text_split_next` loop 0.30 s at 200 KB and 4.54 s at 800 KB; `text_fields_next` 0.29 s; prefix strip 0.29 s; `text_index` with the hostile needle 4.00 s; `text_split` under 0.01 s. | `text_split_next` validates the whole source on every call (`strings.oak:650`). `75-standard-library.md` §15 asks for "bounded work", not linear work, and `STRINGS.md` documents the O(n·m) search, so this is a cost finding more than a spec violation. |
| stdlib-text | 6 | Sixteen text read operations abort the process on invalid UTF-8 | medium | REPRODUCES | `oak: assertion failed at <stdlib>/strings.oak:499`, exit 133. | 12 direct callers of `text_require` plus 4 through them. `75-standard-library.md` §8 says invalid encodings are recoverable values. |
| stdlib-text | 7 | `normalize` writes partial output on failure and does not report how much | medium | REPRODUCES | Exit 0, which the probe returns only when the call failed, `out[0]` is `a`, `out[4]` is `e`, and `normalize_written` is 0. | `75-standard-library.md` §8 requires atomic failure or an exact committed count. |
| stdlib-hosted | F2 | The `io` port cannot express ordinary file access | high | REPRODUCES on darwin; linux/arm64 and wasip1 parts NOT RUN | Opening a missing file completes with error 0 and creates a 0-byte file. A `0444` file: error 3 (`Access`, errno 13). A 73-byte path: error 6 (`Invalid`). Copying a missing source exits 0 and creates both files. `stat` of a 5 GiB file: `error=8` (`TooLarge`) with the size 5368709130 in the window. | The port behaves as `120-io.md` §2 specifies; the finding is that this is the only file API. The `EROFS` row needs a container. `cmd/oakcurl` at tip still binds `fopen`, `fwrite` and `fclose`. |
| stdlib-hosted | F3 | No host facility exists outside the C backend | high | REPRODUCES | `--link oak`: `oak build: link: host__oak_uhost_uwrite is an extern binding to oak_host_write_call; a natively linked program has no C to provide it`, exit 1. `--verified`: `verified profile: 3 bodies are not proven … left to the C backend: a call to host__oak_uhost_uwrite`, exit 1. | Run on darwin/arm64 only, as in the report. |
| stdlib-hosted | F4 | Gate G6 has no evidence on the tier-1 native targets | high | REPRODUCES | At tip `wasm.yml:108` is still the only workflow that names the hosted-runtime tests, in a job on `ubuntu-24.04` with an x86-64 Wasmtime. `tools/hosttests` in list mode on the tip's test files: 204 tests, the same list as the reviewer's, with none of the six hosted-runtime tests. Checkpoint is 56 lines of Oak and 198 lines of C. | `928f58cd` adds a release job on `macos-15` and `ubuntu-24.04-arm` that builds and runs `cmd/oakcurl`, which reads arguments and writes stdout. It runs on tags and manual dispatch only and does not run the G6 tests. |
| stdlib-hosted | F6 | Writes ignore the descriptor: anything but 2 goes to stdout | medium | REPRODUCES on darwin; linux/arm64 and wasip1 NOT RUN | Exit 0, 0 bytes on descriptor 4, 62 bytes on stdout. | The shim is unchanged (`codegen/codegen.go:2684`). `host.oak` documents the behavior; `streamnative.oak` says "to descriptor fd". |
| stdlib-hosted | F7 | The entry point has no specified contract | medium | REPRODUCES on darwin; linux/arm64 and wasip1 NOT RUN | `i32(256)` exits 0; `i32(300)` 44; `i32(-1)` 255; `i64(4294967298)` 2; `u8(200)` 200; `true` 1. `main` with a parameter, and a program with no `main`: `Undefined symbols … "_main"`, `ld: symbol(s) not found`, exit 1. | I found no spec text on `main` beyond `90-backend.md:143`. |
| stdlib-crypto | F1 | One `uuid_v4` value reveals the generator's seed and every other UUID | high | REPRODUCES | The reviewer's own `recover.py` (byte-identical copy) on the output of a tip-built probe, two runs with fresh OS entropy: the seed is recovered from the first UUID and UUIDs 2 to 4 are predicted, each `== program output`. | The flat-prelude probe (`import(std)` only) builds. `uuid_v4` still takes `[*]random.Xoshiro`. The package comment documents the limit, as the report says. |
| stdlib-crypto | F2 | A failed entropy source or an uninstantiated generator yields an all-zero key in a program that builds without a diagnostic | high | REPRODUCES on darwin; wasip1 part NOT RUN | Emitted C linked with the reviewer's failing hook prints the report's output exactly: `xoshiro token … b4f275cb365fec992a455649781f6ebf`, `drbg key … 00000000000000000000000000000000`, `fill(300) FAILED`. `oak vet` reports nothing about the dropped results. | `oak build --profile strict` does reject the reviewer's probe, but only for the loop in its own `emit` helper (`OAK-D0103`). A loop-free program that drops the same three `Bool` results builds under the strict profile. |
| stdlib-crypto | F3 | The generator's secret state and every hash state are plain `pub` records: readable, forgeable and copyable | high | REPRODUCES | Output identical to the report: the copied generator repeats the stream (`0ffb80875a3e9022a4941a3fa1b0d361` twice), K is read from outside the package, and the forged state is accepted (`9d2923434328ccd07f48c7783861581c`). | `Drbg`, `Sha256State`, `Blake3State` and `Xoshiro` are still `pub … struct` at tip. |
| stdlib-crypto | F4 | The C optimizer deletes zeroization in `drbg_uninstantiate` | high | REPRODUCES | Disassembly of `_oak_scoped`. Default `--opt 1`: after the call to `drbg_generate` the only stores are `stur q0, [sp, #0x4c]` and `stp q0, q0, [sp, #0x30]`; K at `[sp+0x10, sp+0x30)` is not cleared. `--opt 2` and `--opt 3`: no store after the call, only the stack-protector epilogue. | `CRYPTO.md` and `drbg.oak` disclaim erasure, as the report says. |
| stdlib-crypto | F8 | The DRBG is seeded once and never again; the nonce requirement is not enforced | medium | REPRODUCES (by reading, as in the report) | `drbg.oak` and `entropynative.oak` are unchanged since the snapshot: the only automatic limit is 2^48 requests, `drbg_reseed` has no caller in the library, and nothing handles a duplicated process image. One run added: a 32-byte seed is accepted and a 31-byte seed refused (exit 10). | The duplicate-stream consequence is F3's copy, which reproduces. |
| lib-networking | 2 | A handler that logs, allocates, reads a file or draws entropy cannot be served | high | REPRODUCES (code moved to `stdlib/net/http.oak:58`) | The report's program with its imports changed to `net/http` and `net/status`: `error[OAK-E0105]: main.oak:16:42: run: the value for parameter handler of net/http.serve, whose type allows effects { Os.Syscall, Thread.Block }, performs Host.Write: logging -> write_out`, exit 1, under `oak vet` and `oak build --emit-c`. The unrowed control builds and runs. | No archive is needed: the effect check fails before linking. The same closed row is on `httptest.run` and `call`, `grpctest.run` and `unary`, and `nettest.run`. |
| lib-networking | 3 | The externs declare fewer effects than they perform, so `forbids` passes falsely | high | REPRODUCES for the checker; the final link is NOT RUN | With imports adapted, functions declared `forbids { Memory.Allocate, Host.Read, Host.Write }` over `grpc.send` and `http.listen_tls` pass `oak vet` (exit 0, no effect diagnostic) and `oak build --emit-c`. Control: `forbids { Os.Syscall }` on the same call gives `OAK-E0101`. The full build stops at `missing Oak networking archive for darwin/arm64`. | Code at tip: `stdlib/net/grpc.oak:17`, `stdlib/net/http.oak:9`. The Go side still copies each message onto its heap (`lib/net/native/abi.go:247`) and reads files (`network.go:56`, `:225`). |
| lib-networking | 6 | A server that ends a stream with gRPC status 17 makes the Oak client report a clean end of stream | medium | NOT RUN | Needs the Go transport archive and a Go gRPC peer. | The code still exists at tip, unchanged in substance: `stdlib/net/grpc.oak:48` maps -17 to `.End` before it looks at errors, and `lib/net/native/transport.go:47-53` returns -17 for end of stream and the negated peer status otherwise. |
| language-design-freeze | F1 | No future keyword is reserved | high | REPRODUCES | `q05` (function `if`, locals `for`, `else`, `continue`, `let`, `const`, `mut`, `loop`, `in`) builds and exits 55; `q06` exits 136. `if x > 2 { … }` gives `OAK-T1001 … undefined variable: if`; `for …` gives `parse failed: ..`; `continue` gives `undefined variable: continue`. | `token/token.go` is unchanged: 15 keywords. The spec reserves nothing more. |
| language-design-freeze | F2 | Interface constraints and receiver methods do not work end to end | high | REPRODUCES | `c15`: `OAK-T1201: 6:29 … function expects 1 arguments, got 2`. `c08`: `OAK-T0104 … Sq does not satisfy T: Shape`. `c09`: a struct method cannot be called. `c09b`: a sum-type receiver works (exit 4). `c16`: `method m argument 1: expected i32, got int`. | `10-syntax.md` §9 and the `STATUS.md` row present interfaces as a working constraint form. |
| language-design-freeze | F3 | The ad-hoc polymorphism that works is undeclared duck typing through operator bindings | high | REPRODUCES | `r01` exits 40; `r02` gives `OAK-T1103: <stdlib>/sort.oak:29:34 …` in the callee. `c07` names the instance `biggest_Point`. `c18` and `c19`: a second declaration of a name replaces the first with no diagnostic. `c20` exits 8. | This is the evidence that settles stdlib-core F7. |
| language-design-freeze | F4 | `try`, the checked builtins and `derive.compare` find `Result`, `Option`, `Overflow` and `Ordering` by spelling | high | REPRODUCES | `w01` exits 52. `i03`: `variant Err not found in ADT Result`. `i02`: `OAK-M0401 … the declared return type is read as spelled, Result[…] or Option[…]`. `i04`: C error at `OAK_CHECKED_ARITHMETIC_NEEDS_RESULT_AND_OVERFLOW(u32_checked_add);`. `i05`: `declaration "Option" conflicts with a standard library export`. | |
| language-design-freeze | F5 | The integer literal default has three meanings | high | REPRODUCES | `b01`: `expected type i32, got int`. `b02`: C error `use of undeclared identifier 'oak_int'`. `u01`: `unknown type name 'oak_byte'`. `b03` exits 1 (32-bit wrap in the binary). `oak prove`: `refuted int_wrap: counterexample (no parameters)` for the same body. | The two prover commits at tip (`d84058c3`, `da15f551`) do not change the result. |
| language-design-freeze | F6 | `STABILITY.md` has no row for most of the language, and six of its seven frozen rows are contradicted | high | REPRODUCES | `STABILITY.md` is unchanged at tip: 7 frozen rows of 35, and no row for `try`, `while`, `break`, `return`, `defer`, function literals, `theorem`, refinement types, interfaces, methods, the entry point, `unsafe` or literals. The probes cited against the frozen rows give the report's results: `f05` exits 7; `f02` and `f03` are accepted; `f09` emits an undeclared C identifier; `d12` is a C error; `d14` and `f06` are parse errors; `g03`, `i01` and `o04` fail as described. | The case against the views-and-spans row rests on the borrowing review's findings, which I did not run. Since #831 the spec says `->` match arms are accepted, so that one item is no longer a contradiction with the chapter. |
| language-design-freeze | F7 | No mechanism marks a surface experimental, and the `oak` version line is never read | high | REPRODUCES | A module with `oak 99.0.0` builds; a module with no `oak` line builds; `experimental closures` gives `OAK-M0112 … oak.mod:3: unknown directive "experimental"`, exit 1. | At tip `Manifest.Oak` is read only by a test. `83-modules.md:232` calls the line "informational in v1". |

## Findings that are FIXED, CHANGED, OVERSTATED or NOT RUN

- **OVERSTATED: stdlib-core F7.** The headline says `sort` orders only types with a built-in `<`
  and has no comparator form. A record with an `operator(<)` binding sorts correctly at tip, small
  and large. What stands is narrower: a record without the binding gets 14 errors located in
  `<stdlib>/sort.oak` and none at the call, and there is no function-valued comparator or key.
- **NOT RUN: lib-networking 6.** It needs the Go transport archive and a Go gRPC server. The
  sentinel code is still present at tip.
- **NOT RUN in part:**
  - stdlib-hosted F2, F6, F7: the linux/arm64 and wasip1 halves (no container, no WASI host). The
    darwin halves reproduce.
  - stdlib-crypto F2: the wasip1 variant. The darwin run reproduces.
  - lib-networking 3: the final link (`Built … effalloc`). The effect checker's acceptance, which
    is the finding, is shown by `oak vet` and `oak build --emit-c`.
- **FIXED: none. CHANGED: none.**

## Totals

| | Count |
| --- | --- |
| Findings assigned | 33 |
| Re-run at tip (5 of them in part) | 32 |
| Reproduce as claimed | 31 |
| Reproduce but overstated | 1 |
| Fixed | 0 |
| Changed | 0 |
| Not run | 1 |

By report: stdlib-core 6 (5 reproduce, 1 overstated); stdlib-text 7 of 7; stdlib-hosted 5 of 5;
stdlib-crypto 5 of 5; lib-networking 2 of 3 (1 not run); language-design-freeze 7 of 7.

## Worse than reported

- **lib-networking 2 and 3 now apply to the standard library.** `b3da74ac` put the closed handler
  row and the under-declared externs into `stdlib/net/*`, so they are standard-library signatures
  and no longer a separate module's.
- **stdlib-text 2:** a `string` field is rejected even when the string is first bound to a local,
  which is the form accepted for a `[]u8` field.

## Checked in passing (not in my list, not in the totals)

- stdlib-hosted F1 (`host_write` reports success for a failed write) reproduces at tip on darwin:
  the report's program exits 0 with stdout closed and with stdout opened read-only. The shim's
  unchecked `fflush` is unchanged.
