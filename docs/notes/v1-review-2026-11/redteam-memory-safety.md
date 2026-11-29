# Memory-safety red team: v1.0.0 readiness review

Reviewer `redteam-memory-safety`. Black-box soundness test of the guarantee in
`docs/spec/50-borrowing.md` §7 ("Out-of-range access is never undefined behavior") and
§12 of `20-types.md` (refinements as bounds evidence), with the compiler source read
only to aim probes and to locate causes.

Conventions:

- **Snapshot** = `specification` @ `6152059b` (`$OAK`, source at `$REPO`); line numbers are
  snapshot lines. **Head** = `40d236d3` (`$OAK_HEAD`).
- Every finding below **reproduces at head**; none is fixed by `2c9142b8`, `f1f963e1` or
  `40d236d3`.
- Probe sources, emitted C and binaries:
  `probes/redteam-memory-safety/p/`
  (`<id>.oak`, `<id>.c`, `<id>.head.c`; `pv/` holds the `oak prove` files). Runners:
  `run.sh` and `head.sh` one level up.
- Recipe for every sanitizer result (the driver's own flags are
  `-std=c99 -ffp-contract=off -Wno-parentheses-equality -O1`, `cbuild.go:96,140`):

  ```sh
  $OAK build --emit-c -o p.c p.oak                       # or $OAK_HEAD
  clang -std=c99 -ffp-contract=off -Wno-parentheses-equality -g -O0 \
        -fsanitize=address,undefined -fstrict-flex-arrays=3 -fno-sanitize-recover=all \
        -fno-omit-frame-pointer -o p.san p.c -lm
  ASAN_OPTIONS=detect_stack_use_after_return=1 ./p.san
  ```

  `-fstrict-flex-arrays=3` matters: Oak arrays are `struct { T v[N]; }`, and without it
  UBSan treats the trailing member as a flexible array and reports nothing.
- "C lane" is `oak build` (the default). "Native" is `oak build --native`. Exit 133 is the
  defined trap (`__builtin_trap`, SIGTRAP on darwin/arm64).

## 1. Scope covered

Read: `docs/spec/50-borrowing.md` (§1–§8e, §12, and the extent-facts chapter, lines
1142–1405), `65-machine-memory.md`, `20-types.md` §11.0 and §12, `10-syntax.md` §2d, §2e,
§3c, §3d, §4b; `typechecker/extents.go` (all 2,345 lines); `typechecker/typechecker.go`
5590–5860 and 3130–3180; `typechecker/refinements.go` 60–140 and 290–340;
`typechecker/mono.go` 25–260; `typechecker/genericfn.go` 1–80 and 400–470;
`codegen/codegen.go` 1330–1400, 1425–1470, 1750–1975, 3096–3290, 3336–3410, 3440–3740,
4440–4680; `codegen/slices.go`, `codegen/byte_pack.go`, `codegen/sequence.go` 1–830;
`parser/defer.go`, `parser/return.go` 255–300 and 455–480; `compiler/inline.go` 640–800;
`compiler/synth.go`; `cbuild.go`; the reports of `borrowing-ownership`, `optimizer`,
`adt-patterns-records` (to avoid repeating them).

Ran: 132 probe programs (list in the appendix), each built and run on the C lane, built
from emitted C with ASan and UBSan, and built with `--native`; every finding re-run with
`$OAK_HEAD`; three `oak prove` files; three `--verified` builds; assembly inspected for
one large-frame program on darwin/arm64 and (cross-compiled with `zig cc`) linux/arm64.

Not covered: RV64 and Wasm lanes; `--link oak` and `oak-image`; atomics and volatile
access (`65-machine-memory.md` is about those, and they need threads or MMIO to attack);
the REPL; `oak test`'s harness; `Buffer`, arenas and anything under `unsafe` or
`c.extern`; SIMD loads and stores (`simd.load_E` has `_proven` twins fed by the same
facts as MS-3 to MS-9, not probed); kernels and Metal. Linux binaries were not executed
(no user-mode emulator); MS-16 is from reading assembly.

## 2. What is solid

Only what I ran. "Trap" means exit 133 on the C lane, under sanitizers, and natively.

| Class | Probes | Result |
|---|---|---|
| Dynamic out-of-range read or store: owned array, view, span, nested array, zero-length array | `b01`–`b06`, `i05`, `i06` | trap |
| Wrapped index `a[i - 1]` with `i = 0`; `v[i + k]` wrapping in `u32` | `b07`, `nat6` | trap; wrap-then-check, C and native agree |
| 64-bit index whose low 32 bits are in range (`2^32 + 1`), read and store, array, view, span | `b08`–`b10`, `nat1` | trap (index compared as `u64`) |
| Negative signed index on an unproven access | `b11`, `b12`, `nat7`, `nat8` | trap |
| `a[lo:hi]` with `hi > len` or `lo > hi`; `subslice` with `start > len`, `n = 2^32 - 1`, `start = 2^32 - 1` | `b15`–`b19`, `nat4`, `nat5`, `nat9` | trap (comparison without overflow) |
| Record element field past the end | `nat10` | trap |
| Value-less bindings: scalar, record, array of records, sum, float | `i01` | zero on all lanes, after the stack was dirtied |
| Global initializers | `i04` | `OAK-T0501` (constants only: no initialization order to attack) |
| Non-tail recursion | `i03` | `OAK-D0101` in the default profile |
| Function values: signature mismatch; zero value inside a sum, a record in a sum, an array of sums | `x03`–`x05` | `OAK-T1101`, `OAK-T0801` |
| Borrowed strings stored in a global, a global array element, a global record field, a sum payload, returned directly or through a conditional | `u01`–`u06` | `OAK-B0101`, `OAK-B0109` |
| `str_from_utf8` on invalid bytes | `u07` | trap |
| Refined value from a base value by assignment, field store, array or view or span variance, `Opt[u16]` to `Opt[Slot]`, function-type variance | `r01`–`r07`, `r09`, `r10`, `r19` | `OAK-T1101` / `OAK-T0000` |
| Zero value outside a refinement: array, record in array, global | `r11`–`r13` | `OAK-T0602` |
| `span_as` / `view_as` over `Bool`, enum, or mixed-width fields; `view_as` of a call | `c03`–`c05`, `c01` | type error; `OAK-B0000` |
| Out-of-range literal (`i8(200)`), bitwise on signed | `x06`, `x07` | `OAK-T1501`, `OAK-T1103` |
| Const-generic length: a constant index proven for `N = 8` is not reused for `N = 2` | `x01` | trap (proofs are per instantiation) |
| Match on a call returning a sum | `f04`, `f05` | scrutinee evaluated once (hoisted) |
| Native lowering of indexing, stores, slices, subslices | `nat1`–`nat10` | agrees with the C lane on every probe |
| Native lowering under the unsound facts of MS-3 to MS-9 | `d01`, `d02`, `h03`–`h09`, `g01`, `g02`, `k01`–`k05`, `m07`, `n01`, `n02`, `n04`, `v01` | **trap natively** in all 19: the natively lowered body keeps its guard (`d01`: `asm unit poke: proven equal to its Oak body`, and the Oak body traps). `--verified` built `v01` and it traps; it refused `k01`/`k05` ("every path traps") |
| Stack overflow from one 64 MiB frame, darwin/arm64 | `i07` | SIGSEGV through `___chkstk_darwin` (a crash, not corruption) |
| Interpreter (`oak prove`) on out-of-range read, negative index, wrapped index, bad subslice | `pv/t1` | reports the failure (`open ... array index out of bounds`), never a silent value |

## 3. Findings

| # | Claim | Severity | Status | Lanes |
|---|---|---|---|---|
| MS-1 | The C emitter writes an operand twice in three bounds-checked forms; the check sees one value and the access another | critical | CONFIRMED | C; `--native` where the body falls back to C |
| MS-2 | A literal match on an effectful scrutinee evaluates it once per arm | critical (miscompile) | CONFIRMED | C |
| MS-3 | Bounds proofs are keyed by source position; `defer` clones one statement to several exits, so a proof for the guarded copy elides the check of the unguarded copy | critical | CONFIRMED | C; refinement variant also `--native` |
| MS-4 | A fact about a global cursor survives a call that writes the cursor, in every block expression, inside the condition itself, and through any function named `cap` | critical | CONFIRMED | C; refinement variant also `--native` |
| MS-5 | An upper bound on a signed index proves the access; a negative index is read and written unchecked | critical | CONFIRMED | C; refinement variant also `--native` |
| MS-6 | A lower bound is kept through a loop whose trailing `i = i + c` wraps | critical | CONFIRMED | C |
| MS-7 | The loop-entry kill does not see an assignment nested in an array literal, record literal, index, slice bound or variant payload | critical | CONFIRMED | C |
| MS-8 | Facts remembered for a `Bool` binding outlive the branch that assigned it, and are never cleared between functions | critical | CONFIRMED | C |
| MS-9 | "Minimum through a conditional" accepts an effectful operand | critical | CONFIRMED | C |
| MS-10 | `span_as` writes base values into refinement-typed fields | critical | CONFIRMED | C and `--native` |
| MS-11 | A value-less binding of a sum type holds a refined payload outside its refinement | critical | CONFIRMED | C and `--native` |
| MS-12 | `view_as` over a record with trailing padding reads padding, and `oak prove` decides a theorem the binary falsifies | high | CONFIRMED | C and `--native` |
| MS-13 | Generic instantiations are cached by a flat mangled name: `both[A_B, C]` runs `both[A, B_C]`; refinement arguments are erased; `Opt[Slot]` panics the compiler | critical (miscompile, narrow) | CONFIRMED | all |
| MS-14 | `--native` refuses valid programs instead of falling back to C | medium | CONFIRMED | native |
| MS-15 | `--native` build time is superlinear in the size of a local array | medium | CONFIRMED | native |
| MS-16 | No stack probing on Linux targets | medium | SUSPECTED | C, linux |

MS-3 to MS-9 are seven independent holes in one component, the extent-fact extraction and
kill logic of `typechecker/extents.go`. The decision procedure `indexUnder`, which is the
part `Oak.ExtentsRefinement` proves, was not at fault in any of them.

### MS-1. Operands emitted twice: the check and the access disagree (critical, CONFIRMED, reproduces at head)

Three emission sites write the same Oak expression into the C text twice. When that
expression has an effect, or reads state another operand writes, the bounds check is made
on one value and the access uses another. `codegen/sequence.go` hoists operands only when
a group has two hoistable sensitive members (`groupNeedsSequencing`, `sequence.go:364-376`)
and never hoists an identifier (`unhoistable`, `sequence.go:150-153`), so neither case
below is hoisted.

**(a) Store into an owned array.** `codegen/codegen.go:2520` defines
`#define oak_store(base, len, i, v) do { if ((u64)(i) >= (u64)(len)) { __builtin_trap(); } (base)[(i)] = (v); } while (0)`;
`emitIndexAssignment` uses it at `codegen.go:4608-4617`.

```oak
COUNTER: u32 = 0
bump: (): u32 {
  COUNTER = COUNTER + u32(1)
  COUNTER
}
next: (): u32 {
  c: u32 = bump()
  d: u32 = c
  e: u32 = d
  f: u32 = e
  g: u32 = f
  h: u32 = g
  k: u32 = h
  l: u32 = k
  m: u32 = l
  n: u32 = m
  o: u32 = n
  p: u32 = o
  q: u32 = p
  q == u32(1) ? u32(0) | u32(6)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  a[next()] = 77
  i32(a[0]) + i32_bits_u32(COUNTER)
}
```

(`next` is longer than twelve lines only to keep the source inliner from binding the call
to a temporary; any non-leaf or long function does.)

```text
emitted:  oak_store( a.v, 4, (u64)( oak_next(  ) ), 77 );
f01  C lane   exit=3      (a[0] untouched, COUNTER=2: next() ran twice, the store went to a.v[6])
f01  UBSan    f01.c:557:5: runtime error: index 6 out of bounds for type 'u8[4]'      (snapshot and head)
f01  native   exit=78     (the specified result)
```

The same macro reads a global index twice around the value's call (`f02.oak`,
`a[IDX] = modify()` where `modify` sets `IDX = 6`): emitted
`oak_store( a.v, 4, (u64)( IDX ), oak_modify(  ) )`, clang evaluates the right-hand side
before the address, UBSan reports `index 6 out of bounds for type 'u8[4]'` (head too).
The specified result is `a[0] = 77`.

**(b) Slice of an owned array.** `emitOwnedArraySlice` (`codegen/slices.go:57-78`) emits
the low and high bounds once inside the checking helper and again for the length. The
sibling for views says "one evaluation per operand" (`slices.go:10`) and has it.

```oak
COUNTER: u32 = 0
spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))
next: (): u32 {
  COUNTER = COUNTER + u32(1) + spin(u32(2))
  COUNTER == u32(1) ? u32(4) | u32(4096)
}
sum: (v: []u8): u32 {
  t: u32 = 0
  i: u32 = 0
  while i < len(v) {
    t = t + u32(v[i])
    i = i + u32(1)
  }
  t
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  s: []u8 = a[u32(0):next()]
  i32_bits_u32(sum(s) + len(s))
}
```

```text
emitted:  (oak_view_u8){ ( a ).v + oak_arr_slice_low( (u64)( ((u32)( 0 )) ), (u64)( oak_next(  ) ), 4 ),
                         (u32)( (u64)( oak_next(  ) ) - (u64)( ((u32)( 0 )) ) ) }
f03  ASan     SUMMARY: AddressSanitizer: stack-buffer-overflow f03.c:557 in oak_sum   (snapshot and head)
f03  C lane   exit=135    native build exit=186     (a 4096-element view over 4 bytes)
```

**(c) Record element through a view that is not a name.** `emitCoreIndex`
(`codegen/codegen.go:1878-1892`) emits `( seq ).base[ oak_lv_idx( i, ( seq ).len ) ]`:
the base from one evaluation of `seq`, the length from another.

```oak
Rec: type = struct { x: u32, y: u32 }
COUNTER: u32 = 0
spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))
pick[R]: (v: View[Rec, R]): View[Rec, R] {
  COUNTER = COUNTER + u32(1) + spin(u32(2))
  COUNTER == u32(1) ? subslice(v, u32(7), u32(1)) | v
}
peek: (v: []Rec, i: u32): u32 = pick(v)[i].x
main: (): i32 {
  recs: [8]Rec
  recs[7].x = 5
  i32_bits_u32(peek(view(&recs), u32(1)))
}
```

```text
emitted:  return ( oak_pick( v ) ).base[ oak_lv_idx( (u64)( i ), (u64)( ( oak_pick( v ) ).len ) ) ].x  ;
f08  ASan     SUMMARY: AddressSanitizer: stack-buffer-overflow f08.c:572 in oak_peek   (snapshot and head)
f08  native   exit=0 ("peek left to the C backend"), so the --native binary has the same read
```

`f09.oak` is the same through a slice with one effectful bound
(`v[lo():u32(8)][i].x`): same report at `f09.c:578`. The specified behavior of both is a
trap (index 1 of a one-element view).

Not reachable today: the same double emission in `view_as`/`span_as`
(`codegen.go:3607-3610`), because the borrow checker requires a named view (`c01`,
`OAK-B0000`); `oak_index` and the view/span helpers evaluate once.

Why it matters: `buf[next_slot()] = x` is ordinary code, it is an out-of-bounds **write**
on the default lane, and `10-syntax.md` §3d promises one left-to-right evaluation.

### MS-2. A literal match re-evaluates its scrutinee for each arm (critical as a miscompile, CONFIRMED, reproduces at head)

Only matches over sum types hoist a non-identifier scrutinee
(`codegen/codegen.go:1454-1470`, `3137-3150`: gated on `tc.MatchResolution`). A match with
literal arms does not.

```oak
COUNTER: u32 = 0
spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))
next: (): u32 {
  COUNTER = COUNTER + u32(1) + spin(u32(2))
  COUNTER == u32(1) ? u32(1) | u32(0)
}
pick: (): i32 = next() ? | 0 => 10 | 1 => 20 | _ => 30
pick_is_20: theorem () { pick() == 20 }
main: (): i32 = pick()
```

```text
emitted (y01):  return ( ( oak_next(  ) == 0 ) ? 10 : ( oak_next(  ) == 1 ) ? 20 : 30 )  ;
emitted (y02, statement form):  if ( oak_next(  ) == 0 ) { ... } else if ( oak_next(  ) == 1 ) { ... } else { ... }
$OAK_HEAD prove t3.oak   ->  decided   pick_is_20: all 1 cases
./t3.bin                 ->  exit=30
y02 (adds COUNTER to the result): exit=32, specified 21
```

Not a memory error by itself; it is here because it is the same defect as MS-1 and
because a theorem `oak prove` decides is false of the default binary. `--native` refuses
all three programs (MS-14).

### MS-3. One proof, several copies: `defer` and position-keyed proofs (critical, CONFIRMED, reproduces at head)

A proven access is recorded as `provenIndices[positionKey(tok)] = true`
(`typechecker/extents.go:104-106`, `138-160`; the key is context, line, column, spelling,
`typechecker/mono.go:252-254`), and nothing ever records "not proven". The parser clones a
deferred statement before every `break` it can reach and once at the block's end
(`parser/defer.go:119-131`, `151-160`; `parser/return.go:286-292` does the same for a
`return` inside a loop). The clones are distinct nodes at one position. If one clone sits
under a guard, its proof elides the check of every clone.

```oak
IDX: u32 = 6
poke: (s: [*]u8, i: u32): () {
  n: u32 = 0
  while n < u32(1) {
    defer s[i] = 9
    i < len(s) ? { break }
    n = n + u32(1)
  }
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  poke(span(&a), IDX)
  i32(a[0])
}
```

```text
emitted:
    while ( n < ((u32)( 1 ))   ) {
      if ( i < ((u32)( s ).len)     ) {
        ( s ).base[ i ] = 9;
        break;
      }
      n     = oak_add_u32( n, ((u32)( 1 )) )    ;
      ( s ).base[ i ] = 9;                       <- no guard dominates this copy
    }
d01  ASan     SUMMARY: AddressSanitizer: stack-buffer-overflow d01.c:517 in oak_poke   (a write; snapshot and head)
d01  C lane   exit=1      native exit=133
d02  (defer note(v[i]), a read): stack-buffer-overflow d02.c:536 in oak_peek; native 133
```

The same aliasing discharges a refinement construction
(`refinementDischarged[positionKey(call.Token)]`, `typechecker/refinements.go:96-103`).
`r17.oak` defers `note(Slot(i))` under `i < u16(4) ? { break }`: the unguarded copy
constructs `Slot(999)` with no guard, and `TABLE[i]` with `i: Slot` is unchecked
everywhere. UBSan: `r17.c:526:12: index 999 out of bounds for type 'u8[4]'`; the
`--native` binary also returns without trapping (exit 0), because a function with a
refined parameter is left to the C backend.

Eleven checker tables are keyed this way (`grep 'map\[tokenKey\]' typechecker/`), among
them `refinementDischarged`, `shiftWidths`, `arithmeticTypes` and `expressionTypes`. Only
the two flow-sensitive ones are exploitable through cloning; the others are a hazard for
the next pass that clones. `compiler/synth.go:19-22` and `typechecker/genericfn.go:455-458`
show the authors know the hazard for synthesized and instantiated code; cloned code was
missed.

### MS-4. Global cursor facts survive the call that writes the cursor (critical, CONFIRMED, reproduces at head)

The spec admits a top-level unsigned scalar as an index and says the fact "dies ... at any
call to a program function ... before the statement that calls"
(`50-borrowing.md:1316-1330`). Three gaps:

1. The kill is called from `checkBlockStatement` only (`typechecker/typechecker.go:5666`).
   `checkBlockExpressionContext` (`5738-5748`) and `checkDeferredBlock` (`5777-5790`) do
   not call it, and a function body with a value and every arm of `?` are block
   expressions.
2. Nothing kills a fact inside the condition that established it
   (`CURSOR < 4 && bump() == 0 ? a[CURSOR]`), or inside one statement
   (`bump() + u32(a[CURSOR])`).
3. `isProgramCall` (`typechecker/extents.go:322-338`) treats `cap` as a builtin that
   writes nothing. No builtin of that name exists (`grep '"cap"'` finds only this line), so
   a user function named `cap` is invisible to the kill even inside a statement block.

```oak
CURSOR: u32 = 0
spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))
bump: (): u32 {
  CURSOR = u32(6) + spin(u32(2))
  u32(0)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  assert(CURSOR < u32(4))
  x: u32 = bump()
  i32(a[CURSOR]) + i32_bits_u32(x)
}
```

```text
emitted:  u32 x = oak_bump(  ); return oak_add_i32( ((i32)( a.v[ CURSOR ] )), ... );
h05  UBSan   h05.c:556:33: runtime error: index 6 out of bounds for type 'u8[4]'      (snapshot and head)
h05  C lane  exit=0      native exit=133
```

| Probe | Shape | UBSan (snapshot and head) |
|---|---|---|
| `h03` | `CURSOR < u32(4) ? { x: u32 = bump(); r = i32(a[CURSOR]) }` | index 6 out of bounds |
| `h04` | `CURSOR < u32(4) && bump() == u32(0) ? i32(a[CURSOR]) \| 0` | index 6 out of bounds |
| `h08` | `CURSOR < u32(4) ? { bump() + u32(a[CURSOR]) == u32(0) ? 1 \| 2 } \| 0` | index 6 out of bounds |
| `h09` | `CURSOR < u32(4) ? { a[CURSOR] = u8_trunc_u32(bump() + u32(77)) }` | index 6 out of bounds (a write) |
| `h07` | `while` body: `assert(CURSOR < u32(4)); x: u32 = cap(); r = i32(a[CURSOR])` | index 6 out of bounds |
| `h06` | `h07` with `bump()` for `cap()` | trap: the kill works in a statement block |
| `r16` | `CURSOR < u16(4) ? { x: u32 = bump(); s: Slot = Slot(CURSOR); ... get(s) }` | index 999 out of bounds; `--native` exit 0 |

### MS-5. A bound on a signed index proves nothing about its sign (critical, CONFIRMED, reproduces at head)

Fact extraction reads `i < K` from syntax and requires only that `i` is a local or an
admitted global (`typechecker/extents.go:921-946`); the declared type is not consulted.
The newer `scaled2DeclarationBound` does check (`unsignedExtentBinding`, `extents.go:1825`),
the older rules do not. The same holds for a refinement over a signed base.

```oak
IDX: i32 = -3
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  i: i32 = IDX
  i < 4 ? i32(a[i]) | 0
}
```

```text
emitted:  if ( i < 4 ) { return ((i32)( a.v[ i ] )); }
g01  UBSan   g01.c:512:22: runtime error: index -3 out of bounds for type 'u8[4]'     (snapshot and head)
g01  C lane  exit=1      native exit=133
g02  (i < 4 ? { a[i] = 9 }):  g02.c:512:7: index -3 out of bounds (a write)
v01  (no globals):  C lane UBSan index -3; `--verified` builds it and it traps
```

```oak
IDX: i32 = -3
S: type = i32 where value < 4
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
get: (i: S): u8 = TABLE[i]
main: (): i32 {
  k: i32 = IDX
  i32(get(S(k)))
}
```

```text
g04  UBSan   g04.c:514:12: runtime error: index -3 out of bounds for type 'u8[4]'     (snapshot and head)
g04  --native exit=1 at snapshot and head ("get left to the C backend (identifier i)")
```

`S(-3)` passes its guard, as it should: the predicate is `value < 4`. The error is using
that predicate as an index proof. The interpreter reports both programs correctly
(`pv/t1.oak`: `open neg_index_total: ... array index out of bounds: -128`).

### MS-6. A lower bound survives a wrapping increment (critical, CONFIRMED, reproduces at head)

`lowerBoundsSurviving` (`typechecker/extents.go:1945-1993`) keeps `L <= i` through a loop
whose last statement is `i = i + c` when the loop condition bounds `i` above, "so the
increment cannot wrap". It never compares the bound plus `c` with the width of `i`. The
law it cites has exactly that hypothesis and the Go does not establish it:
`theorem increment_without_wrap (i c U w : Nat) (hi : i < U) (hU : U + c ≤ 2 ^ w)`
(`spec/lean/Oak/Extents.lean:207`).

```oak
main: (): i32 {
  w: [48]u8
  n: u32 = 0
  i: u8 = 16
  while i < u8(64) {
    w[i - u8(16)] = 7
    i = i + u8(255)
  }
  i32(w[0])
}
```

```text
emitted:  w.v[ oak_sub_u8( i, ((u8)( 16 )) ) ] = 7;
k05  UBSan   k05.c:510:7: runtime error: index 255 out of bounds for type 'u8[48]'    (a write; snapshot and head)
k05  C lane  exit=7      native exit=133      --verified: refused ("every path traps")
k01  (the read form):                       index 255 out of bounds for type 'u8[48]'
k03  (i < u8(250), i = i + u8(10), [234]u8): index 240 out of bounds for type 'u8[234]'  (a natural wrap, no odd constant)
k04  (u32, i = i + u32(4294967295)):         index 4294967295 out of bounds for type 'u8[48]'
```

### MS-7. The loop-entry kill misses nested assignments (critical, CONFIRMED, reproduces at head)

A loop that assigns a participating binding must kill enclosing facts on entry, because
an earlier statement of the body runs again. The set of assigned names comes from
`assignedNames` (`typechecker/extents.go:1246-1298`), which descends into blocks,
declarations, matches, call arguments and infix operands, and into nothing else: not array
literals, record literals, index or slice operands, variant payloads, or the index of a
store target. A conditional with a block arm is legal in all of those.
`codegen/sequence.go:770-788` emits such a conditional in statement form whenever a
sibling arm needs sequencing, so the program compiles.

```oak
COUNTER: u32 = 0
spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))
bump: (): u32 {
  COUNTER = COUNTER + u32(1) + spin(u32(2))
  u32(0)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  t: u32 = 0
  n: u32 = 0
  i: u32 = 0
  while n < u32(2) {
    t = t + u32(a[i])
    q: [1]u32 = [1]u32{ n == u32(0) ? { i = u32(6); u32(1) } | bump() + bump() }
    n = n + u32(1)
  }
  i32_bits_u32(t)
}
```

```text
emitted:  t = oak_add_u32( t, ((u32)( a.v[ i ] )) );      (the fact i < 1 from `i: u32 = 0` survived loop entry)
m07  UBSan   m07.c:586:39: runtime error: index 6 out of bounds for type 'u8[4]'      (snapshot and head)
m07  C lane  exit=1      native exit=133
```

`assignsAny` (`extents.go:1186-1240`, used by `lowerBoundsSurviving`) and
`collectAssignments` (`extents.go:2088-2134`, used by `upperBoundsSurviving`) have the same
gaps and also skip `IfStatement` and `UnsafeBlock`; all three return "no assignment" for a
node kind they do not list. `containsProgramCall` (`extents.go:259-316`) is the only walker
of the four that fails closed. Without the sequencing trick the same programs pass every
Oak phase and fail in the C compiler (`m01`–`m06`: statements inside a parenthesized
expression), so a backend fix for that failure widens this hole.

### MS-8. `Bool`-binding facts are neither scoped nor reset (critical, CONFIRMED, reproduces at head)

`ok: Bool = i < len(v)` stores the condition's facts under the name `ok`
(`rememberBoolFacts`, `typechecker/extents.go:1120-1133`), and a later `ok ? ...` replays
them (`boolBindingFacts`, `extents.go:838-850`). The store is one flat map
(`typechecker/typechecker.go:600-602`). It is not saved and restored around arms, and
nothing clears it at a function boundary (`grep boolFacts typechecker/` shows no reset).

**(a) Across a branch.**

```oak
IDX: u32 = 6
FLAG: u32 = 0
peek: (v: []u8, i: u32, flag: Bool): u8 {
  ok: Bool = true
  flag ? { ok = i < len(v) }
  ok ? v[i] | u8(0)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  i32(peek(view(&a), IDX, FLAG == u32(1)))
}
```

```text
n02  ASan    SUMMARY: AddressSanitizer: stack-buffer-overflow n02.c:529 in oak_main   (snapshot and head)
n02  C lane  exit=1      native exit=133
```

**(b) Across functions.** A parameter is not a declaration, so it clears nothing.

```oak
IDX: u32 = 6
spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))
honest: (v: []u8, i: u32): u8 {
  ok: Bool = i < len(v)
  ok ? v[i] | u8(0)
}
evil: (v: []u8, i: u32, ok: Bool): u8 {
  z: u32 = spin(u32(1))
  ok ? v[i] | u8_trunc_u32(z)
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  i32(honest(view(&a), u32(1))) + i32(evil(view(&a), IDX, true))
}
```

```text
emitted:
u8 oak_evil( oak_view_u8 v, u32 i, Bool ok ) {
    u32 z   = oak_spin( ((u32)( 1 )) )  ;
    if ( ok ) {
      return ( v ).base[ i ]    ;
n04  ASan    SUMMARY: AddressSanitizer: stack-buffer-overflow n04.c:547 in oak_evil   (snapshot and head)
n04  C lane  exit=0      native exit=133
```

`evil` is three ordinary lines with no trick in them; it loses its bounds check because a
different function used the names `ok`, `v` and `i`. The map is program-wide, so the
"other function" may be in the standard library, which has such bindings
(`stdlib/json.oak:514`, `valid: Bool = at < len(src)`; `stdlib/url.oak:212`;
`stdlib/strings.oak:209`). I did not construct a reproduction against a library binding;
whether one survives to user code depends on what is assigned in between.

### MS-9. Minimum through a conditional with an effectful operand (critical, CONFIRMED, reproduces at head)

`limit: u32 = n < len(v) ? n | len(v)` gives `limit <= len(v)`. `conditionalMin`
(`typechecker/extents.go:2297-2345`) recognizes the shape by comparing the printed text of
the arms with the operands, and the declaration rule (`extents.go:1620-1650`) takes the
bound from the `len` operand whatever the other operand is.

```oak
COUNTER: u32 = 0
spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))
next: (): u32 {
  COUNTER = COUNTER + u32(1) + spin(u32(2))
  COUNTER == u32(1) ? u32(0) | u32(7)
}
peek: (v: []u8): u32 {
  limit: u32 = next() < len(v) ? next() | len(v)
  t: u32 = 0
  i: u32 = 0
  while i < limit {
    t = t + u32(v[i])
    i = i + u32(1)
  }
  t
}
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  i32_bits_u32(peek(view(&a)))
}
```

```text
emitted:  u32 limit = ( ( oak_next(  ) < ((u32)( v ).len) ) ) ? oak_next(  ) : ((u32)( v ).len) );
          while ( i < limit ) { t = oak_add_u32( t, ((u32)( ( v ).base[ i ] )) ); ...
n01  ASan    SUMMARY: AddressSanitizer: stack-buffer-overflow n01.c:553 in oak_peek   (snapshot and head)
n01  C lane  exit=248    native exit=133
```

### MS-10. `span_as` forges refined values (critical, CONFIRMED, reproduces at head, C and `--native`)

The field test of `view_as`/`span_as` compares base names
(`typechecker/typechecker.go:3160-3172`, `ft.Name == prim.Name`) and ignores
`ft.Refinement`.

```oak
BIG: u16 = 999
Slot: type = u16 where value < u16(4)
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
get: (i: Slot): u8 = TABLE[i]
Rec: type = struct { p: Slot, q: Slot }
main: (): i32 {
  recs: [1]Rec = [1]Rec{ Rec { p: Slot(1), q: Slot(2) } }
  true ? {
    sp: [*]Rec = span(&recs)
    s: [*]u16 = span_as[u16](sp)
    s[0] = BIG
  }
  i32(get(recs[0].p))
}
```

```text
r08  UBSan     r08.c:579:12: runtime error: index 999 out of bounds for type 'u8[4]'  (snapshot and head)
r08  C lane    exit=1      --native exit=1 at snapshot and head (no trap)
```

No fact is wrong here and no check was elided incorrectly: the type system lets a base
value into a refined field, and `20-types.md` §12 ("Nothing else produces a refined
value") is what every unchecked `TABLE[i]` rests on.

### MS-11. The zero value of a sum type can violate a refinement (critical, CONFIRMED, reproduces at head, C and `--native`)

`zeroOutsideRefinement` (`typechecker/refinements.go:300-336`) descends into primitives,
arrays and records. A sum type falls through to "fine". The zero value of a sum is its
first variant with a zero payload.

```oak
Pos: type = u32 where value >= u32(1) && value < u32(5)
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
get: (i: Pos): u8 = TABLE[i - u32(1)]
V: type = A: Pos | B: u32
main: (): i32 {
  v: V
  v ? | .A(p) => i32(get(p)) | .B(n) => 7
}
```

```text
emitted:  oak_V v = {0};  ...  return TABLE.v[ oak_sub_u32( i, ((u32)( 1 )) ) ];
r15  UBSan     r15.c:554:12: runtime error: index 4294967295 out of bounds for type 'u8[4]'   (snapshot and head)
r15  C lane    exit=1      --native exit=0 at snapshot and head (no trap)
```

Arrays, records and globals are refused correctly (`r11`–`r13`, `OAK-T0602`). The rule
for function values does cover sums (`x04`, `x05`, `OAK-T0801`); this one was not given
the same walk.

### MS-12. `view_as` over a padded record (high, CONFIRMED, reproduces at head)

`view_as[U]` multiplies the length by the scalar count and casts the base
(`codegen/codegen.go:3600-3610`). Nothing checks that the record's size is the count times
the scalar's size.

```oak
Row: type = struct(align: 16) { a: u8 }
sum: (v: []u8): u32 {
  t: u32 = 0
  i: u32 = 0
  while i < len(v) {
    t = t + u32(v[i])
    i = i + u32(1)
  }
  t
}
rowsum: (): u32 {
  rows: [3]Row = [3]Row{ Row { a: 1 }, Row { a: 2 }, Row { a: 4 } }
  flat: []u8 = view_as[u8](view(&rows))
  sum(flat)
}
view_as_reads_fields: theorem () { rowsum() == u32(7) }
main: (): i32 = i32_bits_u32(rowsum())
```

```text
$OAK_HEAD prove t2.oak            ->  decided   view_as_reads_fields: all 1 cases
compiled program                  ->  rowsum() = 1   (bytes 0..2 of the first row: the field and two padding bytes)
$OAK prove --witness t2.oak       ->  refuted   view_as_reads_fields: the compiled program disagrees with the interpreter
```

The three elements read stay inside the owner, so this is not out of bounds. It is a
wrong result on both lanes, a read of padding bytes (whose content after a record copy is
whatever the C compiler left), a theorem decided against the binary unless `--witness` is
passed, and a `span_as` writer over such a record updates padding instead of fields.

### MS-13. Generic instantiation by flat name (critical as a miscompile, narrow; CONFIRMED, reproduces at head)

An instantiation's identity is `name + "_" + join(args, "_")` (`typechecker/mono.go:31-36`),
the function cache is keyed by that string (`typechecker/genericfn.go:413-430`), and a
refined primitive contributes its base name (`typeAtom`, `mono.go:168-171`).

```oak
A: type = struct { x: u8 }
B_C: type = struct { y: u64 }
A_B: type = struct { p: u64, q: u64 }
C: type = struct { z: u8 }
both[T, U]: (n: u32): u32 = (size_of[T]() + size_of[U]()) * n
main: (): i32 {
  s1: u32 = both[A, B_C](u32(1))
  s2: u32 = both[A_B, C](u32(1))
  i32_bits_u32(s1 * u32(100) + s2)
}
```

```text
x08  exit=141 on $OAK and $OAK_HEAD      (s2 = 9; the specified value is 17, exit 149)
```

Consequences of the same cause:

- `x02`: `first[T, U]: (a: T, b: U): T = a` called at `(A, B_C)` and then `(A_B, C)` is
  rejected with `argument 1: expected A, got A_B`. The argument check is what keeps the
  collision from confusing layouts, so when type parameters appear in the signature the
  result is a false rejection, and when they appear only in the body it is a silent wrong
  instantiation.
- `r18`, `r21`, `r22`: `Box[Pos]`, `Box[Slot]` and `ident(Slot(1))` lose the refinement
  (`expected Slot, got u16`); valid programs are rejected.
- `r23`: a sum instantiated at a refinement panics the compiler, snapshot and head:

  ```oak
  Slot: type = u16 where value < u16(4)
  Opt[T]: type = Some: T | None
  unwrap: (p: Opt[Slot]): u16 = p ? | .Some(s) => u16(s) | .None => u16(0)
  main: (): i32 {
    w: Opt[Slot] = .Some(Slot(1))
    i32(unwrap(w))
  }
  ```

  ```text
  panic: runtime error: invalid memory address or nil pointer dereference
  github.com/SCKelemen/oak/codegen.(*CodeGenerator).emitMatchReturn  codegen/codegen.go:1375
  ```

I found no memory error through this route: every attempt to pass a value across the
collision was stopped by the argument or assignment check.

### MS-14. `--native` refuses valid programs (medium, CONFIRMED, reproduces at head)

Two causes, both a hard error with no fallback to the C lane:

- `b18.oak` (`s: []u8 = subslice(v, st, n)` with run-time `st`, `n`, then `s[0]`): the C
  lane traps as specified; `--native` fails with `error[OAK-0000]: native backend: the
  checker refuses the lowering of main: main:9: ldrb: the guard admits 4294967295 elements
  of 1 bytes, past the 1 bytes addressed by x21`.
- `f04.oak`, `y01`–`y03`: the validator's Oak-side term reads a global as it was before a
  call that writes it. For `f04` (`flip() ? | .Good(n) => i32_bits_u32(n + COUNTER * u32(10)) | ...`,
  where `flip` increments `COUNTER`) it reports `asm unit main disagrees with its Oak body
  ... asm yields 17, Oak yields 7`. 17 is correct (the C lane and the machine code agree).
  The build fails closed, which is the safe direction. SUSPECTED consequence: the same
  stale model would agree with machine code that cached the global across the call; I did
  not find such code. Confirming it needs a transform that keeps a global in a register
  across a call.

### MS-15. `--native` build time against local array size (medium, CONFIRMED, reproduces at head)

`i07.oak` with `big: [N]u8` in `main` (which the native lane then leaves to C: "a frame of
N bytes"):

```text
N = 65,536      1 s      (head: 1 s)
N = 262,144     8 s      (head: 14 s)
N = 1,048,576   193 s
N = 67,108,864  killed after 10 minutes (146 MB resident, one core busy)
C lane, N = 1,048,576: under 1 s
```

The machine's load average was above 100 during these runs, so the absolute numbers are
inflated; the growth (a factor of 8 and then 24 for each factor of 4) is not load. I did
not profile it.

### MS-16. No stack probes on Linux targets (medium, SUSPECTED)

`grep -rn 'stack-clash\|chkstk\|probe' toolchain codegen nativegen asm cbuild.go` finds
nothing. On darwin/arm64 Apple clang inserts `___chkstk_darwin` and a 64 MiB frame faults
at the guard (`i07`, exit 139). The same C compiled for `aarch64-linux-gnu` is
`sub sp, sp, #4095, lsl #12` four times and no probe, so a frame larger than the guard
gap can place `sp` in another mapping. Today the zero-fill of every value-less array
(`memset(sp, ...)` from the lowest address) usually faults first, which is luck, not a
rule: a frame with two large arrays zero-fills the upper one first. The native lane
declines large frames (65,632 bytes was declined; I did not find the threshold).
Confirming needs a Linux run of a two-array frame with a mapping placed below the stack.
`85-discipline.md` bounds recursion depth and says nothing about frame size.

### Interpreter note (no separate finding)

`oak prove` evaluates a use-after-return program (the `Pair` shape of
`borrowing-ownership` F2) to its "intended" value and decides the theorem
(`pv/t2.oak`, `decided dangling_view_reads_41`), and `--witness` agrees because the dead
frame still holds 41 at `-O1`. The interpreter has no way to notice a dangling view; the
borrow checker is the only guard, in the interpreter as in the binary. The interpreter
does alias views to their owners (`view_is_stable` is refuted, matching the binary).

### Outside my scope

- A conditional with a block arm in operand position (`m01`–`m06`: array literal element,
  record field, index, store index, variant payload, slice bound) passes every Oak phase
  and fails in the C compiler. PR #826 covers the reporting; see MS-7 for why the fix
  needs care.
- `oak prove` reports an out-of-range read as `open ... evaluation failed`, but an
  out-of-range store as `refuted ... the body traps ... at i=7` with a counterexample that
  is not the smallest (`pv/t1.oak`, `store_total`).

## 4. Freeze risks

1. **The fact catalogue in `50-borrowing.md` reads as language** ("is emitted without its
   bounds check", some twenty named rules). `STABILITY.md` has no row for that chapter or
   for refinement types (`grep -i 'extent\|elision\|refinement type'` finds nothing), so
   their status at the freeze is undefined, while §7's "never undefined behavior" sits in
   the frozen §1–§7 row. Seven of the rules are unsound as implemented, and a sound
   version accepts fewer proofs. Decision:
   is elision part of the contract? Recommendation: no. The contract is "out of range
   traps"; which checks are removed is an implementation property reported by `oak vet`.
   Move the catalogue to a non-normative note before the freeze.
2. **Refinements as index evidence.** `where value < K` over a signed base, the zero-value
   rule, `span_as`, and generic arguments each break "nothing else produces a refined
   value". Decision before the freeze: which bases and which predicates count as bounds
   evidence. Recommendation: an upper bound is index evidence only for an unsigned base or
   together with `value >= 0`; `view_as`/`span_as` refuse refined fields; a refinement is
   a distinct generic argument.
3. **`view_as` / `span_as` admission** must include `size_of[R] == K * size_of[U]`. Adding
   that after 1.0 rejects programs that compile today.
4. **Instantiation names are link names** (`sum_3`, `both_A_B_C`), visible in exported C
   and in headers. The flat join is ambiguous; changing it after 1.0 changes symbols.
   Recommendation: an unambiguous encoding (length-prefixed atoms) now.
5. **What a trap is.** Every check is `__builtin_trap()`: SIGTRAP and exit 133 on
   darwin/arm64, SIGILL on Linux, no message, no position. `assert` prints one. Decide
   whether 1.0 promises a status or a message for a bounds trap; adding a message later is
   compatible, changing the status is not.
6. **Stack exhaustion** has no stated meaning. Recommendation: state that it is a trap,
   and require probes (or a frame-size limit) on every tier-1 target.
7. **Evaluation order (§3d)** is normative and the C emitter violates it wherever it
   writes an operand twice. No syntax change, but the frozen promise is false today.

## 5. Gaps vs. a 1.0 user's expectations

| Gap | Add after 1.0? |
|---|---|
| No build mode that keeps every check and reports the ones the checker would have removed (a debug assertion per elided check). It would have caught MS-3 to MS-9 in CI | yes |
| `oak build --sanitize` (only `oak test --sanitize` exists); the working recipe needs `-fstrict-flex-arrays=3` | yes |
| A bounds trap carries no file and line | yes |
| `oak vet` counts discharged refinement constructions but does not list elided index checks | yes |
| Generic containers and functions over refinement types (`Opt[Slot]`, `Box[Pos]`, `ident(Slot(1))`) | yes for users; the name encoding (freeze risk 4) is not |
| `--native` falling back to C, per body, when its own checker refuses | yes |
| A statement of what stack overflow does | no: decide now |

Verification direction. The bounds story rests on Lean in one place:
`Oak.Extents` states each law and `Oak.ExtentsRefinement.indexUnder_sound` proves the
discharge, with the Go "kept line for line" by hand (`50-borrowing.md:1364-1376`). The spec
says the extraction of facts and the kills "remain transliterations". All seven elision
holes are in that unproven part. MS-5 is a hypothesis the Lean model cannot state (every
law is over `Nat`, `spec/lean/Oak/Extents.lean:32,109`), and MS-6 is a hypothesis the
model states and the Go drops. A native replacement needs:

1. Facts over typed values, not names: a fact names a binding identity and its type, so
   "signed", "wrapped", "another function's `ok`" and "the clone under a different guard"
   cannot be expressed incorrectly.
2. The extraction and the kill inside the proved object. One way is to state the analysis
   as a dataflow over a small core form (the one `borrowing-ownership` BO-19 asks for) and
   prove "every recorded proof holds in every execution reaching that node" once, in Oak.
3. Until then, a second, independent check on the C lane, as the native lane has. The
   natively lowered bodies kept their guards in all 19 probes whose proofs were unsound,
   because the validator compares machine code with the Oak body, in which the access
   traps; the C lane has nothing between the checker and the emitted subscript.

## 6. Debt and maintainability

- **Recognizers without types.** `factsFromConditionAs`, `declarationFacts` and
  `indexUnder` read syntax (`pathOf`, `constantIndex`, `offsetIndex`) and bind facts to
  identifier strings. Signedness, width, purity and scope are each a separate after-thought;
  one rule has them (`scaled2DeclarationBound`), thirteen do not.
- **Four hand-written AST walkers** with different node coverage and different defaults:
  `assignedNames`, `assignsAny`, `collectAssignments` return "nothing" for an unlisted
  node; `containsProgramCall` returns "yes". A new expression kind silently weakens three
  of them.
- **Position-keyed side tables** (eleven maps) beside two passes that clone syntax.
  `parser/defer.go:151-153` says the clone exists so "analyses that record facts per node
  never see one node in two places", but the analyses key by position, not node.
- **Program-wide mutable checker state**: `boolFacts`, `globalIndexNames` live for the
  whole program; `extentFacts` is scoped by push/pop marks.
- **Name lists instead of resolution**: `isProgramCall` names builtins by spelling and
  includes one that does not exist (`cap`).
- **Emission by string concatenation**, with the same Oak node written at several places
  in one C expression. A script over `codegen/*.go` finds 31 operand-and-function pairs,
  in 16 functions, where one operand is passed to an emitter more than once. Most are
  alternative branches. I read the ones on safe-code paths (index, store, lvalue path,
  slice, borrow construction, infix, match, byte pack, reinterpretation), which gave MS-1
  and MS-2; I did not read the FFI and atomic ones (`emitLibraryCall`, `emitForeignBorrow`,
  `emitArgvArgument`, `emitAtomicInvocation`). Nothing enforces "each operand is emitted
  once".
- **Tests assert shapes, not safety.** The `compiler/e2e_*bounds*`, `e2e_scaled2`,
  `e2e_recovery_bounds`, `e2e_inline_proof` tests check that `oak_index` is absent and
  that one out-of-range unproven access traps. No test runs a program whose proven access
  is out of range, and nothing builds the corpus with sanitizers. No fuzzer or generator
  targets `extents.go`.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| MS-W1 | Emit every operand once | MS-1, MS-2 | `f01`, `f02`, `f03`, `f08`, `f09` trap or return the interpreter's value; `y01`–`y03` return 20, 21, 21; `oak_store` is a function or takes a temporary; a codegen unit test fails if one AST node is emitted twice in a statement; rows added to `TestE2EEvaluationOrderIsLeftToRight` | M | P0 | |
| MS-W2 | Key proofs by node identity, or re-stamp clones | MS-3 | `d01`, `d02`, `r17` trap; cloned `defer` statements carry a distinct `SemanticContext`; a test asserts no two live nodes share a `tokenKey` after parsing | S | P0 | |
| MS-W3 | Global cursors: kill in every block form and in conditions, or withdraw the rule | MS-4 | `h03`–`h05`, `h07`–`h09`, `r16` trap; `cap` removed from `isProgramCall`, which consults the function table | S | P0 | decision 4 |
| MS-W4 | Type-aware facts | MS-5, MS-6 | a fact is created only for an unsigned binding, or with a proven `0 <=`; `lowerBoundsSurviving` requires bound plus increment to fit the binding's width; `g01`, `g02`, `g04`, `v01`, `k01`, `k03`–`k05` trap | M | P0 | |
| MS-W5 | One assignment walker, failing closed | MS-7 | `assignedNames`, `assignsAny`, `collectAssignments` replaced by one visitor that treats an unknown node as "assigns everything"; `m07` traps | S | P0 | |
| MS-W6 | Scope `Bool` facts | MS-8 | `boolFacts` saved and restored around arms and cleared per function; `n02`, `n04` trap | S | P0 | |
| MS-W7 | Purity in declaration rules | MS-9 | `conditionalMin` and every declaration rule require operands that are bindings, `len`, or literals; `n01` traps | S | P0 | |
| MS-W8 | Refinement integrity | MS-10, MS-11 | `r08` rejected (`span_as`/`view_as` refuse refined fields); `r15` rejected with `OAK-T0602` (sums walked as for `OAK-T0801`) | S | P0 | decision 2 |
| MS-W9 | `view_as` size condition | MS-12 | `c02` rejected, or the lowering strides by `size_of[R]`; `view_as_reads_fields` agrees under `--witness` | S | P0 | |
| MS-W10 | Unambiguous instantiation identity | MS-13 | `x08` exits 149; `x02`, `r21`, `r22`, `r23` compile and run; the cache key is the argument list, the link name is length-prefixed | M | P0 | freeze risk 4 |
| MS-W11 | Sanitizer differential gate | all | a CI job builds the e2e corpus, the standard library tests and these 132 probes from emitted C with `-fsanitize=address,undefined -fstrict-flex-arrays=3`, runs them, and compares each exit status with the interpreter; any sanitizer report fails the job | M | P0 | |
| MS-W12 | Checked-elision build mode | all | `oak build --check-elisions` emits `if (!(i < len)) oak_elision_failed(file, line)` before every proven access; MS-W11 runs in this mode too; a generator over the fact shapes of `50-borrowing.md` (guards, loops, defers, globals, Bool bindings, signed and narrow indices) runs for a fixed budget | M | P0 | |
| MS-W13 | Independent check on the C lane | section 5 | the C emitter elides a check only when the native seam checker's rule accepts the same proof; with it, `d01`, `h05`, `g01`, `k05`, `m07`, `n01`, `n04` trap before MS-W2 to MS-W7 land | M | P1 | |
| MS-W14 | `--native` falls back per body | MS-14 | `b18`, `f04`, `y01` build with `--native` and match the C lane; the validator threads a callee's global writes into the caller's term | M | P1 | |
| MS-W15 | Native build time | MS-15 | `i07` with a 64 MiB local builds with `--native` within twice the C-lane time | S | P1 | |
| MS-W16 | Stack probes | MS-16 | `-fstack-clash-protection` (or a frame limit with a diagnostic) on Linux targets; a test with two 256 MiB arrays in one frame faults at the guard on linux/arm64; the native lane's limit is documented | S | P1 | decision 6 |
| MS-W17 | Move the fact catalogue out of the normative spec | freeze risk 1 | `50-borrowing.md` states the trap guarantee only; the rules live in a note with their laws; STABILITY gains a row saying which checks are elided is not part of the contract | S | P0 | decision 1 |
| MS-W18 | State and prove the analysis, natively | section 5 | fact extraction and kills expressed over a core form; "a recorded proof holds on every path" stated in Oak's proof system with a plan | L | P1 | MS-W4, `borrowing-ownership` BO-19 |

## 8. Open questions for the maintainer

1. **Is bounds-check elision part of the language, or an optimization?** Recommended: an
   optimization. Freeze "out of range traps" and nothing about which checks disappear.
2. **May a refinement over a signed base serve as an index proof?** Recommended: only with
   a non-negative lower bound in the predicate; otherwise the access keeps its check.
3. **Should the C lane keep eliding at all until MS-W11 and MS-W12 exist?** Recommended:
   ship 1.0 with elision on the C lane limited to static extents, constant indices under a
   minimum length, and the plain `while i < len(v)` loop over an unsigned local, and turn
   the other rules on one at a time behind the gate. The native lane already re-checks.
4. **Keep the global-cursor rule?** Recommended: withdraw it until functions have effect
   summaries; it was added on 2026-09-21 and is unsound in three ways.
5. **Should `--native` fall back to C per body when its checker refuses?** Recommended:
   yes, with a note in the build output; `--verified` stays strict.
6. **What does stack exhaustion mean in 1.0?** Recommended: a trap, with probes required
   on tier-1 targets.
7. **Does 1.0 promise anything observable about a bounds trap** (status, message)?
   Recommended: a message with file and line on hosted targets; no promise about the
   signal.

## Appendix: probe index

All under `.../agents/redteam-memory-safety/p/`. R = rejected at compile time, T = trap
(133) on every lane run, UB = sanitizer report or silent out-of-range access, X = compiler
crash, M = wrong value.

| Ids | Subject | Class |
|---|---|---|
| `a00` | harness check | runs |
| `b01`–`b12` | dynamic indices, wrapped, 64-bit, signed | T |
| `b13`, `b14` | store with an effectful index (`b14` is inlined and correct; `b13` is `f01`) | UB / ok |
| `b15`–`b19` | slice and subslice edges | T (`b18`: native build refused, MS-14) |
| `f01`–`f03`, `f08`, `f09` | MS-1 | UB |
| `f04`–`f07` | scrutinee hoisting; double-evaluation controls | ok (`f04`: native refused, MS-14) |
| `y01`–`y03`, `pv/t3` | MS-2 | M |
| `d01`, `d02`, `r17` | MS-3 | UB |
| `h01`–`h09`, `r16` | MS-4 (`h06` is the control) | UB / T |
| `g01`–`g04`, `v01` | MS-5 (`g03`: unproven, T) | UB |
| `k01`–`k05` | MS-6 (`k02`: increment not last, T) | UB |
| `m01`–`m06` | block conditional in operand position | C compiler error |
| `m07` | MS-7 | UB |
| `n01` | MS-9 | UB |
| `n02`–`n04` | MS-8 (`n03`: unproven, T) | UB |
| `r01`–`r07`, `r09`–`r14`, `r19` | refinement laundering | R |
| `r08` | MS-10 | UB |
| `r15` | MS-11 | UB |
| `r18`, `r20`–`r23`, `x02`, `x08` | MS-13 | R (false) / X / M |
| `c01`–`c05`, `pv/t2` | `view_as` / `span_as` (`c02`: MS-12) | R / M |
| `u01`–`u07` | string borrows, UTF-8 | R / T |
| `i01`–`i07` (+ three sizes) | zero values, frames, recursion, globals, empty arrays | ok / R / T / crash at guard (MS-15, MS-16) |
| `x01`, `x03`–`x07`, `x09` | const generics, function values, literals | T / R |
| `nat1`–`nat10` | native differential | agree |
| `pv/t1` | interpreter on out-of-range access | reported |
