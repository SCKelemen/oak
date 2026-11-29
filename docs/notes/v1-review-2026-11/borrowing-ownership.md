# Borrow checker, ownership and resources: v1.0.0 readiness review

Reviewer `borrowing-ownership`. White-box review of `borrowchecker/`, `resourceflow/`,
`docs/spec/50-borrowing.md`, `112-protocols.md` §5/§5a and `92-ffi.md` §2.8, confirmed
with 91 probe programs.

Conventions used below:

- **Snapshot** = `specification` @ `6152059b` (`$OAK`, source at `$REPO`). Line numbers
  are snapshot line numbers unless prefixed `head:`.
- **Head** = `origin/specification` @ `40d236d3` (`$OAK_HEAD`), which contains
  `2c9142b8` (#831, "Fix frontend grammar, type checks, and borrow authority"), the only
  one of the three new commits that touches `borrowchecker/`. Head sources were read with
  `git show origin/specification:<path>`.
- Every finding says **reproduces at head** or **fixed at head (by 2c9142b8)**. "Fixed"
  means the reproduction is now rejected by `$OAK_HEAD`; I read the #831 diff to attribute it.
- Probe sources and logs:
  `probes/borrowing-ownership/p/`
  (`<id>.oak`, `<id>.c`, `<id>.run.log`, and `<id>.head.*` for head).
- The memory-error recipe, used for every sanitizer result (the driver's own flags are
  `-std=c99 -ffp-contract=off -Wno-parentheses-equality -O1`, `cbuild.go:96,140`):

  ```sh
  $OAK build --emit-c -o p.c p.oak            # or $OAK_HEAD
  clang -std=c99 -ffp-contract=off -Wno-parentheses-equality -g -O0 \
        -fsanitize=address,undefined -fno-omit-frame-pointer -o p p.c -lm
  ASAN_OPTIONS=detect_stack_use_after_return=1 ./p
  ```

## 1. Scope covered

Read in full: `docs/spec/50-borrowing.md` (1,405 lines); `borrowchecker/borrowchecker.go`,
`regions.go`, `multiple_regions.go`, `aggregate_storage.go`, `escape.go`,
`derived_region.go`, `string_views.go`, `global_effects.go`, `resource_flow.go`,
`diagnostics.go` (all non-test code, 4,233 lines); `92-ffi.md` §2.8; `112-protocols.md`
§5–§5a; `10-syntax.md` §2d/§2e; `parser/defer.go`; the pipeline order in
`compiler/compilation.go:440-640`; the #831 diff for `borrowchecker/` and the spec.
Skimmed: `resourceflow/flow.go` (API and `Join`), `typechecker/resource_flow.go:236-300`,
`borrowchecker/regions_test.go`, the test helper, STABILITY/STATUS rows, issue #107,
legacy `borrow_checker.md`.

Ran: 91 probes (60 storage-borrow, 20 resource/typestate, 11 ergonomics), each against
snapshot and, after the coordinator update, against head; C compiled with ASan+UBSan and
executed for every accepted soundness probe; one Lean extraction (`oak build --lean`).

Not covered: the interpreter and Wasm realizations; the native ARM64/RV64 lane (I only
confirmed by its comments that `nativegen/licm.go:44,213` does not assume span/view
non-aliasing); the body of the 5,177-line resource analysis in `typechecker/resource_*.go`
beyond parameter registration; `via unsafe`, callable contracts and borrowed resource
results (`OAK-B0115`–`B0119`) were not probed; multiple-region records (§8c increment 6),
alignment facts (§2a), extent facts and module/sealed-signature boundaries were not
probed; no Lean file was built or checked; no performance measurement.

## 2. What is solid

Only things I checked.

- **Resource consumption analysis** (`resourceflow` + `typechecker/resource_flow.go`).
  16 of 20 resource probes behaved correctly, including the hard ones: consumption in a
  loop (`r04`, "may have been consumed"), alias classes (`r03`), function values (`r06`),
  record fields (`r17`), ADT payload extraction (`r19`), array elements, generic identity,
  forged copies and conditionals all fail closed (`r07`, `r08`, `r09`, `r22`),
  `defer close(h)` plus explicit close (`r23`), callee-entry authority through a local
  alias (`r31`). It is flow-sensitive with clone/join and loop fixpoints, which is the
  design the storage borrow checker lacks.
- **Region decision procedures** (`derived_region.go`): small, pure, fail-closed on
  unknown regions, mirrored in Lean. Local span splitting works at head (`p27`).
- **Direct forms**: view/span exclusivity, reborrow suspension, owner writes
  (`p03`, `p14`, `p23`, `p56`, `e04`–`e06`, `e17`); returning a view of a local through
  the direct, slice, subslice and guard-clause `return` forms is rejected (`p09`, unit
  tests); region calls through generic inference, explicit instantiation and uniform call
  syntax are tracked (`p14`, `p39`, `p38`); `defer` in a region function works (`p25`).
- **Supporting invariants**: shadowing is rejected (`p19`, `OAK-T1003`), which the
  name-keyed checker depends on; match payload bindings are by-value copies in C
  (`p04b.c:610`, `oak_Frame f = a.payload.Good;`), so overwriting a variant cannot dangle
  a binding; region ADT bindings cannot be reassigned (`OAK-B0109`); global borrows are
  refused (`p18b`, `OAK-T0501`); negative indices are refused by the type checker (`p43`).
- **#831 at head** closes the largest family I found at the snapshot (F4, F10) with a
  fail-closed rule for view/span declarations and arguments (`completeDirectBorrow`,
  head `borrowchecker.go:717`).

## 3. Findings

Summary table; details and reproductions follow.

| # | Claim | Severity | Status | Head |
|---|---|---|---|---|
| F1 | Returned-borrow provenance resolves match payload binders through a flat, last-wins name map: a view of a callee local is returned | critical | CONFIRMED | reproduces |
| F2 | A region call with several source borrows records all but the first under `name#N`, which the provenance check never reads: use-after-return | critical | CONFIRMED | reproduces |
| F3 | A call through a function-typed parameter is traced by the elision rule even when the function passed declares a different region: use-after-return | critical | CONFIRMED | reproduces |
| F4 | A view or span of a block-local owner escapes through a conditional arm into an outer binding: use-after-scope read and write, heap use-after-free | critical | CONFIRMED | fixed (2c9142b8) |
| F5 | Borrows carried by a match scrutinee that is a call, including every `try`, are untracked: the owner is written while the view lives; C and the Lean extraction disagree | critical | CONFIRMED | reproduces |
| F6 | `Buffer` consumption is checked in one pass: double free and heap use-after-free through a loop; disown in both arms is refused | high | CONFIRMED | reproduces |
| F7 | A resource parameter of a function with no `via` line may be consumed by the callee while the caller keeps it live: double close, double typestate transition, bypass of `borrowed` | critical | CONFIRMED | reproduces |
| F8 | A `borrowed` resource parameter can be retained in a global: use after close | high | CONFIRMED | reproduces |
| F9 | Terminal-state obligations (`OAK-B0120`) have no source spelling; leaks are undetectable and drop is unspecified | high | CONFIRMED | reproduces |
| F10 | Aliasing holes: view and span of one owner through a conditional or a nested region call; stores through nested places; global record owners | high | CONFIRMED | fixed (2c9142b8) |
| F11 | Borrow-carrying temporaries used directly as index, field or match operands are unchecked; only invalid C stops them | medium | CONFIRMED (checker), SUSPECTED (exploit) | reproduces |
| F12 | `oak vet` and `oak build` check different programs because helper inlining runs before the borrow checker | medium | CONFIRMED at snapshot, SUSPECTED at head | see text |
| F13 | The borrow-checker unit harness ignores type errors and skips the pipeline; several tests are vacuous; fixtures are dead; no fuzzing | medium | CONFIRMED | reproduces |
| F14 | #831 trades the F4 holes for new false positives on idiomatic code | medium | CONFIRMED | head only |
| F15 | No way to obtain a read-only view from a span parameter | high (API shape) | CONFIRMED | reproduces |
| F16 | Borrow diagnostics leak internal names, pointer addresses and inlining artifacts; 23 sites share `OAK-B0000` | medium | CONFIRMED | reproduces |
| F17 | Spec and tracker drift: §8c elision rule, §12, STABILITY, issue #107, legacy doc | low | CONFIRMED | reproduces |
| F18 | Borrow builtins are dispatched by identifier spelling; a user function of the same name is accepted and silently unreachable | low | CONFIRMED | reproduces |

### F1. Payload-binder name collision in static provenance (critical, CONFIRMED, reproduces at head)

`collectStatics` builds one function-wide map from payload binder name to scrutinee,
with no duplicate detection (`regions.go:470`, last match wins), and `staticValue`
consults it before anything else (`regions.go:514`). `provenanceOwners` runs at the end
of the function body, after every arm's borrows have dropped, so a binder is always
resolved through that map. Two matches that reuse a binder name, or a local that shares
a name with a binder elsewhere in the function, are traced to the wrong value.

```oak
Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
FrameError: type = | Short | Bad
Res[T, E]: type = Good: T | Fail: E
parse[R]: (src: View[u8, R]): Res[Frame[R], FrameError] = len(src) < u32(2) ? { .Fail(.Short) } | { .Good(Frame { kind: u32(src[0]), payload: subslice(src, u32(1), len(src) - u32(1)) }) }

leak: (buf: []u8, flag: Bool): []u8 {
  local: [4]u8 = [4]u8{ 41, 42, 43, 44 }
  a: Res[Frame, FrameError] = parse(view(&local))
  b: Res[Frame, FrameError] = parse(buf)
  flag ? { a ? | .Good(f) => f.payload | .Fail(e) => buf } | { b ? | .Good(f) => f.payload | .Fail(e) => buf }
}

main: (): i32 {
  data: [4]u8 = [4]u8{ 10, 20, 30, 40 }
  r: []u8 = leak(view(&data), true)
  i32(r[0])
}
```

```text
$OAK build --emit-c -o p04b.c p04b.oak        -> Built (also "no recorded assumptions" from $OAK_HEAD vet)
SUMMARY: AddressSanitizer: stack-use-after-return p04b.c:335 in oak_view_index_u8        (snapshot)
SUMMARY: AddressSanitizer: stack-use-after-return p04b.head.c:335 in oak_view_index_u8   (head)
```

Variant `p36.oak` (a local `t: []u8 = view(&local)` returned from one arm while an
unrelated match binds `.Good(t)` over a parameter): same sanitizer report on both
compilers. Why it matters: `Result[Frame[R], E]` plus a match is exactly the decoder
shape §8c increment 4 was built for, and `f`, `e`, `v` are the binder names everyone uses.

### F2. `name#N` reborrows are invisible to the provenance check (critical, CONFIRMED, reproduces at head)

When the region argument denotes several borrows, `bindRegionCall` binds the result once
per source and names the extras `name#1`, `name#2` (`regions.go:865`, head `regions.go:942`).
`provenanceOwners` looks up `activeBorrows[name]` only (`regions.go:561`) and returns
the first source's owner. Sources are sorted by path, so the author chooses which one is
seen.

```oak
Pair[R]: type = struct { a: View[u8, R], b: View[u8, R] }
second[R]: (p: Pair[R]): View[u8, R] = p.b
evil: (buf: []u8): []u8 {
  local: [4]u8 = [4]u8{ 41, 42, 43, 44 }
  p: Pair = Pair { a: buf, b: view(&local) }
  r: []u8 = second(p)
  r
}
main: (): i32 {
  data: [4]u8 = [4]u8{ 10, 20, 30, 40 }
  r: []u8 = evil(view(&data))
  i32(r[0])
}
```

```text
SUMMARY: AddressSanitizer: stack-use-after-return p37.c:335 in oak_view_index_u8        (snapshot)
SUMMARY: AddressSanitizer: stack-use-after-return p37.head.c:335 in oak_view_index_u8   (head)
```

### F3. Elision applied to function-typed parameters (critical, CONFIRMED, reproduces at head)

Regions are erased from function types (§8c "Signatures"). `regionSignatureFor`
(`regions.go:73-88`) nevertheless derives an elided region for any `FunctionType` it
finds by name, and function-typed parameters are in that environment
(`borrowchecker.go:324`, `funcEnv.SetType`). A function whose declared region is not the
elision candidate of its erased type can be passed as such a value. `run` below borrows
its span parameter; its erased type `([*]Ring, []u8) -> []u8` elides to the view
parameter.

```oak
Ring: type = struct { slots: [4]u8, n: u32 }
run[R]: (s: Span[Ring, R], v: []u8): View[u8, R] = view(&s[0].slots)
launder: (v: []u8, g: ([*]Ring, []u8) -> []u8): []u8 {
  local: [1]Ring = [1]Ring{ Ring { slots: [4]u8{ 41, 42, 43, 44 }, n: 0 } }
  g(span(&local), v)
}
main: (): i32 {
  data: [4]u8 = [4]u8{ 10, 20, 30, 40 }
  r: []u8 = launder(view(&data), run)
  i32(r[0])
}
```

```text
SUMMARY: AddressSanitizer: stack-use-after-scope p05b.c:335 in oak_view_index_u8        (snapshot)
SUMMARY: AddressSanitizer: stack-use-after-scope p05b.head.c:335 in oak_view_index_u8   (head)
```

The same mismatch exists for a record region parameter beside a view parameter
(`peek[R]: (hdr: []u8, c: Cursor[R]): View[u8, R]`); I did not build that variant. The
spec already says "indirect region-polymorphic callable values are outside that
coverage" (`50-borrowing.md:542-543`); the implementation admits them instead of
refusing them. This is a freeze item: either function types carry regions or they do not.

### F4. Conditional-arm escape (critical, CONFIRMED at snapshot, fixed at head by 2c9142b8)

At the snapshot `checkExpression` does not carry the binding target into match arms or a
block's result (`borrowchecker.go:736-758`, `786-792`), and nothing requires a view or
span binding to be tracked (the rule exists for strings only, `borrowchecker.go:628-635`).

```oak
fill: (flag: Bool): i32 {
  s: [*]u8 = flag ? {
    a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
    span(&a)
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    span(&b)
  }
  s[0] = 77
  i32(s[0])
}
main: (): i32 { fill(true) }
```

```text
snapshot: SUMMARY: AddressSanitizer: stack-use-after-scope p10.c:484 in oak_span_store_u8   (WRITE of size 1)
head:     error[OAK-B0109]: 2:3: cannot establish the backing owner of this view or span
```

Same family at the snapshot, all rejected at head: `p02` and `p08` (read through a
dangling view, the second through a region call), `p17` (heap use-after-free: a view
chosen by a conditional, then `c.disown`), `p20` (the untracked binding is returned and
its inner name is resolved against a later function-level binding of the same name).
Listed because the snapshot is what the review was asked to assess, and because the fix
has no end-to-end regression test for these shapes yet (see BO-7).

### F5. Untracked payload borrows from a call scrutinee and from `try` (critical, CONFIRMED, reproduces at head)

A payload binder reborrows the scrutinee only when the scrutinee is a field path
(`borrowchecker.go:738-752`, `scrutinee != ""`). When it is a call, the argument
temporaries are released as soon as the call has been checked
(`borrowchecker.go:1134-1142`) and the binder holds a view nobody tracks. `try` lowers to
exactly this match (`10-syntax.md` §2d), so the idiomatic decoder call is affected.

```oak
import(std)
Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
FrameError: type = | Short | Bad
parse[R]: (src: View[u8, R]): Result[Frame[R], FrameError] = len(src) < u32(2) ? { .Err(.Short) } | { .Ok(Frame { kind: u32(src[0]), payload: subslice(src, u32(1), len(src) - u32(1)) }) }
delta: (): Result[u32, FrameError] {
  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  f: Frame = try parse(view(&data))
  before: u8 = f.payload[0]
  data[1] = 99
  .Ok(u32(f.payload[0]) - u32(before))
}
main: (): i32 {
  delta() ? | .Ok(n) => i32_bits_u32(n) | .Err(e) => 0
}
```

```text
p41b: accepted by $OAK and $OAK_HEAD; run exit=97 on both (the "read-only" view changed under the reader)
p35 (explicit match on parse(view(&data)), then span(&data) inside the arm): exit=97 on both
```

This is not a memory error on a stack owner, but it is a proof-soundness error. The Lean
extraction of `p35.oak` (`$OAK_HEAD build --lean p35.lean lean35/main.oak`) models the
view as a copied array:

```lean
| (.Good f) => (do
  let before : UInt8 := (f.payload.getD 0 (0 : UInt8))
  let s : Array UInt8 := data
  let s := s.setIfInBounds 1 (99 : UInt8)
  let data := s
  pure ((((f.payload.getD 0 (0 : UInt8)).toUInt32.toInt32) - (before.toUInt32.toInt32)), data))
```

Read by hand, that definition returns 0; the binary returns 97. I did not execute the
Lean (the Lake workspace is not built here), so the 0 is from reading the term. Any
theorem about the extraction of such a program is false of the program. With a `Buffer`
owner the same shape is a heap use-after-free (not built separately; `p17` is the
snapshot analogue).

### F6. `Buffer` custody is single-pass (high, CONFIRMED, reproduces at head)

`consumedOwners` is a name set updated in program order
(`borrowchecker.go:1067`, `1286`; head `1127`, `1405`). `checkWhileStatement` visits the
body once (`borrowchecker.go:455-461`) and `checkIfStatement` visits the arms in sequence
against one state (`463-479`). `92-ffi.md` §2.8.2 promises `OAK-B0111` for "a second
`disown`".

```oak
malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")
main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  r: i32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      true ? {
        s: [*]u8 = span(&b)
        s[0] = 1
        r = r + i32(s[0])
      }
      free(c.disown(b))
      i = i + u32(1)
    }
  }
  r
}
```

```text
p51: SUMMARY: AddressSanitizer: heap-use-after-free p51.c:488 in oak_span_store_u8 (WRITE)   snapshot and head
p15 (the loop body is only free(c.disown(b))): SUMMARY: AddressSanitizer: double-free p15.c:515 in oak_main   snapshot and head
p16 (flag ? { free(c.disown(b)) } | { free(c.disown(b)) }): rejected with OAK-B0111 on both, a false positive
```

Rated high rather than critical because `c.own` requires `unsafe`; it is still a rule the
spec states and the checker does not enforce, and "unsafe does not disable unrelated
checks" (§10). The resource analysis handles the same loop correctly (`r04`), so the fix
is to stop keeping custody in the borrow walker.

### F7. Unmarked resource parameters launder custody (critical, CONFIRMED, reproduces at head)

A resource-typed parameter of a function that appears on no `via` line is registered as a
live class with no entry mode (`typechecker/resource_flow.go:283-292`), so the body may
consume it; the caller treats the call as an ordinary use. A test pins the callee half:
`compiler/resource_callee_authority_test.go:165-176` ("its parameters enter with full
authority"). The spec defers the question twice ("until a migration rule is chosen",
`50-borrowing.md:725-726`; "Unmarked resource parameters retain their ordinary
semantics", `659-660`).

```oak
Handle: type = struct { fd: u32 }
CLOSED: u32 = 0
Lifecycle: protocol = {
  resource Handle
  initial Open
  mk: Open -> Open via open(): fresh
  look: Open -> Open via inspect(borrowed h)
  shut: Open -> Closed via close(consumed h)
}
open: (): Handle = Handle { fd: 3 }
inspect: (h: Handle): u32 = h.fd
close: (h: Handle): () { CLOSED = CLOSED + u32(1) }

helper: (h: Handle): () { close(h) }
main: (): i32 {
  h: Handle = open()
  helper(h)
  close(h)
  i32_bits_u32(CLOSED)
}
```

```text
r15: accepted by $OAK and $OAK_HEAD ("no recorded assumptions" from vet); run exit=2 (closed twice)
```

Two consequences, both accepted on both compilers:

- `r32`: `inspect` is declared `borrowed h` and calls an unmarked `helper(h)` that
  closes it; exit=2. A `borrowed` contract is not a guarantee.
- `r29`: typestate. One `Segment[Fresh]` is published twice (exit=2 on both
  compilers). `112-protocols.md` §5a rule 3 ("the old-state handle is dead") and
  `Oak.Typestate.run_legal` do not hold for programs that contain any helper.

  ```oak
  Segment[S]: type = struct { id: u32, generation: u32 }
  PUBLISHED: u32 = 0
  Custody: protocol = {
    resource Segment
    initial Fresh
    publish: Fresh -> Published via publish(consumed s)
    evict: Published -> Evicted via evict(consumed s)
  }
  publish: (s: Segment[Fresh]): Segment[Published] {
    PUBLISHED = PUBLISHED + u32(1)
    Segment { id: s.id, generation: s.generation + u32(1) }
  }
  evict: (s: Segment[Published]): Segment[Evicted] = Segment { id: s.id, generation: s.generation + u32(1) }
  sneak: (s: Segment[Fresh]): u32 {
    p: Segment[Published] = publish(s)
    p.generation
  }
  main: (): i32 {
    s: Segment[Fresh] = Segment { id: 1, generation: 0 }
    n: u32 = sneak(s)
    p: Segment[Published] = publish(s)
    i32_bits_u32(PUBLISHED)
  }
  ```

Why it matters for 1.0: the default cannot be changed compatibly after the freeze, in
either direction.

### F8. A `borrowed` parameter can be retained in a global (high, CONFIRMED, reproduces at head)

The no-retention rule lists returning and record/array literals (`50-borrowing.md:720-724`);
assignment to a top-level binding is neither listed nor checked.

```oak
// prelude as F7, plus:  keep: Open -> Open via stash(borrowed h)
//                       inspect: (h: Handle): u32 = h.fd + CLOSED
STASH: Handle = Handle { fd: 0 }
stash: (h: Handle): () { STASH = h }
main: (): i32 {
  h: Handle = open()
  stash(h)
  close(h)
  i32_bits_u32(inspect(STASH))
}
```

```text
r33: accepted by both; run exit=4 (fd 3 read after one close). Full file: p/r33.oak
```

Consuming through the global does fail closed (`r30`, `OAK-B0112`), so this is use after
close, not double close.

### F9. Terminal states cannot be declared; drop is unspecified (high, CONFIRMED, reproduces at head)

`112-protocols.md:910-917` says "source spelling pending". `Terminal` is read in
`typechecker/resource_resolution.go:327-339` and set only by Go-struct injection in
`compiler/resource_terminal_obligations_test.go`; `grep -i terminal parser/*.go
compiler/protocols.go` finds nothing at snapshot or head. So `OAK-B0120` is unreachable
from source, a resource that is opened and never closed is accepted (`r26`), and
`50-borrowing.md:957-958` leaves "what dropping does (destructors)" unspecified. A
buffer that is never disowned is "a leak, not unsoundness" (`92-ffi.md:716-718`). Why it
matters: adding terminal states to a standard-library protocol after 1.0 turns accepted
user programs into errors.

### F10. Aliasing holes at the snapshot (high, CONFIRMED, fixed at head by 2c9142b8)

| Probe | Shape | Snapshot | Head |
|---|---|---|---|
| `p03b`, `p45` | view or span chosen by a conditional, then a span or a write on the same owner | accepted, exit 9 | `OAK-B0105` / `OAK-B0102` |
| `p06` | `both(frame(view(&data), 0), span(&data))`: the inner call's temporary ends before the outer call | accepted, exit 109 | `OAK-B0105` |
| `p12`, `p12b` | `rec.arr[0] = 9` and `grid[0][1] = 9` while a view of the owner lives: a nested store is checked as a read (`borrowchecker.go:520-524`) | accepted, exit 8 / 9 | `OAK-B0103` |
| `p42b` | a callee writes an array field of a global record while the caller holds a view: global owners are arrays only (`global_effects.go:22`) | accepted, exit 8 | `OAK-B0103` |

Each is a "read-only view observes a write" violation of §3, and each breaks the
extraction in the way F5 does.

### F11. Borrow-carrying temporaries in operand position (medium; checker acceptance CONFIRMED, exploit SUSPECTED; reproduces at head)

Head's fail-closed rule covers declarations and call arguments. A view, span, or record
or ADT carrying one, produced by a conditional with block arms and consumed directly by
an index, a field access, a store target or a match is still unchecked: `p31`
(`(flag ? { a: ...; view(&a) } | { ... })[0]`), `p32` (the same as a store target), `p33`
(as a match scrutinee), `p34` (`.data[0]` on a temporary record). Both compilers accept
all four and emit C that does not compile (`OAK_UNSUPPORTED_INDEX_TARGET`,
`OAK_UNSUPPORTED_STORE_TARGET`, and for `p33` statements inside a parenthesized
expression). The native lane declines the bodies. So nothing dangles today, but the only
barrier is a backend gap; the day the backend lowers these forms they are F4 again.
Confirming an exploit needs a backend that lowers an indexed conditional.

### F12. `oak vet` and `oak build` disagree (medium; CONFIRMED at snapshot, SUSPECTED at head)

`optimizeBeforeSpecialization` inlines small private helpers at the source level before
type and borrow checking when code is emitted (`compiler/compilation.go:522-528`).
At the snapshot `p42.oak` (a 3-line helper writes a global record field while the caller
holds a view) is accepted by `$OAK vet` ("no recorded assumptions") and rejected by
`$OAK build` with `error[OAK-B0103]: inline:poke:1:6:3: ...`, because only the inlined
copy exposes the write. At head both reject, since the underlying hole is fixed, but the
mechanism remains: the borrow checker's verdict can depend on an optimization setting,
and build-mode diagnostics are duplicated with `inline:<fn>:...` positions (`p18`).
Confirming a head divergence needs a program whose verdict changes when a helper's
argument temporaries become inline code.

### F13. Tests: vacuous harness, dead fixtures, no fuzzing (medium, CONFIRMED)

- `borrowchecker/test_helper_test.go:14-30` parses, calls `tc.CheckProgram`, discards
  its diagnostics, and runs the borrow checker. It does not load the standard library,
  lower `try`/`return`/`defer`, specialize generics or inline. Tests therefore pass on
  programs the pipeline rejects: `TestExplicitRegionViewFromSpan`
  (`regions_test.go`, `narrow[R]: (a: Span[u8, R]): View[u8, R] = subslice(a, 0, 1)`) is
  a type error in the real compiler (`p05`: `OAK-T1101 expected return type []u8, got [*]u8`).
- `borrowchecker/testdata/borrow_negative.oak` and `borrow_positive.oak` (282 lines) are
  referenced by no Go file. `testdata/legacy/*.go.txt` (682 lines) are disabled tests.
- `borrowchecker.ResourceFlow` (`resource_flow.go`, 211 lines, 8 tests) has no
  production caller; Buffer custody does not use it.
- No fuzz or property test exists in `borrowchecker/`, `resourceflow/` or
  `typechecker/` for borrow rules (`grep -l "func Fuzz"` is empty).
- Rules in `50-borrowing.md` / `92-ffi.md` with no test I could find: a second `disown`
  reached through a loop or a join (§2.8.2); provenance with repeated payload binder
  names, with several region sources, and through function values (§8c); `try` over a
  region ADT followed by an owner write (§2d + §8c); a borrow returned from inside a
  loop (§2e + §8c); function literals in a borrow scope (§12, last sentence); `defer`
  with a borrow argument (§4b + §3); the string-binding rule's message (§12). At the
  snapshot there is no test file for `global_effects.go` (head adds one, 55 lines).
- Codes with thin coverage: `OAK-B0101` (one reference), `OAK-B0102` (two), `OAK-B0108`
  (no end-to-end test); `OAK-B0120` appears only in the diagnostic inventory.

### F14. #831 introduces false positives (medium, CONFIRMED, head only)

- `p40`: `payload: []u8 = r ? | .Good(f) => f.payload | .Fail(e) => buf` with `r` a
  tracked region ADT: accepted at the snapshot, `OAK-B0109 cannot establish the backing
  owner of this view or span` at head (`conditionalBorrowSources` refuses every variant
  pattern, head `regions.go:843-863`).
- `p46`: a conditional arm with two statements that only computes an index before
  `subslice(buf, n, 1)`: accepted at the snapshot, `OAK-B0109` at head ("only an
  expression-only block can forward a source").

Both are sound to accept. They are compatible to relax later, but they show the fix was
made by narrowing rather than by tracking.

### F15. No read-only view of a span (high for API shape, CONFIRMED, reproduces at head)

Inside `g: (s: [*]u8)`, none of `sum(s)`, `sum(s[0:2])` and `v: []u8 = s` type-checks
(`e02`, `e21`, `e21b`: `OAK-T1101 expected []u8, got [*]u8`). The only span-to-view path
is `view(&s[i].field)` for record elements (§8c increment 5). A function that receives
writable access cannot call any read-only helper on that data. Adding a coercion later
is compatible for user code, but the standard library's v1 signatures will have been
chosen around the gap.

### F16. Diagnostics (medium, CONFIRMED, reproduces at head)

Sample of twelve, with a newcomer's-eye verdict:

| Code | Message as printed | Fixable from the message? |
|---|---|---|
| `B0103` | `owner "data" cannot be written while read-only views are active` + secondary `read-only view "v" observes this owner` + help | Yes, but "finish using the views" does not say a view lives to the end of its block (`e01`) |
| `B0102` | `owner "data" cannot be used while writable access is active` for `len(data)` (`e06`) | Partly; nothing says the borrow is lexical or that `len(s)` is the workaround |
| `B0104`, `B0105`, `B0106` | view/span conflicts with the other binding named and its region (`e04`, `p03b`, `e17`) | Yes |
| `B0107` | `writable span "s" is suspended by reborrow "a"` for a second `span(&s[1].y)` (`e03`) | Misleading: the user is creating a sibling, not using `s` |
| `B0108` | `writable reborrow "hi" may overlap live reborrow "lo"`, `requested region: an unknown region` for `subslice(s, 2, 2)` on a parameter (`p29`) | No: the literals are disjoint; the message does not say a parameter's region is never known |
| `B0101` | `4:24: borrowed values require a new binding and cannot be assigned into an existing binding` for `return subslice(buf, i, 1)` in a loop (`p07`) | No: the user wrote no assignment; it is the `return__value` cell of `10-syntax.md` §2e |
| `B0113` | `function "find" returns a borrow whose source the checker cannot trace` (snapshot) / `the result borrows a temporary` (head), same program | No |
| `B0109` | `function "ident" returns a value containing a borrow` with help "region-indexed signatures ... are a planned extension" (`p22`) | Stale help: they are implemented; the real cause is that `string` has no elision |
| `B0109` (head) | `cannot establish the backing owner of this view or span` (`p40`, `p46`) | No: it does not name the arm or say what shape is accepted |
| `B0000` | `view() argument (&arr) must be &owner of an owned array, ...` (`p24`, `e20`) | Partly; generic code |
| `B0111` | `resource "h" cannot be used because its authority may have been consumed` + consume site (`r04`) | Yes; the best in the set |
| `B0112` | `resource argument 1 to "close" requires consuming authority, but its resource provenance is not traceable` (`r07`–`r09`) | Partly; no hint about which constructions are traceable |

Defects independent of wording:

- Internal names reach the user, one with a Go pointer value that changes run to run:
  `writable span "$argument:1:0x7efb7a818270" cannot be created ...` (`p28`, `p26`;
  `borrowchecker.go:1156,1163` format `%p`), and at head `read-only view "$choice:v#0"`.
- 18 `addError` calls and 5 direct uses (`borrowchecker.go:1037`, `1060`, `1279`,
  `1455`, `1488`) give 23 messages the code `OAK-B0000` (`borrowchecker.go:136-138`),
  with no source position for the `addError` ones.
- Build-mode duplicates with synthetic positions: `error[OAK-B0103]: inline:poke:1:3:16`
  beside the real one (`p18`).
- `describeOwner` calls a global `local owner "TABLE"` (`regions.go:358`).

### F17. Spec and tracker drift (low, CONFIRMED)

- §8c says elision counts "a view, span, or record carrying a region" as a candidate
  (`50-borrowing.md:333-335`); `regionCandidate` counts direct views and spans only
  (`regions.go:45-48`).
- §12 still says "no callee returns a view (`OAK-B0109`)" (`50-borrowing.md:1100`).
- STABILITY marks §1–§7 **frozen** (`STABILITY.md:30`) while #831 added two normative
  paragraphs to §2 and changed call-site semantics; the §8c row says "first increment
  landed 2026-09-10" though six are implemented.
- Issue #107 is open; its proposal is §8c as implemented.
- `borrow_checker.md` (legacy) describes Python-style negative indices and calls
  returned views future work; `extractConstantInt`'s negative branch
  (`borrowchecker.go:810-817`) is unreachable (`p43`).
- `checkTypeExpression` is an empty stub (`borrowchecker.go:696-700`);
  `parseTypeFromAST` carries a branch its own comment calls dead (`434-435`).

### F18. Builtin names are captured by spelling (low, CONFIRMED, reproduces at head)

`subslice[R]: (a: []u8, b: View[u8, R], n: u32): View[u8, R] = b` is accepted as a
declaration, and every call `subslice(buf, w, u32(0))` is then checked as the builtin
(`p57`: `subslice bounds must be integers, got []u8`; `p58` likewise for `view_as`). No
diagnostic says the name is reserved. This is not a soundness hole today, since the
builtin is what gets called, but the borrow checker identifies `view`, `span`,
`subslice`, `view_as`, `span_as`, `str_bytes`, `str_from_utf8` and `len` by identifier
text (`borrowchecker.go:1112-1123`, `1298-1312`; `regions.go:654-675`), so adding a
builtin after 1.0 silently captures user functions of that name.

### Outside my scope

- The C backend emits uncompilable C for programs every earlier phase accepts:
  `first[R]: (src: View[u8, R]): Option[View[u8, R]]` with a user-declared `Option`
  yields `void oak_first(...)` and `OAK_UNRESOLVED_VARIANT` (`p04.c:498-511`); a
  conditional with block arms used as a match scrutinee yields statements inside a
  parenthesized expression (`p33.head.c:605`). PR #826 covers the reporting; these are
  lowering gaps.
- `v: []u8 = { ...; view(&local) }` is a parse error (`p01`: the brace is read as a
  record literal), so a block is not usable as an initializer.

## 4. Freeze risks

1. **"Lexical v1 lifetimes ... call-local exclusivity: frozen"** (`STABILITY.md:30`).
   Freezing lexical lifetimes as a *lower bound on what is accepted* is right, and §4
   explicitly leaves room for liveness-based shortening ("an acceptance optimization
   over the same ownership rules"). What must not be frozen is the current accepted set:
   five of the findings above are fixed only by rejecting programs that compile today,
   and #831 has already done that once. Decision: state in STABILITY that 1.x may accept
   more programs and that a program whose acceptance was a soundness bug is not covered
   by the promise. Recommendation: demote the row to stabilizing until BO-1 to BO-5 land.
2. **Function types and regions** (F3). Whether a function type carries its region
   contract is part of type identity. Recommendation for 1.0: a function value whose
   declared region differs from the elision of its erased type is not a value (a type
   error at the conversion), and a call through a function value is traced only when the
   erased type has an elision candidate. Carrying regions in function types can then be
   added compatibly.
3. **Default mode of an unmarked resource parameter** (F7). Recommendation: `borrowed`.
   A callee that consumes must be on a `via` line. That is the only default under which
   typestate means what §5a says.
4. **Terminal states and drop** (F9). Decide before the standard library's protocols are
   frozen whether they declare terminal states; adding the obligation later breaks
   leaking callers. Recommendation: add the `terminal` spelling now, declare it on every
   standard-library resource, and state that 1.0 has no implicit drop.
5. **Span to view** (F15). Decide the spelling before the library cut. Recommendation:
   an explicit read-only reborrow (`view(s)` on a span binding, suspending `s` while the
   view lives, the rule of §7), not an implicit coercion.
6. **Diagnostic codes** are part of `oak.mod` (`admit OAK-B0110`). `OAK-B0000` covering
   23 messages and `OAK-B0109` covering several unrelated causes (a returned borrow, an
   aggregate store, a function literal, an untracked string, and at head an untracked
   view) are painful to keep.
   Recommendation: assign codes before the freeze.
7. **Builtin names** (F18): reserve them with a diagnostic, and reserve a prefix for
   future ones.
8. **`Buffer` custody transitions return `void` and cannot fail** (`92-ffi.md:817-821`,
   acknowledged there). Changing the transition signature after 1.0 breaks every extern
   binding. Recommendation: keep `Buffer[T, S]` at stabilizing for 1.0.
9. **The name-keyed design leans on no-shadowing** (`p19`). If shadowing is ever
   relaxed, every map in `borrowchecker.go:69-111` becomes wrong. Not a decision to make
   now; a constraint to record next to the no-shadowing rule.

## 5. Gaps vs. a 1.0 user's expectations

Ownership model as it stands (question 4): owned aggregates are copied, never moved
(§9); there is no affine use of ordinary values and no destructor; `defer` exists and is
a parser reordering (`parser/defer.go`); consumption exists for protocol resources (flow
analysis) and for `Buffer` (name set, F6); arenas hand out offsets over a caller's
`Buffer` (`92-ffi.md` §2.8.4); release is always an explicit call. Typestate handles
guarantee the state index and the death of the old-state name only among `via`
callables (F7); `via` modes guarantee entry authority inside contracted bodies (`r31`)
but not transitively (`r32`) and not against globals (`r33`).

Safe programs that are rejected (question 3). "Later" means relaxing after 1.0 only
accepts more programs.

| Probe | Rejected shape | Code | Relax later? |
|---|---|---|---|
| `e01` | owner written after the last use of a view in the same block | `B0103` | yes (§4) |
| `e02`, `e21`, `e21b` | a span where a view is expected; no conversion exists | `T1101` | yes for users; decide before the library cut (F15) |
| `e03` | `span(&s[0].x)` and `span(&s[1].y)` together | `B0107` | yes |
| `e04`, `e05` | `span(&rec.x)` with `view(&rec.y)` or a read of `rec.n` (whole-record borrow, §2) | `B0104`, `B0102` | yes |
| `e06` | `len(data)` while a span of `data` lives | `B0102` | yes |
| `p29` | `subslice(s, 0, 2)` and `subslice(s, 2, 2)` of a span parameter | `B0108` | yes (sibling-relative regions) |
| `p07` | `return subslice(buf, i, 1)` from inside `while` in a region function | `B0101` + `B0113` | yes; blocks every search that returns a subview |
| `p22` | `ident: (s: string): string = s` | `B0109` | yes (elision for `string`) |
| `p16` | `c.disown` in both arms of a conditional | `B0111` | yes |
| `p24` | `view(&arr)` of an owned-array match payload | `B0000` | yes |
| `e20` | `view(&o.inner.arr)`, an array two fields deep | `B0000` | yes |
| `p47` | `frame(flag ? v1 | v2, 0)` | `B0113` | yes |
| `p44` | `put(span(&a), a[1])` | `B0102` | yes |
| `p26` | `defer zero(span(&data))` with any view of `data` in the block | `B0105` | yes, with liveness |
| `e22` | any function literal inside a function that has a view or span parameter, capturing nothing (`borrowchecker.go:779`: parameters count as live borrows) | `B0109` | yes |
| `p40`, `p46` | head only, F14 | `B0109` | yes |
| known | `subslice(view(&a), 0, 2)` needs a named variable | `B0000` | yes |

None of these requires a rule change before the freeze. `p07`, `p22`, `e22` and F15 are
the ones a newcomer hits in the first hour.

Missing or half-finished, with the same test:

- Leak checking and drop (F9): must be decided before 1.0.
- Mutable multiple-region records, ADT wrappers around them, regions in function types,
  borrows in arrays and in storage: compatible later.
- A `Buffer` that fails a transition, package-level buffers, nested records of buffers
  (`92-ffi.md:883-886`): compatible later except the transition signature (freeze risk 8).
- `span_as` in the interpreter (§8d): compatible later.

Verification direction (coordinator update). The area rests on twelve Lean files
(1,815 lines at the snapshot; `Oak.Borrowing`, `BorrowRegions`, `BorrowStateRefinement`,
`Reborrow`, `ReborrowRefinement`, `Escape`, `Unsafe`, `ResourceFlow`, `ResourceCall`,
`ResourceResult`, `Typestate`, `BufferCustody`). They model the decision procedures
(may this borrow be admitted, do these regions overlap) and an abstract depth-indexed
escape state. Every finding F1–F8 is in the part they do not model: which expressions
the walker visits, how it names things, how it traces provenance, how it joins control
flow. `50-borrowing.md:1005-1006` says so ("the model states the rule, not the walker").
What a native replacement needs here:

1. A small core form of a function body with explicit places, scopes and loans, on
   which the borrow rules are stated once. The checker should run on that form, not on
   surface AST and identifier strings.
2. A memory semantics for the core form in which a use of dead or aliased storage is
   stuck, and the theorem "accepted implies not stuck", stated and discharged in Oak's
   own proof system. That needs inductive definitions and induction over derivations;
   whether `oak prove` has them is another reviewer's question.
3. The decision procedures written once and proved in place. Today they are Go kept
   "line for line" with Lean by hand (`derived_region.go:3-7`), and #831 edited
   `regionsOverlap` and the Lean file together by hand.
4. Until 1 and 2 exist, the borrow checker is in the trusted base of every extracted
   proof (F5), and should be tested as such (BO-8).

## 6. Debt and maintainability

- **State is keyed by identifier strings**: `ownerStates`, `activeBorrows`, `ownerOf`,
  `consumedOwners`, `bufferOwners`, `initializers`, `payloadBindings`
  (`borrowchecker.go:69-111`). Owners are never removed at block end. Synthetic entries
  share the namespace by prefix: `$parameter:`, `$argument:i:ptr`, `$literal:`,
  `$foreign:`, `name#N`, and at head `$storage:` and `$choice:`. F1, F2 and `p20` are
  all name-resolution bugs.
- **Two analyses of ownership with different power**: the resource analysis is
  flow-sensitive; the storage checker and Buffer custody are a single lexical pass. The
  bridge type between them is unused (F13).
- **Callee provenance is a second, static interpreter** of the body (`regions.go:405-696`)
  that re-reads initializers after the lexical state is gone. It walks a different set of
  node kinds from `checkExpression` (`collectStatics` skips `UnsafeBlock`, function
  literals and array literals, `regions.go:416-456`).
- **Statement and expression coverage by default-case**: `checkStatement` and
  `checkExpression` end in "other ... don't affect borrowing"
  (`borrowchecker.go:184-186`, `793-798`). `DeferStatement`, `ReturnStatement` and
  `TryExpression` are safe only because earlier phases lower them; nothing asserts that.
- **Cost**, by reading only: `recomputeOwnerStatesFromActiveBorrows` scans every owner
  and borrow at each block end and after each call with temporaries
  (`borrowchecker.go:568-600`); `activeBorrowNames` sorts on every lookup
  (`diagnostics.go:145-172`); `aggregateBorrowNames` scans all borrows by prefix
  (`regions.go:385-395`). SUSPECTED quadratic in function size; a benchmark over the
  standard library would confirm. Head adds a benchmark for global effects only.
- **Early return leaves state reset**: `checkFunctionStatement` returns at
  `borrowchecker.go:273-275` after saving state and zeroing the block depth, without
  restoring.

### Appendix to §6: the model as implemented and where it gives up (question 1)

The model: per function, an owner map (`Free`/`SharedRead`/`UniqueWrite`) and a map of
live borrows, each with owner, kind, block depth, optional constant region, parent, and
live writable children. A borrow is created only where a `view`/`span`/`subslice`/slice
/region call is the direct initializer of a declaration (or, as a temporary, a direct
call argument); it is dropped when its block closes. Parameters borrow synthetic owners.
A region-indexed return is checked twice: in the callee by tracing the tail expression to
owners and comparing with the parameter named by the signature; in the caller by binding
the result as a reborrow of the region argument. Globals are handled by a per-function
effect set closed over the call graph. There are no `TODO` or `FIXME` markers in
`borrowchecker/` or `resourceflow/`; the approximations are in comments and default
cases. "S" marks the ones that bear on soundness.

| Where | Special case or give-up | S |
|---|---|---|
| `borrowchecker.go:184-186` | statements other than nine kinds ignored (`defer`, `return`, `break` rely on parser lowering) | S if a lowering changes |
| `borrowchecker.go:273-275` | early return without restoring saved state | |
| `borrowchecker.go:278`, `399-452` | "for now, we'll check types from the AST"; `parseTypeFromAST` knows ten primitive names; dead branch at `434-435` | |
| `borrowchecker.go:455-461` | `while`: condition and body checked once, no fixpoint | S (F6) |
| `borrowchecker.go:463-479` | conditional arms checked in sequence against one state | S for consumption (false positive `p16`) |
| `borrowchecker.go:482-508` | any borrow-typed assignment rejected | no (`p07`) |
| `borrowchecker.go:510-525` | nested store target checked as a read | S (F10; fixed at head) |
| `borrowchecker.go:628-635` | "tracked or fail" exists for `string` only | S (F4; head adds `completeDirectBorrow`) |
| `borrowchecker.go:696-700` | `checkTypeExpression` is an empty stub | |
| `borrowchecker.go:736-758` | match arms get no binding target; payload bound only for a field-path scrutinee | S (F4, F5) |
| `borrowchecker.go:777-785` | function literals refused when any borrow, including a parameter, is live | no (`e22`) |
| `borrowchecker.go:793-798` | other expressions ignored (`TryExpression`, `QuantifierExpression`, `FieldAccessorExpression`) | S if `try` lowering changes |
| `borrowchecker.go:801-823` | regions only from integer literals; negative branch dead | |
| `borrowchecker.go:929-947` | "source is a view but owner is unknown", reported through `addError` | |
| `borrowchecker.go:954-976` | owners recognized as `&x` or `&x.field` only | no (`e20`) |
| `borrowchecker.go:978-1044` | `&s[i].f...` reborrow with unknown region | no (`e03`) |
| `borrowchecker.go:1046-1068`, `1268-1295` | Buffer custody as a name set | S (F6) |
| `borrowchecker.go:1112-1124`, `1298-1312` | builtins selected by identifier text | F18 |
| `borrowchecker.go:1134-1175` | argument temporaries named by position and pointer; nested call results not kept | S (F10; fixed at head) |
| `borrowchecker.go:1176-1205` | FFI argument forms recognized syntactically | not probed |
| `borrowchecker.go:1507-1542` | `subslice` needs a named first argument | no |
| `borrowchecker.go:1578` | "For now, we'll allow it but can't track the owner" (it reports an error) | |
| `borrowchecker.go:1797` | `unsafe` admits unprovable writable disjointness as `OAK-B0110` | by design |
| `regions.go:36-56`, `73-88` | elision on direct views and spans only, and on any function type found by name | S (F3) |
| `regions.go:255-262` | a region names exactly one parameter "in this increment" | no |
| `regions.go:405-503` | static maps: a name declared twice is untraceable; payload binders last-wins; `UnsafeBlock` bodies not walked | S (F1) |
| `regions.go:508-544` | depth limit 32; projection of a non-literal stands for the whole value | no (superset) |
| `regions.go:552-696` | unknown shapes fail closed; identifiers read `activeBorrows[name]` only | S (F2) |
| `regions.go:853-878` | every region-call result has an unknown region | no |
| `multiple_regions.go:47-83`, `221-245` | views only, one source per path | no |
| `aggregate_storage.go:13-35`, `119-142` | blanket `OAK-B0109` outside the §8b/§8c forms; span fields from span bindings refused | no |
| `global_effects.go:14-162` | owners are arrays only; writes only; unknown callee writes every global; functions keyed by bare name | S (F10; head tracks records and reads) |
| `string_views.go:60-85` | conversions need a named tracked source "until expression regions exist" | no |
| `resourceflow/flow.go:406-432` | `Join` drops a name whose provenance differs between paths | no (fail closed in the caller) |

### Appendix to §6: probe matrix (question 2)

A = accepted, R = rejected. Sanitizer results are from the recipe at the top.

| Probe | Shape | Snapshot | Head |
|---|---|---|---|
| `p02`, `p08` | view of an arm-local owner bound outside (direct; through a region call) | A, stack-use-after-scope | R `B0109` |
| `p10` | span of an arm-local owner, then a store | A, stack-use-after-scope (write) | R `B0109` |
| `p17` | conditional view of a `Buffer`, `disown`, read | A, heap-use-after-free | R `B0000` |
| `p20` | untracked binding returned; inner name reused later | A, stack-use-after-scope | R `B0109` |
| `p04b`, `p36` | payload binder name reuse | A, stack-use-after-return | A, stack-use-after-return |
| `p37` | two-view record through a region call | A, stack-use-after-return | A, stack-use-after-return |
| `p05b` | region function as a function-typed argument | A, stack-use-after-scope | A, stack-use-after-scope |
| `p15`, `p51` | `disown` in a loop | A, double-free / heap-use-after-free | same |
| `p35`, `p41b` | match or `try` on a region call, owner written | A, exit 97 | A, exit 97 |
| `p03b`, `p45`, `p06`, `p12`, `p12b`, `p42b` | F10 | A | R |
| `p31`–`p34` | borrow temporaries as operands | A, C does not compile | same |
| `p55` | `v := <conditional>` | A, C does not compile | R `B0109` |
| `p09`, `p14`, `p23`, `p38`, `p39`, `p56`, `p18`, `p18b`, `p28`, `p30`, `p21`, `p43`, `p57`, `p58` | return of a local, generics, `view_as`, uniform call, explicit instantiation, `:=`, global view, direct view+span arguments, view as a type argument, method/function name clash, negative index, builtin names | R as expected, or tracked | same |
| `p25` | `defer` in a region function | A, correct | A, correct |
| `p27` | disjoint halves of a local span | R `B0108` (false positive) | A |
| `r15`, `r29`, `r32`, `r33` | F7, F8 | A, exit 2 / 2 / 2 / 4 | same |
| `r01`, `r03`, `r04`, `r06`–`r09`, `r15b`, `r17`–`r19`, `r22`, `r23`, `r30`, `r31` | resource use after consume and laundering attempts | R as expected | same |
| `p13`, `p04`, `p05`, `p13b`, `p01`, `p53`, `p54` | probes that did not reach the borrow checker (backend gap, type error, parse error) | n/a | n/a |

The remaining ids (`p03`, `p07`, `p11`, `p16`, `p22`, `p24`, `p26`, `p29`, `p40`–`p47`,
`r26`, `e*`) are the ergonomics and diagnostics probes of §5 and F16.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| BO-1 | Resolve provenance by binding identity, not by name | F1, F2 | `p04b.oak`, `p36.oak`, `p37.oak` rejected with `OAK-B0113`; a borrow records a set of owners; `payloadBindings` is keyed by the pattern node; new cases in `compiler/e2e_borrowed_returns_test.go` | M | P0 | |
| BO-2 | Region contracts and function values | F3 | `p05b.oak` rejected at the conversion `launder(view(&data), run)`; a call through a function value is traced only when sound; spec §8c states the rule | M | P0 | decision 2 |
| BO-3 | Track borrows carried by a match scrutinee | F5 | `p35.oak` and `p41b.oak` rejected with `OAK-B0103`/`B0105`; a test asserts C exit code equals the interpreter's for the accepted variant | M | P0 | |
| BO-4 | Move `Buffer` custody onto `resourceflow` | F6 | `p15.oak`, `p51.oak` rejected with `OAK-B0111`; `p16.oak` accepted; `consumedOwners` deleted | M | P0 | |
| BO-5 | Default mode for unmarked resource parameters; retention through globals | F7, F8 | `r15.oak`, `r29.oak`, `r32.oak`, `r33.oak` rejected; `TestCalleeAuthorityLeavesUnmarkedParametersAlone` replaced; standard library migrated | M | P0 | decision 1 |
| BO-6 | `terminal` spelling and a stated drop rule | F9 | a protocol line `terminal Closed` makes `r26.oak` fail with `OAK-B0120`; every standard-library resource protocol declares it or records why not | M | P0 | decision 4 |
| BO-7 | End-to-end regression tests for what #831 fixed | F4, F10 | `p02`, `p08`, `p10`, `p17`, `p20`, `p03b`, `p06`, `p12`, `p42b` in a `compiler/e2e_borrow_escape_test.go` table, each asserting its code | S | P0 | |
| BO-8 | Sanitizer-backed differential harness for the checker | four independent use-after-free classes found by hand; F5 makes the checker part of every proof | a generator over the borrow forms of §1–§8c (owners in nested blocks, conditionals, matches, region calls, records, loops, buffers); every accepted program is built with ASan/UBSan and run; the 91 probes are the seed corpus; runs in CI for a fixed budget | M | P0 | |
| BO-9 | Fail closed on borrow-carrying operands | F11 | `p31`–`p34` rejected by the borrow checker, not by the C compiler | S | P0 | |
| BO-10 | Make the unit harness honest | F13 | `setupBorrowCheckerForTest` fails on any type error and runs the lowering passes; `TestExplicitRegionViewFromSpan` fixed or removed; `testdata/*.oak` executed or deleted; `ResourceFlow` used (BO-4) or deleted | S | P0 | |
| BO-11 | STABILITY and spec corrections | freeze risk 1, F17 | §1–§7 row is "stabilizing" with the soundness-fix clause; §8c elision text matches `regionCandidate`; §12 sentence removed; #107 closed or re-scoped | S | P0 | |
| BO-12 | Read-only reborrow of a span | F15 | `e21.oak` compiles with the chosen spelling; the span is suspended while the view lives | S | P1, decide before the library cut | decision 5 |
| BO-13 | Borrow results from inside a loop | `p07` | `p07.oak` compiles and runs; no `OAK-B0101` is ever reported at a `return` | M | P1 | |
| BO-14 | Elision for `string` | `p22` | `ident: (s: string): string = s` accepted; a string of a local rejected with `OAK-B0113` | S | P1 | BO-1 |
| BO-15 | Diagnostics pass | F16 | no `$`-prefixed name, pointer value or `inline:` position in any borrow diagnostic (golden test); every `addError` site has a code and a position; help text for lexical extent on `B0102`/`B0103` | M | P1 | |
| BO-16 | Function literals that capture nothing | `e22` | `e22.oak` accepted | S | P1 | |
| BO-17 | Check the borrow checker once, after or before inlining, in every mode | F12 | `oak vet` and `oak build` report the same borrow diagnostics on the probe corpus; no duplicate `inline:` diagnostics | M | P1 | |
| BO-18 | Relax the head false positives | F14 | `p40.oak`, `p46.oak` accepted with the binding tracked | M | P1 | BO-1, BO-3 |
| BO-19 | Core loan form and a stated soundness theorem | verification direction | the checker runs on a core form with explicit places and scopes; "accepted implies not stuck" is stated in the spec and has a proof plan in Oak's own system | XL | P1 | BO-1 |
| BO-20 | Liveness-based borrow end, field-sensitive record borrows, sibling-relative regions, nested field paths, payload views | §5 table | `e01`, `e03`–`e06`, `p29`, `e20`, `p24`, `p44` accepted | L | P2 | BO-19 |
| BO-21 | Reserve builtin names | F18 | declaring `subslice`, `view`, `span`, `view_as`, `span_as`, `len` is an error naming the builtin | S | P1 | |

## 8. Open questions for the maintainer

1. **What does an unmarked resource parameter mean?** Recommended: `borrowed`. The
   caller's assumption is already "not consumed"; make the callee agree.
2. **Do function types carry region contracts?** Recommended for 1.0: no, and a
   function whose declared region is not the elision of its erased type cannot become a
   value. Revisit with a region-carrying function type in 1.x.
3. **Is aliasing, not only lifetime, part of the 1.0 safety contract?** Recommended:
   yes, stated in §13, because the extraction depends on it (F5).
4. **Terminal states and drop.** Recommended: add the `terminal` line now; no implicit
   drop in 1.0; `defer` is the cleanup form.
5. **Span to view.** Recommended: explicit `view(s)` reborrow.
6. **Does `unsafe` excuse the Buffer rules?** Recommended: no; §2.8.2 promises
   `OAK-B0111`, and the fix is cheap once custody uses the flow analysis.
7. **What does "frozen" promise when a soundness fix rejects a program?** Recommended:
   write the exception into STABILITY before the first tag, and keep §1–§7 at
   stabilizing until the P0 items land.
8. **Should #831's narrowing (F14) stand for 1.0, or be replaced by tracking?**
   Recommended: ship the narrowing, schedule BO-18 after BO-1 and BO-3.
