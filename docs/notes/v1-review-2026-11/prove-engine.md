# prove-engine: `oak prove` soundness, trusted base and user contract

Reviewer `prove-engine`. Snapshot `specification` @ `6152059b`; every reproduction below was re-run with
`$OAK_HEAD`, and `git diff 6152059b origin/specification` is empty for `prove/`, the root `prove_*.go`,
`oaksolver.go`, `internal/lrat`, `evaluator/`, `asm/theorem.go`, `codegen/lean`, `compiler/verdict_cache.go`
and `docs/spec/125-verification.md`. All findings marked CONFIRMED therefore **reproduce at head**.

Scratch files are under `probes/prove-engine/`
(`bat/` soundness batteries, `m/` match forms, `w/` witness, `lean1/` Lean rung, `cache/` cache experiments).

## 1. Scope covered

Read in full: `prove_cmd.go`, `prove_sat.go`, `oaksolver.go`, `prove/prove.go`, `prove/lean.go`,
`prove/witness.go`, `prove/sat.go`, `prove/protocols.go`, `asm/theorem.go`, `compiler/verdict_cache.go`,
`docs/spec/125-verification.md` §1–§5, `95-extraction.md` §3, `10-syntax.md` §3e, `bitwisecheck/README.md`,
PR #793's trust note and PR #799's description. Read in part: `evaluator/evaluator.go` (integer and shift
arithmetic), `prove/solver/lower.oak` (quantifier evaluation, enumeration, traps), `prove/solver/tree.oak`
(decline codes), `internal/lrat/lrat.go` (`rup`), `prove/laws.go`, `prove/problem.go`, `prove/liveness.go`
(bounds only), `typechecker/mono.go` (position keys).

Ran: 139 theorems in eight battery files (90 false or trapping; one I had named `f_sdiv_shrinks` is in
fact true and was correctly decided), as law files under `--solver oak` and `--solver self --cross none`,
with the scalar files also in package form and under `go` and `sat`; `--witness` over six of the files;
about 30 more targeted probes; compiled programs for every disagreement; the Lean rung with Lean 4.33.1
(the projection imports only `Std`, so `spec/lean/.lake` is not needed); cache tampering in a private
`TMPDIR`; repeated runs for determinism; `examples/verification_*.oak`,
`spec/oak/{protocols,machines,quantifiers}.oak`.

Not covered: protocol exploration and liveness internals (`prove/liveness.go`, `explore.oak`; owned by
`replace-tla-modelcheck`), synthesis, `native_certificate.go`, the CNF engines' internals, the Lean LRAT
proofs (no `lake build`), `bitwisecheck` beyond its README, Linux (the shared-`/tmp` exposure in F9 is
shown in a private temp directory, not on a multi-user host). One `--solver sat` run over eight rows the
diagrams left open did not finish in six minutes at a load average near 180; I stopped it and draw no
conclusion from it.

## 2. What is solid (checked)

- **Bit-level rung on honest binaries.** About 65 wide-integer, float, array, record and sum-type theorems,
  about 45 of them false (wrapping, `MIN / -1`, signed/unsigned confusion, single-counterexample claims,
  uninterpreted-division confusions such as `x/7 == x/9`, `x/y == x%y`, unsigned vs signed division, NaN and
  signed-zero laws, array stores, overflowing aggregates): no false theorem was `decided`. A false claim with
  one counterexample in 2^32 (`x * 0x9E3779B1 != 0xDEADBEEF`) stays `open`.
- **Trap obligations at the bit level**: zero divisor, shift count at the width, array index out of range and
  refinement construction are all refuted there.
- **Interpreter arithmetic** gave the right verdict on everything I tried except shifts (F2): u64 values
  above 2^63 in `/ % < >`, `f32` rounding (`16777216 + 1`), `0.1 + 0.2`, signed division and remainder,
  conversions. `--witness` over six battery files ran 26 enumerated `decided` rows in the compiled program
  with no disagreement (records and refinement parameters are not enumerable by the driver and were skipped).
- **The bit-level rung fails closed** on nested payload patterns (`the body contains the payload pattern
  true`), data-dependent loops, `u128`, strings and views.
- **Lean missing fails closed**: the elan shim without a toolchain gives exit 2 with elan's message;
  a missing binary gives exit 2.
- **The Go LRAT kernel's `rup`** (`internal/lrat/lrat.go:285-327`) is a strict RUP check: a satisfied hint,
  a non-unit hint and a conflict before the last hint are all refused.
- **The solver's own sources contain no `match`** (only conditionals), so the C lane's match miscompiles do
  not reach the solver binary.
- The Lean projection renames a parameter called `fuel` (`fuel_`), so the appended fuel binder cannot capture it.

## 3. Findings

### F1. A false theorem is `decided` when two other theorems are named `<name>__base` and `<name>__step`
**critical · CONFIRMED · head: reproduces**

```oak
p: theorem (x: u8) { x + u8(1) > x }
p__base: theorem () { true }
p__step: theorem () { true }
```
```
$ oak prove n_names.oak          # also with --solver go
decided   p: invariant: base all 1 cases, step all 1 cases
decided   p__base: all 1 cases
decided   p__step: all 1 cases
oak prove: 3 decided            # exit 0
```
`p` is false at `x = 255`. `summarizeInvariants` (`prove/prove.go:232-257`) replaces a row by a summary of
`byName[name+"__base"]` and `byName[name+"__step"]` whenever both exist; it never checks that the theorem
is an invariant candidate of a protocol. Generated obligations live in the user's identifier namespace and
are recognised by name alone (`prove.go:473` also treats any name containing `__` specially).
Why it matters: a plain false statement, no traps, default flags, exit 0.

### F2. The exhaustive rung reads a shift by a count in [width, 64) as a value, so a theorem whose compiled body traps is `decided`
**critical · CONFIRMED · head: reproduces**

```oak
f_shift_var: theorem (x: u8, n: u8) { n >= u8(64) || (x >> n) <= x }
```
| invocation | row | exit |
| --- | --- | --- |
| law file, default | `decided f_shift_var: all 65536 cases` | 0 |
| law file, `--solver go` | `decided … all 65536 cases` | 0 |
| law file, `--solver self` | `open … the evaluation trapped on some input` | 1 |
| law file, `--solver sat` | `open … the certificate rung disagrees with the ladder … model n=8, x=255` | 1 |
| law file, `--witness` | `decided … all 65536 cases`, no `witnessed` note and no diagnostic (see F7c) | 0 |
| same theorem after `package main`, default | `refuted … the body traps … at n=8, x=0` | 1 |
| same, `--solver go` | `decided … all 65536 cases` | 0 |
| compiled `f_shift_var(u8(1), u8(8))` | SIGTRAP, exit 133 | |

Cause: `evaluator/evaluator.go:912-924` rejects a shift count only at 64 ("the compiled backend traps at the
operand width"). In the law-file path the Oak enumeration does see the trap (status 6), and
`prove/prove.go:786-788` then hands the theorem to the Go interpreter "to name the failure"; the interpreter
finds none and returns `decided`. The spec (`125-verification.md` §3) says a theorem whose body traps is
`refuted`. Inside a quantifier the same theorem is `decided` with the cross-check's blessing:

```oak
q_fa_shift8: theorem (y: u8) { forall (x: u8) { x >= u8(64) || (y >> x) <= y } }
```
`decided   q_fa_shift8: all 256 cases; enumerated in Oak; the Go interpreter agrees` (default, and under
`go`, `self`, `sat`); the compiled `q_fa_shift8(u8(1))` exits 133. Both engines are wrong for different
reasons (the interpreter as above, the Oak enumeration by F4).

### F3. `proved` is awarded to theorems whose bodies trap: the Lean projection gives traps a value
**critical · CONFIRMED · head: reproduces**

```oak
idx_div: theorem (xs: []u8, d: u8) { xs[u32(0)] / d <= xs[u32(0)] }
shift_view: theorem (xs: []u8, n: u8) { (xs[u32(0)] >> n) <= xs[u32(0)] }
len_div: theorem (xs: []u8) { u32(1000) / len(xs) <= u32(1000) }
```
```
$ oak prove --lean l3.lean --check l3.oak       # Lean 4.33.1
proved    idx_div: by Lean, from the projection
proved    shift_view: by Lean, from the projection
proved    len_div: by Lean, from the projection
```
A compiled `idx_div(view(&[1]u8{7}), u8(0))` exits 133. The projection is
`pure (decide ((xs.getD 0 0) / d <= xs.getD 0 0))`: an out-of-range read is zero, `x / 0` is zero, a shift
count is masked (`95-extraction.md:107-118` states this choice and calls it "sound for the direction the
experiment proves"). The native rungs treat the same constructs as traps and refute: for
`div_le: theorem (x: u64, y: u64) { x / y <= x }` the ladder prints `refuted … the body traps … at x=0, y=0`
while Lean accepts `div_le_holds` without error (checked by running Lean on the projection). So the two
rungs assign opposite verdicts to one statement, and which one the user sees depends on whether a native
decider reached it. Every theorem over a view, a string or anything else the native rungs decline is
exposed. `oak prove` exits 0 on `proved`.

### F4. The prover written in Oak drops trap obligations under a quantifier binder
**critical for the self-hosted path · CONFIRMED · head: reproduces**

```oak
f_q_trap: theorem (y: u8) { forall (x: u8) { y / x <= y } }
```
```
$ oak prove qtrap.oak
open      f_q_trap: the Go interpreter disagrees with the Oak enumeration: Go open (evaluation failed at y = 0: division by zero), Oak decided (all 256 cases; enumerated in Oak)
$ oak prove --cross none qtrap.oak
decided   f_q_trap: all 256 cases; enumerated in Oak                 # exit 0
$ oak prove --solver self --cross none qtrap.oak
decided   f_q_trap: all 256 cases                                    # exit 0
```
The body divides by zero at `x = 0` for every `y`. Cause: `eval_terms` (`prove/solver/lower.oak:2928-2990`)
runs the binder's enumeration by restarting the term walk, and `enumerate_theorem` (`lower.oak:3279-3285`)
reads each trap root once, after the walk, so a trap that depends on the binder is evaluated only at the last
value visited. Today the default Go cross-check turns this into `open`; the direction for v1 is the path
without Go, where it is `decided`.

### F5. `decided` while the compiled program returns false on the same inputs (match forms)
**critical · CONFIRMED · head: reproduces** (root cause is the C lane, findings F1/F2 of `adt-patterns-records`)

```oak
package main

bump: (n: u32, out: [*]i32): () {
  n ?
    | 0 => { out[0] = out[0] + 1 }
    | 1 => { out[0] = out[0] + 10 }
    | _ => { out[0] = out[0] + 100 }
}
t_m_bump: theorem (n: u8) {
  acc: [1]i32 = [0]
  bump(u32(n), span(&acc))
  acc[0] == (n == u8(0) ? 1 | (n == u8(1) ? 10 | 100))
}

OptBool: type =
  | Some: Bool
  | None
classify: (w: OptBool): u8 {
  r: u8 = w ?
    | .Some(true) -> u8(1)
    | .Some(false) -> u8(2)
    | .None -> u8(3)
  r
}
t_m_nested: theorem (b: Bool) { classify(.Some(b)) == (b ? u8(1) | u8(2)) }

main: (): i32 {
  a: i32 = t_m_bump(u8(0)) ? 0 | 1
  b: i32 = t_m_nested(false) ? 0 | 2
  a + b
}
```
`oak prove m2run.oak` prints `decided t_m_bump: all 256 cases`, `decided t_m_nested: all 2 cases`, exit 0;
`oak build -o m2run m2run.oak && ./m2run` exits 3 (both theorems false in the compiled program).
`125-verification.md` §3 calls the evaluator "the interpreter the differential witnesses hold to the compiled
program"; by default nothing checks that. `--witness` catches each of these when it is the first failure
(F7b), and it is opt-in. Together with F2 these are the two interpreter-versus-compiled divergences I found;
the bit-level rung declines the nested pattern rather than deciding it.

### F6. A theorem may read and write package state; verdicts then depend on the order theorems are evaluated
**high · CONFIRMED · head: reproduces**

```oak
package main
counter: u32 = 0
bump: (): u32 {
  counter = counter + u32(1)
  counter
}
first_call: theorem () { bump() == u32(1) }
fresh: theorem (x: u8) { counter == u32(1) || x == x + u8(1) }
main: (): i32 {
  a: Bool = first_call()
  b: Bool = first_call()
  (a && !b) ? 7 | 0
}
```
`decided first_call: all 1 cases`, `decided fresh: all 256 cases`, exit 0. The compiled program exits 7
(the second call of `first_call` is false). `fresh` is false for every `x` in the initial state; it is
`decided` only because `first_call` ran first in the one shared interpreter environment
(`prove/prove.go:119-121`; `writesGlobals` at `:553` only turns off parallelism). The spec is silent:
§2 excludes effect clauses, not writes to package state. Needs a rule before the freeze (see Freeze risks).

### F7. `--witness` gives false assurance in four ways
**high · CONFIRMED · head: reproduces (all four re-run with `$OAK_HEAD`)**

a. **The failing index is the process exit status, so it is taken modulo 256.** With 255 trivial theorems
   followed by `bad256` (F5's `bump` theorem at `n = 0`), `oak prove --witness w256.oak` prints
   `decided bad256: all 2 cases; witnessed in the compiled program`, exit 0. The same theorem as the second
   of two is `refuted … the compiled program disagrees with the interpreter`. (`prove/witness.go:88`,
   `:214-233`.) A failing index of 257 would blame theorem 1.
b. **Only the first failure is reported, and every other covered theorem is labelled witnessed.** In a file
   where `t_m_nested` fails first, `t_m_bump` is printed as `decided … ; witnessed in the compiled program`;
   alone in a file it is `refuted … the compiled program disagrees`. (`witness.go:198`, `:228-229`.)
c. **A witness binary that dies is ignored.** `oak prove --witness shift1.oak` (F2's theorem, which takes
   SIGTRAP when compiled and called at `n = 8`) prints `decided f_shift_var: all 65536 cases`, exit 0: no
   `witnessed` note, no skip line, no diagnostic. I did not capture the driver's own exit status; the code
   path is `prove_cmd.go:288-296` (`ExitCode()` is -1 for a signal) and `witness.go:220-229`
   (`ApplyWitness` changes nothing for a negative status).
d. **A true theorem is refuted depending on the source line it is written on.**
   ```
   $ printf '// 1\n// 2\n// 3\n// 4\n// 5\n// 6\n// 7\nwrapping: theorem (x: u8) { x + u8(255) < x || x == u8(0) }\n' > col.oak
   $ oak prove --witness col.oak
   refuted   wrapping: the compiled program disagrees with the interpreter (all 256 cases; …)
   ```
   One line lower the row is `decided …; witnessed in the compiled program`. The checker's side tables are
   keyed by (context, line, column, literal) (`typechecker/mono.go:245-254`); the witness driver is parsed
   from generated text with no context (`prove/witness.go:89`), and its `witness_k0 + u32(1)` sits at line 8,
   column 31, exactly where the user's `x + u8(255)` is, so the user's addition is compiled at `u32` width.
   SUSPECTED for the other generated sources parsed the same way (`prove/protocols.go:117`, `laws.go`,
   `synthesis.go`); what would confirm it: a synthesis candidate with a comparison at a user token's position.

### F8. A refuted theorem does not fail the run when its name looks like a guard-exclusivity obligation
**high · CONFIRMED · head: reproduces**

```oak
q__exclusive__M__step__From__1__2: theorem (v: u8) { v + u8(1) > v }
```
```
refuted   M: guards of step from From: lines 1 and 2 can both fire (counterexample v = 255): …
oak prove: 1 refuted            # exit 0
```
`summarizeExclusivity` (`prove/prove.go:181-226`) folds by name into an advisory row, and advisory rows are
excluded from the exit status (`prove_cmd.go:304`). Same root cause as F1.

### F9. The solver binary and the verdict cache sit in the temp directory, unauthenticated; a planted entry is executed or believed
**high (security; a local attacker on a host with a shared temp directory) · CONFIRMED in a private `TMPDIR`**

- **Solver binary.** `oak prove` runs `$TMPDIR/oak-solver-<key>/solver-<digest>` when `manifest.json`
  names that digest (`oaksolver.go:722`, `:794-811`); the directory's owner and mode are not checked, and
  the key is computable from the compiler binary, the C compiler and the embedded sources. Replacing the
  manifest and binary with a shell script that prints `0 0 77 1 0 x` for each theorem:
  ```
  $ cat wf.oak
  wide_false: theorem (x: u32) { x + u32(1) > x }
  view_false: theorem (xs: []u8, x: u32) { x + u32(1) > x }
  $ oak prove wf.oak
  open      wide_false: the Go decider disagrees with the Oak solver: Go refuted (counterexample x=4294967295), Oak decided (…)
  decided   view_false: at the bit level (77 BDD nodes, parameters in blocks; lowered and decided in Oak); the Go decider does not take it
  $ oak prove --cross none wf.oak        # 2 decided, exit 0
  ```
  On Linux `os.TempDir()` is `/tmp`: another local user can pre-create the directory and have code run as
  whoever next runs `oak prove`. On macOS `$TMPDIR` is per user. The cache also ignores `OAKCACHE`.
- **Verdict cache** (`compiler/verdict_cache.go`): `$TMPDIR/oak-verify-cache/<key>.verdict` is plain JSON.
  After rewriting one entry to `{"version":2,"kind":1,"message":"TAMPERED: planted proven verdict, nothing
  was verified","callees":[]}`, `oak build --native --verified -o nat nat.oak` prints
  `native backend: TAMPERED: planted proven verdict, nothing was verified`, `1 of 1 verdicts from the verdict
  cache`, and links. Rewritten to kind 3 it reports a mismatch that never happened. `--verify-fresh` ignores
  the cache. Key completeness: the compiler is identified by executable **size and modification time**
  (`verdict_cache.go:73-77`), not content (the solver cache hashes the binary); stores that normalise
  mtimes (Nix, reproducible images) can serve one compiler's verdicts to another of equal size. The key
  does include the lowered body, the Oak body, reachable callees, declarations and `OAK_VERIFY_BUDGET`.
- `oak prove` itself caches no verdicts; every run decides everything again.

### F10. `proved` rests on the absence of a recognised error line; no axiom audit exists, and the spec's axiom claim is false
**high · CONFIRMED · head: reproduces · overlaps item 2 of PR #793's note (open, not on `specification`)**

`CheckWithLean` (`prove/lean.go:89-126`) upgrades every open row whose statement drew no line matching
`^(.*?):(\d+):(\d+): (error|warning): (.*)$`.
- `oak prove --lean o.lean --check --lean-binary /usr/bin/true l3.oak` → five rows `proved`, two of them
  false (`false_len: theorem (xs: []u8) { len(xs) < u32(3) }`), exit 0.
- A wrapper that prints one error for the first statement and is then killed (Lean out of memory, a CI
  timeout) leaves the other four rows `proved`, the two false ones included; `lean.go:102` treats a failed
  run as fatal only when no diagnostic was parsed.
- Lean 4.33.1 prints named errors as `file:1:34: error(lean.unknownIdentifier): …`; the pattern does not
  match them, so such an error inside a statement is invisible whenever any other error is recognised.
- **The spec claim is refuted.** `125-verification.md:1027-1029` says a checked statement's axioms are the
  standard three at most. `prove/lean.go` emits and reads no `#print axioms`. Appending it by hand:
  `'Oak.Theorems.idx_div_holds' depends on axioms: [propext, Classical.choice, Quot.sound,
  idx_div_holds._native.bv_decide.ax_1_6]`. Every statement the script closes with `bv_decide` trusts Lean's
  native evaluation (the same document says so for the LRAT guards at lines 551-558).
- **The statement is unprovable for any theorem that reaches a loop or a recursive call.** The projection
  states `∀ fuel, name … fuel = some true`, and the loop helper returns `none` at fuel 0
  (`def count_up.loop1 … | 0 => none`), so `loop_reaches_holds` is false as stated; a hand-written proof
  cannot rescue it. Data-dependent loops are therefore decided by no path today.
- No timeout on the Lean process; `bv_decide`'s SAT timeout is 10 s of wall clock
  (`Std/Tactic/BVDecide/Syntax.lean:42`), so `proved` can differ between machines.

### F11. A bit-level `decided` rests on the Oak solver binary alone whenever the Go decider declines, and carries no certificate
**high · CONFIRMED · head: reproduces · overlaps item 1 of PR #793's note**

Rows such as `decided t_rec_eq: at the bit level (665 BDD nodes; lowered and decided in Oak); the Go decider
does not take it` (record equality; also sums with payloads and unused view parameters) have one
implementation behind them: `tree.oak` + `syntax.oak` + `lower.oak` + `bdd.oak` (about 9,600 lines of Oak)
compiled by the C backend. `prove_cmd.go:182-235` leaves the verdict standing when `GoDecision` is not ok
or returns open. F9's fabricated verdict was accepted on exactly this path with default flags. Conversely,
for any file with a `package` or `import` line the Oak parser declines the whole file (reason 389,
`tree.oak:1920`), so real packages get the Go lowering plus the Oak BDD engine replaying it with equal node
counts: two diagram engines, one lowering.

### F12. `refuted` is printed for a true theorem with an `exists`, and the verdict depends on the parameter width
**medium · CONFIRMED · head: reproduces · the behaviour is specified, the label is the problem**

```oak
q_sc8:  theorem (y: u8)  { exists (x: u8) { (y >> x) == y } }        # decided: all 256 cases
q_sc32: theorem (y: u32) { exists (x: u8) { (y >> u32(x)) == y } }   # refuted: the body traps … at y=0
```
The compiled `q_sc32(u32(0))` returns true without trapping (`x = 0` decides the quantifier).
`10-syntax.md` §3e says the bit level "has no order" so "a trap under any assignment of a binder is the
quantifier's trap"; but §3 of 125 defines `refuted` as "the theorem is false; the assignment is reported".
The reported assignment cannot be replayed. An over-approximated trap should be `open`.

### F13. A theorem over a refinement with no values panics `oak prove`
**medium · CONFIRMED · head: reproduces**

```oak
Never: type = u8 where value > u8(255)
v_never: theorem (s: Never) { false }
```
`panic: runtime error: index out of range [0] with length 0` at `prove/prove.go:663` (`enumerate`), exit 2,
under `--solver oak` and `go`. `--solver self` first prints `refuted v_never: counterexample s.tag = 0`
(0 is not a value of the type), then the Go cross-check panics. A Go panic exits 2, the status documented
for usage errors. More generally there is no vacuity report: `v_contra: theorem (x: u32) { !(x < u32(5) &&
x > u32(10)) || false }` is `decided` with no note that its hypothesis is unsatisfiable.

### F14. One theorem, different verdicts by file form and solver
**medium · CONFIRMED · head: reproduces**

`f_div_any: theorem (x: u8, y: u8) { x / y <= x }` is `open … evaluation failed at x = 0, y = 0: division
by zero` as a law file and `refuted … the body traps … at x=0, y=0` after `package main`. `f_arr_oob` (index
4 of a `[4]u8`) is `open`. F2's theorem is `decided`, `refuted` or `open`. The exhaustive rung reports a
trap as `open` (`prove.go:671-672`), the bit level as `refuted`; which rung runs depends on whether the Oak
parser accepted the file and on `ResolvePending`'s ordering. The spec says `refuted`.

### F15. Counterexamples cannot be replayed as written
**medium · CONFIRMED**

- Signed parameters print as unsigned patterns at the bit level and in the Go witness pass:
  `f_w_abs: theorem (x: i32) …` → `counterexample x=2147483648`; `f_abs_nonneg` (x: i8) → `x=128` in package
  form but `x = -128` in law form.
- Floats print as integers: `f_f_refl: theorem (x: f32) { x == x }` → `counterexample x=4294967294`.
- Sum types print internal leaves: `c.tag = 0`; `s.Circle=0, s.Square=0, s.tag=0`.
- Binder leaves leak: `f_q_exists: counterexample y = 1, x@q1 = 255` for an `exists` (255 is merely the last
  value tried); §2 of 125 says a counterexample names the parameters only.
- Every trap prints `the body traps (a shift count at the width, a failed assert, or a construction outside
  its predicate)`, including division by zero and an index out of range, which the text does not list.
- Two spellings in one run (`x = 10` and `x=255`); a zero-parameter refutation prints `counterexample `
  followed by nothing.
- There is no replay artefact (a test or a call) and no flag to run a single theorem.

### F16. The default prover needs a C compiler and builds 23,000 lines of Oak on first use
**medium · CONFIRMED · head: reproduces**

`--solver oak` (the default) embeds the solver as source (`oaksolver.go:33-139`, 22,991 lines plus a
545-line driver held in a Go string), writes it to the temp directory and compiles it through the C backend
with the host's C compiler on first use (about 20 s here under load; clang's warnings for the generated C go
to the user's stderr). The solver is started for every run with at least one theorem, even when the Go
interpreter then decides all of them:
```
$ PATH=/nonexistent oak prove pkg_a_wrap.oak      # 16 u8/i8 theorems
oak prove: no C compiler (cc, zig, clang) on PATH; use --emit-c to write C instead, or set OAK_CC     # exit 2
```
(`oak prove` has no `--emit-c`.) `--solver go` needs nothing beyond the `oak` binary. `--solver self` exits 2
with `the file is outside the Oak parser's subset (reason 343)` and a list of `missing Oak result` lines on a
valid file (`m/m1.oak`). SUSPECTED: a `noexec` `/tmp` breaks the default prover (the binary is executed from
`os.TempDir()`); would confirm on Linux.

### F17. Detail text is not reproducible; two budgets are wall clock
**low · CONFIRMED**

Three runs of `oak prove spec/oak/quantifiers.oak` differ: `the Go lowering and decider agree (426 nodes)`
against `(6232 nodes)`, `(70 nodes)` against `(1058 nodes)` (whichever order's goroutine finishes first).
Statuses were identical in every repeat I ran. Budgets that decide a status are counts: `--cases` (65,536
assignments), 2,000,000 BDD nodes (`asm/blast.go:100`), SAT conflicts (200,000 or 100 per clause). Wall
clock: an external SAT solver's 5 minutes (`prove/sat.go:52`) and Lean (F10). `OAK_VERIFY_BUDGET` does not
reach theorem deciding (`asm/theorem.go` uses `newBlaster`, always the base budget); it is part of the
solver cache key and of native-body verification only.

## 4. Freeze risks

| Surface | Problem if frozen as is | Decision / recommendation |
| --- | --- | --- |
| Meaning of a theorem when the body traps | Three semantics coexist: bit level `refuted`, interpreter `open` or silently true (F2), Lean true (F3); quantifiers add a fourth (F12) | Decide "a theorem holds iff it returns true on every input without trapping", make every rung implement it, give over-approximated traps `open` |
| Purity of theorems | Verdicts depend on evaluation order (F6) | Reject writes to package state in a theorem's call graph (`OAK-V0001`); evaluate each theorem in a fresh environment |
| Names containing `__` | Generated obligations and user theorems share a namespace (F1, F8) | Reserve `__` in theorem names now (a compatible tightening only before 1.0); fold by provenance, not by name |
| Verdict vocabulary | `decided` covers enumeration, BDD and LRAT evidence; `proved` has a weaker meaning than `decided` (F3) but the same exit status | Keep four statuses, add an explicit evidence class per row, and do not let `proved` count as success by default until it has `decided`'s semantics |
| Output format | Rows are free text; the tool itself parses its own detail strings (`prove_cmd.go:182` tests `strings.Contains(r.Detail, "the Oak solver")`; `compareSelfProveRows` parses columns) | Add `--json` (name, status, evidence class, engine, counterexample as typed values) before 1.0 and declare the text unstable |
| Exit status | `refuted` and `open` are both 1; a panic, a missing C compiler and a file outside the Oak parser's subset are all 2 | Split "false" from "unknown" (for example 1 and 3), and reserve 2 for usage |
| `--solver oak|go|sat|self`, `--cross` | Implementation names as CLI; the default's verdict set differs by file form (F11, F14) | Mark these flags unstable in 1.0; promise only the default |
| Budget defaults (`--cases` 65,536; 2M nodes; conflict scaling; variable orders; witness inputs) | Any retuning moves rows between `decided` and `open` in users' CI (issue #541 is the precedent in the verifier) | Promise monotonicity: a release may only grow the decided set on a pinned corpus; let `oak.mod` pin budgets |
| Quantifier binders limited to 16-bit domains; no implication operator; no way to state a precondition except `!a ||` | Compatible to extend later | No gate; record as 1.x |
| `--lean`, `--check`, `--lean-binary`, the projection's text | Lean is to be replaced | Do not freeze; mark experimental |
| STABILITY.md | Has no row for `theorem`, the statuses or `oak prove` (only "quantifier forms … invariant theorems" under protocols) | Add rows before any freeze |

## 5. Gaps vs. a 1.0 user's expectations

| Gap | Compatible after 1.0? |
| --- | --- |
| Induction: a theorem reaching a data-dependent loop is `open` natively and unprovable through Lean (F10); non-tail recursion is rejected by the discipline gate (`OAK-D0101`, exit 2 for the whole file) | Yes, but it is the first capability a Lean replacement needs |
| Theorems over views, strings, `u128`, generic types: native `open`; unbounded quantifiers are a type error | Yes |
| Simple true 32-bit facts stay `open` at the node budget: `(x >> (n & 31)) <= x`, `y == 0 \|\| x / y <= x`, `y == 0 \|\| x % y < y`, a 100-iteration `s += x` against `x * 100` | Yes (`prover-performance` owns the cost side) |
| Sum-type equality in scalar position is outside the Go lowering (`t_area_empty`), inside the Oak one | Yes |
| No JSON output, no single-theorem selection, no replayable counterexample, no vacuity warning | Output format: decide before 1.0 (see Freeze risks); the rest yes |
| No certificate for a BDD verdict; the certificate rung is opt-in (`--solver sat`) and skips quantified theorems | Yes |
| `import("host")` is refused in single-file mode (`import: unsupported module "host"`) | Yes |
| No result cache; every run re-decides | Yes |

Lean today receives: view and string parameters, `u128`, domains over `--cases` that the bit level also
declines, bodies with data-dependent loops, nested payload patterns under wide parameters, and rows past the
node budget. Native capability each needs: bounded-length symbolic arrays with the length quantified, then
induction over length (views, strings); loop invariants with k-induction (loops); word-level rewriting and
linear arithmetic before blasting (variable shifts, division, multiplication); pattern compilation to
decision trees in the lowering (nested patterns); wider leaves (`u128`). The Lean proofs of the Oak LRAT
checker (36 `LRAT*` modules) need induction over arrays and loop invariants natively before Lean can go.

## 6. Debt and maintainability

- Every stage exists twice (Go and Oak): parser, serializer, lowering, BDD, CNF, LRAT, shell, and the Lean
  projection (`lean.oak` 4,317 lines against `codegen/lean` 3,982). Agreement is tested on a corpus of true
  laws; I found no corpus of **false** theorems run across solver modes and file forms. F2, F4 and F14 are
  all disagreements such a corpus would have shown.
- Solver verdicts are bare integers 0–7 matched in a twelve-arm `switch` (`prove.go:770-819`), and the
  cross-check keys on substrings of human text.
- `loopHeavy` and `writesGlobals` find callees with `strings.Contains(body, name)` (`prove.go:600-606`,
  `:698-717`).
- Position-keyed side tables plus re-parsed generated source (F7d) are a standing hazard for every rewrite.
- `asm/verify.go` (12,512 lines) and `asm/loops.go` (9,244) are the lowering both the verifier and the
  theorem decider trust.
- The generic trap message is duplicated in `asm/theorem.go:297`, `:474` and `prove.go:781`.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| PE-01 | Reserve `__` in theorem names; fold obligations by provenance | F1, F8 | `n_names.oak` reports `refuted p`, exit 1; `n_excl.oak` is a compile error; a test in `prove/prove_test.go` pins both | S | P0 | |
| PE-02 | One trap semantics in every rung | F2, F12, F14 | Interpreter traps at the operand width; `ResolvePending` never turns a trapped Oak evaluation into `decided`; `f_shift_var`, `q_fa_shift8`, `f_div_any`, `f_arr_oob` give the same non-positive status in both file forms and all four solvers; `q_sc32` is not `refuted` | M | P0 | decision 1 |
| PE-03 | Oak enumeration evaluates trap roots at every binder assignment | F4 | `oak prove --solver self --cross none qtrap.oak` is not `decided`; law added to `spec/oak/quantifiers.oak` as a refuted case | S | P0 | |
| PE-04 | Theorems are pure | F6 | `o_state.oak` is rejected with `OAK-V0001`, or both theorems are decided in a fresh environment and `fresh` is refuted | S | P0 | decision 2 |
| PE-05 | False-theorem corpus as a release gate | F1–F6, F14 | `spec/oak/unsound/*.oak` (the batteries in `bat/` are a start); a root test runs each file as law file and package under `oak|go|self|sat` and `--cross none` and fails on any `decided`/`proved` row or exit 0 | M | P0 | PE-01..04 |
| PE-06 | Compiled agreement for enumerated rows | F5, F7 | Witness reports every failing theorem by name on stdout (not the exit status), treats a non-zero or signalled exit as failure, and stamps the driver with its own semantic context; `w256.oak`, `m1.oak`, `shift1.oak`, `col.oak` have tests; `oak prove` runs it by default when a C compiler is present | M | P0 | C-lane match fixes |
| PE-07 | `proved` cannot be success until it means what `decided` means | F3, F10 | Either the projection models traps (`none` on out-of-range, zero divisor, shift at width) or `proved` rows exit 1 unless `--accept-lean`; the runner requires a positive per-theorem marker and a `#print axioms` allow-list, and treats any non-zero exit as failure; spec line 1027 corrected | M | P0 | decision 3 |
| PE-08 | Caches out of the temp directory | F9 | Solver binary and verdicts live under `OAKCACHE` in a 0700 directory whose owner is checked; verdict key hashes the compiler binary; `--verified` implies `--verify-fresh` or refuses cached verdicts; tamper tests | S | P0 | |
| PE-09 | Empty and vacuous domains | F13 | `j_never.oak` prints `decided … all 0 cases (the domain is empty)` with a warning, no panic; a recover at the command boundary maps panics to a distinct exit status | S | P0 | |
| PE-10 | Structured output and exit statuses | Freeze risks | `oak prove --json` documented in 125 §4; `refuted` and `open` distinguishable by status; text declared unstable | M | P0 | decision 4 |
| PE-11 | Stability rows for `theorem`, statuses, `oak prove` | Freeze risks | STABILITY.md rows merged; `--solver`, `--cross`, `--lean*` marked unstable | S | P0 | PE-10 |
| PE-12 | Evidence for bit-level rows | F11 | Every bit-level `decided` either has an LRAT certificate accepted by both checkers or is labelled `unchecked`; quantified theorems reach the clause engine by expansion | L | P1 | |
| PE-13 | Ship the solver, do not build it | F16 | Release archives carry a prebuilt solver per tier-1 target (or the BDD engine is linked into `oak`); `PATH=/nonexistent oak prove` works; the Oak parser accepts `package` and `import` | L | P1 | |
| PE-14 | Replayable counterexamples | F15 | Signed, float, sum and record values print as Oak literals; the trap kind is named; `oak prove --replay` writes a `testing` case that fails | M | P1 | PE-10 |
| PE-15 | Deterministic detail text | F17 | Ten runs of the corpus are byte-identical | S | P1 | |
| PE-16 | Native induction | §5 | A loop with a stated invariant is decided by base and step obligations; `count_up(n) == n` decides | XL | P1 | |

## 8. Open questions for the maintainer

1. **Does a trap make a theorem false?** Recommended: yes, uniformly (total correctness); an over-approximated
   trap is `open`, never `refuted`.
2. **May a theorem read or write mutable package state?** Recommended: no; reject it in the checker.
3. **Is `proved` (Lean) part of what 1.0 promises?** Recommended: no. Keep the flag as experimental, do not
   exit 0 on it by default, and retire it when native induction lands.
4. **Should CI be able to tell "false" from "unknown"?** Recommended: yes, distinct exit statuses, decided
   before the freeze.
5. **What does 1.0 promise about the decided set across releases?** Recommended: monotone growth on a pinned
   corpus, budgets pinnable in `oak.mod`.
6. **Which engine is the reference?** Recommended: one small term language with one evaluator and the LRAT
   checker as the kernel; enumeration, diagrams and SAT all produce evidence that kernel replays. Today the
   reference for the most common verdict is a 4,770-line tree-walking interpreter.

## Outside my scope

- The C lane's match miscompiles (`adt-patterns-records` F1, F2) are the root cause of F5; fixing them does
  not remove the prover-side gap (nothing ties an enumerated verdict to the compiled program by default).
- A quantifier binder over a wide type is reported under the catch-all code `OAK-T0000`
  (`quantifier binder x ranges over u32, which is not a finite domain`); for the diagnostics reviewer.

## Process note

One of my probe commands ended with `pkill -f oak-witness` (meant for my own timed-out child, which had
already exited). If another reviewer had an `oak prove --witness` child running at about 00:50 local time it
may have been killed; a witness run that died then is not a finding.

## Appendix A. The contract and the trusted base, per verdict path

| Path | Evidence printed | Trusted (non-test lines) | Wrong positive seen? |
| --- | --- | --- | --- |
| Enumeration (`decided … all N cases`) | case count; `enumerated in Oak; the Go interpreter agrees` for law files | front end (scanner, layout, parser 8.5k; typechecker 29.2k), `evaluator` 4.8k, `object` 0.8k, `prove/prove.go` 1.2k; in law files also `tree`/`syntax`/`lower.oak` 8.1k via the C backend (12.7k) and the host C compiler | Yes: F1, F2, F5, F6 |
| Diagrams (`at the bit level (N BDD nodes…)`) | node count, order, which engines agreed | front end; Go: `asm/verify.go` 12.5k, `loops.go` 9.2k, `blast.go` 1.2k, `bdd.go` 0.4k, `theorem.go` 0.5k; Oak: `tree`+`syntax`+`lower`+`bdd`+`driver` 10.3k via C; no certificate | Not on honest binaries; a fabricated verdict is accepted (F9, F11); F4 on the Oak side |
| Certificate (`an LRAT certificate of N steps, checked in Go and in Oak`) | step count | the lowering above (the statement), then `internal/lrat` 617 lines of Go and `lrat.oak` 298 (Lean proofs over its extraction), `model.oak` 49; the solver (`sat.oak` 1.8k) and clause engines are untrusted | None seen; it caught F2's scalar form. It does not revisit enumerated rows with quantifiers |
| Lean (`proved … by Lean, from the projection`) | none | `codegen/lean` 4.0k, `prove/lean.go` 136, Lean's kernel, `Std`, and native evaluation for `bv_decide` | Yes: F3; F10 for the runner |
| Protocol rows | reachable-state counts, fairness | `prove/liveness.go` 601, `protocols.go` 130, `compiler/protocols*.go`, the interpreter | F1 and F8 are in the folding of these rows; exploration not reviewed |

Exit status: 0 when every non-advisory row is `decided` or `proved`; 1 for any `refuted` or `open`; 2 for
usage and compilation errors, a missing C compiler or Lean, a file outside the self-hosted parser's subset,
and panics.

Determinism: with the default engine a status depends only on counts, so it is the same on every machine
that has the memory; the detail text is not (F17). `proved` is not machine-independent (F10).

Self-hosted solver: default for the diagram stage always, and for parsing, lowering and enumeration only in
files without `package`/`import`; shipped as source inside the `oak` binary and compiled at first use (F16).
