# Oak SAT solver and LRAT checker for WASI

`solver.wasm` is a WASI Preview 1 command. Its `sat` argument runs Oak's
standalone SAT engine and checks the resulting model against the input clauses.
Its `lrat` argument runs Oak's LRAT checker. Both read the same little-endian
word frames from stdin and write the same text to stdout as the hosted solver.
The command needs no filesystem access.

From the repository root, build with Go and Zig 0.15.2, then run with Node 22.

```sh
sh tools/solver-wasi/build.sh build/solver.wasm
node tools/solver-wasi/run.mjs build/solver.wasm sat < formula.frame
node tools/solver-wasi/run.mjs build/solver.wasm lrat < certificate.frame
```

For example, this frame contains the single positive clause `(x)`. The output
includes `s SATISFIABLE` and the model `v 1 0`.

```sh
python3 -c 'import struct,sys; sys.stdout.buffer.write(struct.pack("<10I", 1280459348, 1, 1, 2, 0, 8, 16, 100, 1, 1))' |
  node tools/solver-wasi/run.mjs build/solver.wasm sat
```

The SAT header carries the clause and literal capacities and the conflict budget.
The LRAT frame contains the original formula and proof together. A checker
reply of `lrat 0 A D` means it accepted the proof with `A` additions and `D`
deletions. Read the verdict on stdout for each command. [Frame encoder](../../prove/lrat.go) · [SAT framing](../../prove/solver/sat_entry.oak)

The build uses Oak's C backend and Zig's WASI libc. It compiles the portable
Oak bodies on every host, including hosts with ARM64 assembly companions.
The linked entry points share their Oak source with the hosted solver. Source theorem proving and
witness execution remain host operations. To run the interoperability test
against a particular artifact, set its path in the environment.

```sh
OAK_WASI_SOLVER=build/solver.wasm go test . -run '^TestWASISolver$' -count=1
```

The benchmark runs five checked formulas and starts a fresh Node process for each solve.

```sh
OAK_WASI_SOLVER=build/solver.wasm go test . -run '^$' -bench '^BenchmarkWASISAT$' -benchtime=3x
```
