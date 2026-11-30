# Oak solver for WASI

`solver.wasm` is a WASI Preview 1 command. The ARM64 compiler archives
include it beside `oak`. Run a source theorem through the WASI solver and
replay its decision in Go with Node on the host. The solver and release CI
jobs use Node 24.22.3. Node 22.23.5 can exit with a segmentation fault on
valid theorem input on Linux.

```sh
oak prove --solver wasm --cross go file.oak
```

For a source checkout, build with Go and Zig 0.15.2 and pass the module path.

```sh
sh tools/solver-wasi/build.sh build/solver.wasm
go run . prove --solver wasm --solver-module build/solver.wasm prove/testdata/solver-backends.oak
```

The standalone command reads little-endian word frames on stdin and writes
text on stdout. It requires no preopened directories.

| Argument | Input | Result |
| --- | --- | --- |
| `bdd` | The hosted solver's theorem stream with source files or serialized bit-level problems | Indexed verdicts and counterexamples |
| `cnf` | A serialized bit-level problem and node, clause and conflict budgets | Clause-engine verdict or emitted formula and SAT result, including a checked assignment or LRAT proof |
| `sat` | Clauses, workspace capacities and conflict budget | SAT result with a checked assignment or LRAT proof |
| `lrat` | Original clauses and a proof | Certificate-checker verdict and counts |

```sh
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
The linked entry points share their Oak source with the hosted solver. The Go frontend checks types and the host runs compiled witnesses. The
WASI module parses and lowers supported source theorems, or receives the
serialized problem when the host supplies one. To run the interoperability test
against a particular artifact, set its path in the environment.

```sh
OAK_WASI_SOLVER=build/solver.wasm go test . -run '^TestWASISolver$' -count=1
```

The benchmark runs five checked formulas and starts a fresh Node process for each solve.

```sh
OAK_WASI_SOLVER=build/solver.wasm go test . -run '^$' -bench '^BenchmarkWASISAT$' -benchtime=3x
```
