# Oak test

Build the CLI with `go build -o build/oak .` from the repository root. A host C
compiler (`cc` by default) is required. Then:

```sh
./build/oak test examples/testing
./build/oak test --list ./...
./build/oak test --run '^Property' --seed 42 --runs 1000 examples/testing
./build/oak test --sim '^SimTimerIrq$' --seed 42 --runs 1000 examples/testing
./build/oak test --fuzz '^FuzzUtf8$' --runs 10000 examples/testing
./build/oak test --json --runs 20 examples/testing
```

Flags may precede or follow directory arguments, up to `--`. Put tests in `*_test.oak` alongside the
production `.oak` sources they exercise. A directory whose files begin with a
`package` clause is built as a module package through its `oak.mod`, so tests
can import sibling packages and use `pub` members; a directory without clauses
is a bootstrap package assembled by concatenation:

```oak
import(testing)

TestAddition: (): () {
  test_check(u32(2) + u32(3) == u32(5), u32(1001))
}

PropertyRange: (data: []u8): () {
  state: [1]TestChoices
  choices: [*]TestChoices = span(&state)
  low: u32 = test_range(choices, data, u32(0), u32(100))
  high: u32 = test_range(choices, data, low, u32(200))
  test_check(low <= high, u32(1002))
}
```

A `theorem` may be declared in a test file and names what a test names. `oak
test` does not check it: `--list` shows it, a run ends by saying how many the
test files declare, and `oak prove <directory>` discharges it over the same
program (`docs/spec/125-verification.md` section 4.2).

Only the top-level functions of the `*_test.oak` files register tests. A
function with a test's name that stands in a nested module of a test file,
inside a body, or in a file that is no test file is compiled and not run,
and a run ends by naming it: `oak test: <path>:<line>:<column>: Name is not
run: <reason>`. The line changes no status
(`docs/spec/110-testing.md`, "What a run does not register").

A failure prints an exact replay command and saves its minimized input under
`testdata/oak/<TestName>/`. Keep useful failures in version control. Ordinary
runs execute the corpus before exploring new inputs. `--replay` checks the exact
build and expected failure; a reproduced failure still exits nonzero.

Use `testing_trace(id, a, b)` to record semantic actions or observations with a
stable `u32` event ID and two `u64` payloads. Failures retain the first 256 events
with an explicit truncation flag; the terminal prints the last eight retained
events. The saved trace describes the **minimized** input, and exact replay
compares both the failure and its recorded trace. JSON payloads are decimal
strings so tools can preserve every 64-bit value. Trace calls are no-ops in
libFuzzer exports; rerun a raw crash input with `oak test` to collect its trace.

For stateful systems, add a `Generate<Name>` companion to a `Property` or `Sim`
test. The generator selects legal operations against your model and emits
concrete commands; the target validates the whole history with `test_assume`,
then compares the implementation with the model step by step:

```oak
GeneratePropertyStack: (data: []u8): () {
  tape: [1]TestChoices
  choices: [*]TestChoices = span(&tape)
  depth: u32 = u32(0)
  i: u32 = u32(0)
  while i < u32(16) {
    depth > u32(0) && test_bool(choices, data) ? {
      testing_command(TestCommand { kind: u32(1), target: u32(0), value: u32(0) })
      depth = depth - u32(1)
    } | {
      testing_command(TestCommand { kind: u32(0), target: u32(0), value: test_range(choices, data, u32(0), u32(9)) })
      depth = depth + u32(1)
    }
    i = i + u32(1)
  }
}

PropertyStack: (data: []u8): () {
  count: u32 = test_command_count(data)
  // ... test_assume every pop has a matching earlier push, then execute ...
}
```

Failures shrink by deleting whole commands and reducing their fields; a pop
whose push was deleted is rejected by the precondition instead of becoming a
misleading counterexample. Results and artifacts carry the decoded commands.

Declare commands as a sum type and derive the plumbing instead of packing
words by hand:

```oak
Cmd: type = Push: u8 | Pop
cmd_generate: (choices: [*]TestChoices, data: []u8): Cmd = derive.test_generate
cmd_encode: (v: Cmd): TestCommand = derive.test_encode
cmd_decode: (command: TestCommand): Option[Cmd] = derive.test_decode
```

The generator emits `cmd_encode(cmd_generate(choices, data))`; the target
decodes each carrier command, rejects `None` with `test_assume`, and works
with `Cmd` values. Variants may carry Unit, one of `u8`/`u16`/`u32`/`Bool`, or
a record of at most two of those.

Describe your trace events in `oak-trace.json` beside the tests and failures
print named operations and fields (`command kind=tick target=1 ticks=9`)
instead of raw payloads; JSON results add `trace_text`, and a diverging replay
names the first event that differed. See the specification for the format.

Long campaigns: `--workers 8` runs cases in parallel with results identical to a
sequential run; `--campaign build/campaign --runs 1000000` checkpoints progress
per test so the next invocation continues where the last one stopped; distinct
`--seed` values shard a campaign across machines.

`--timeout`, `--max-bytes`, `--max-discards`, `--shrink`, and `--shrink-timeout` make
campaign costs explicit. A case that reaches `--timeout` having used almost no
processor time may have been starved by a loaded machine rather than hung, so
it is executed again, alone, up to `--timeout-retries` times (default 2) and is
a timeout only if it times out every time; the result counts the re-executions
(`timeout_retries`). `--timeout-retries 0` reports every timeout at once, for
hunting a hang that is itself intermittent. `--cover 1:10,2:1` requires sample counts for IDs emitted
by `testing_classify`. Rejected inputs never count as passes. Use `--sanitize`
(AddressSanitizer and UndefinedBehaviorSanitizer) or `--sanitize=thread`,
`memory`, `leak`, `hwaddress` where your C compiler and host support them
(`docs/spec/115-tooling.md` section 1a).

For coverage-guided fuzzing:

```sh
./build/oak test --fuzz '^FuzzUtf8$' --emit-fuzz-harness build/fuzz.c examples/testing
clang -std=c99 -ffp-contract=off -O1 -g \
  -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all \
  build/fuzz.c -o build/fuzz
mkdir -p build/fuzz-corpus
./build/fuzz -max_len=256 -runs=100000 build/fuzz-corpus
```

The first two flags are the C dialect `oak build` and `oak test` compile
with (`docs/spec/90-backend.md` §2b). Keep them: under a later C standard
clang may delete a loop that never ends, and the fuzzer then cannot find the
hang.

Use a new output path for each export. libFuzzer executes many inputs in one
process, so reset all tested state per call. Copy useful libFuzzer crash files
to `testdata/oak/FuzzUtf8/*.bin` for the ordinary runner to replay.

Packages with `Sim` tests reject unsafe blocks, machine/atomic operations and
unlisted FFI across the whole package. For native OS components, use an explicit
adapter manifest with exact scalar ABI declarations and hash-pinned objects:

```sh
./build/oak test --adapter path/to/adapter.json --sim '^SimDevice$' path/to/tests
./build/oak test --adapter path/to/adapter.json --replay path/to/failure.json path/to/tests
```

The adapter itself is trusted code; the compiler does not prove its determinism.
Retain the original manifest and native archive for exact replay. Fuzz exports
also accept `--adapter`; link the archive explicitly alongside the exported C.

The [testing specification](../docs/spec/110-testing.md) records exact semantics
and limits. The event simulator is an explicit bounded foundation; whole-OS
simulation and automatic external-effect interception are not implemented.

## Concurrent tests

`Name: concurrent { setup { ... } thread { ... } thread { ... } check { ... } }`
in a `*_test.oak` file runs the thread bodies under every schedule within a
preemption bound (`--preemptions`, default 2) on the checked interpreter, and
fails on a data race, a failed assertion, a false check or a livelock, with the
schedule (`docs/spec/110-testing.md`, "Concurrent tests").
