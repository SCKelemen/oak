# 10. Testing

Oak ships a built-in native test runner (`oak test`) with isolated process
execution, choice-tape property testing, shrinking, deterministic replay
artifacts, and sanitizer support.

## Test files and target kinds

Tests live in `*_test.oak` files beside the package's regular `.oak` files and
import the testing harness with `import(testing)`. Top-level functions are
registered by name prefix and required signature:

| Prefix | Signature | Behavior |
| --- | --- | --- |
| `Test` | `(): ()` | Runs once as a unit test. |
| `Property` | `(data: []u8): ()` | Runs saved corpus inputs plus generated choice tapes; shrinks failures. |
| `Fuzz` | `(data: []u8): ()` | Runs corpus plus built-in seeds; `--fuzz` enables mutation campaigns and libFuzzer C export. |
| `Sim` | `(data: []u8): ()` | Deterministic simulation target (forbids `unsafe`, atomics, and ambient host calls). |
| `Table` | `(row: []u8): ()` | Runs one case per row file under `testdata/oak/<Name>/rows/`. |
| `Launch` | `(): ()` | Compares host C execution against GPU execution for Metal kernels. |

## Unit tests and property tests

Every `test_check(cond, id)` carries an explicit `u32` invariant ID so the
shrinker and replay artifacts identify the exact invariant that failed. Value
helpers (`test_check_eq_u32`, `test_check_eq_i32`, `test_check_eq_bool`, and
`_ne_` counterparts) also report both operands on failure.

Property tests consume deterministic inputs from `data: []u8` through a
`TestChoices` cursor (`test_byte`, `test_bool`, `test_u32`, `test_range`).
When the byte tape runs out, draws return zero without advancing, so every
finite byte slice defines a complete run with zero heap allocation:

```oak test
import(testing)

clamp_u32: (value: u32, low: u32, high: u32): u32 =
  value < low ? low | (value > high ? high | value)

TestClampBounds: (): () {
  test_check_eq_u32(clamp_u32(u32(2), u32(5), u32(10)), u32(5), u32(1001))
  test_check_eq_u32(clamp_u32(u32(7), u32(5), u32(10)), u32(7), u32(1002))
  test_check_eq_u32(clamp_u32(u32(20), u32(5), u32(10)), u32(10), u32(1003))
}

PropertyClampInvariants: (data: []u8): () {
  state: [1]TestChoices
  choices: [*]TestChoices = span(&state)
  low: u32 = test_range(choices, data, u32(0), u32(1000))
  high: u32 = test_range(choices, data, low, u32(2000))
  value: u32 = test_u32(choices, data)
  got: u32 = clamp_u32(value, low, high)

  test_check(got >= low && got <= high, u32(1010))
  test_check_eq_u32(clamp_u32(got, low, high), got, u32(1011))
  got == low ? { testing_classify(u32(1)) }
  got == high ? { testing_classify(u32(2)) }
}
```

## Preconditions, semantic traces, and fuzz targets

Use `test_assume(cond)` to discard inputs outside a precondition (a unit test
cannot discard), and `testing_trace(event_id, a, b)` to record structured
semantic events preserved in failure artifacts and strict replay:

```oak test
import(testing)

xor_mask: (b: u8, key: u8): u8 = b ^ key

PropertyXorRoundTrip: (data: []u8): () {
  state: [1]TestChoices
  choices: [*]TestChoices = span(&state)
  key: u8 = test_byte(choices, data)
  val: u8 = test_byte(choices, data)
  test_assume(key != u8(0))
  encoded: u8 = xor_mask(val, key)
  testing_trace(u32(1), u64(key), u64(encoded))
  test_check(xor_mask(encoded, key) == val, u32(2001))
}

FuzzBytesNonEmpty: (data: []u8): () {
  n: u32 = len(data)
  n > u32(0) ? {
    first: u8 = data[0]
    test_check((first ^ first) == u8(0), u32(2002))
  }
}
```

## Shrinking, replay artifacts, `--json`, and `--sanitize`

When a `Property`, `Fuzz`, or `Sim` test fails, the runner minimizes the input
tape by deleting chunks and lowering bytes while keeping the same failure
signature and recorded trace prefix. It saves the minimized failure atomically
under `testdata/oak/<TestName>/<digest>.json`, recording the seed, minimized
bytes, trace prefix, and native build fingerprint.

Because every case executes in an isolated native child process, assertions,
bounds traps, and sanitizer reports cannot crash the test runner itself:

```sh
# Discover tests (and count any theorems in *_test.oak files) without compiling.
oak test --list ./...

# Run all tests, or filter by regex with a custom case budget and seed.
oak test ./...
oak test --run '^Property' --runs 500 --seed 42 ./examples/testing

# Emit machine-readable JSON results (one object per test on stdout).
oak test --json ./...

# Instrument test binaries with AddressSanitizer + UndefinedBehaviorSanitizer.
oak test --sanitize ./...

# Strictly replay a saved failure artifact (checks build fingerprint and trace).
oak test --replay testdata/oak/PropertyClampInvariants/<digest>.json .
```

The standard library also includes composable testing packages
(`testing/property`, `testing/differential`, `testing/simulation`,
`testing/iotest`, `testing/emulation`) documented in
[110-testing.md](../spec/110-testing.md).

---

Previous: [Chapter 9: Modules and Packages](09-modules-and-packages.md) ·
Next: [Chapter 11: Proving and Protocols](11-proving-and-protocols.md)
