"""Check the packaged WASI solver's verdicts, instruction fuel and guest memory."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import tempfile

import wasmtime


# Inputs are generated and answers independently checked by BenchmarkWASISAT.
# Fix the workload used for each budget even when the generator changes.
SAT_CASES = {
    "unit-chain": (10_300_000, "d44d93afe328209aaf28956c640abca2aba143b680baa7adfa5d9a0902adb31d"),
    "planted-3sat": (11_000_000, "45890efca18deafce797c3913b403f0f7040e776758cbe144c5eea7ab7417ab0"),
    "pigeonhole-7-into-6": (74_000_000, "3f2470a7844d39b4912948e996aa3434df69e63de94694ec2d5b32c420c8e5f1"),
    "pigeonhole-8-into-7": (975_000_000, "e7ad9525a4027799416071f15c58537a678855133704420ff5c313cbbbd2a202"),
    "pigeonhole-9-into-8": (16_100_000_000, "3cd4fd899c5ec1baeb34b6a57bf18f903bd7c43eebc49c34156679f8af82ad2f"),
}


def measure(engine, linker, module, frame, expected, argv, fuel, memory_limit, env=()):
    with tempfile.TemporaryDirectory() as temp, wasmtime.Store(engine) as store:
        output = Path(temp) / "output"
        wasi = wasmtime.WasiConfig()
        wasi.argv = argv
        wasi.env = list(env)
        wasi.stdin_file = str(frame)
        wasi.stdout_file = str(output)
        wasi.inherit_stderr()
        store.set_wasi(wasi)
        store.set_fuel(fuel)
        store.set_limits(memory_size=memory_limit)
        instance = linker.instantiate(store, module)
        exports = instance.exports(store)
        try:
            exports["_start"](store)
        except wasmtime.ExitTrap as error:
            if error.code:
                raise
        reply = output.read_bytes()
        matches = reply == expected if isinstance(expected, bytes) else expected.fullmatch(reply)
        if not matches:
            raise ValueError("solver output differs from the checked verdict or certificate")
        return {
            "fuel": fuel - store.get_fuel(),
            "fuel_limit": fuel,
            "guest_memory_bytes": exports["memory"].data_len(store),
            "guest_memory_limit": memory_limit,
        }


def counted_bytes(data):
    size = (len(data) + 3) // 4
    return [len(data), *struct.unpack(f"<{size}I", data.ljust(size * 4, b"\0"))]


def repeated_utf8_frame():
    # A run of one repeated byte is valid UTF-8 precisely for ASCII. Send
    # only Oak source, with enumeration disabled and no serialized problem.
    source = (
        b"repeated: (x: u8): Bool { bytes: [32]u8 = [32]u8{"
        + b", ".join([b"x"] * 32)
        + b"}; is_valid_utf8(view(&bytes)) }\n"
        + b"repeated_32: theorem (x: u8) { repeated(x) == (x <= u8(127)) }"
    )
    body = [0, 1, *counted_bytes(source), 0, *counted_bytes(b"repeated_32")]
    words = [1, 1, 4096, len(body), *body]
    return struct.pack(f"<{len(words)}I", *words)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("fixtures", type=Path)
    args = parser.parse_args()
    config = wasmtime.Config()
    config.consume_fuel = True
    engine = wasmtime.Engine(config)
    module = wasmtime.Module.from_file(engine, str(args.module))
    linker = wasmtime.Linker(engine)
    linker.define_wasi()
    for name, (fuel, digest) in SAT_CASES.items():
        frame = args.fixtures / (name + ".frame")
        if hashlib.sha256(frame.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{name}: benchmark input changed")
        expected = (args.fixtures / (name + ".out")).read_bytes()
        try:
            metrics = measure(
                engine, linker, module, frame, expected, ["solver", "sat"], fuel, 40 << 20
            )
        except Exception as error:
            raise RuntimeError(f"{name}: {error}") from error
        print(json.dumps({"case": name, "input_sha256": digest, **metrics}), flush=True)

    # A serialized worker needs only its BDD arena. The problem encodes a
    # one-bit constant true, one term and one root (asm/problem.go). The
    # enclosing stream has a single variable order and carries no source.
    problem = [1, 0, 1, 64, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]
    body = [0, 0, 1, len(problem), *problem, 0]
    words = [1, 1, 4096, len(body), *body]
    with tempfile.TemporaryDirectory() as temp:
        frame = Path(temp) / "constant-true.frame"
        frame.write_bytes(struct.pack(f"<{len(words)}I", *words))
        metrics = measure(
            engine, linker, module, frame, b"0 0 1 0 0\n", ["solver", "bdd"],
            250_000, 24 << 20, env=[("OAK_SOLVER_VARIANT", "0")],
        )
        print(json.dumps({"case": "serialized-constant-true", **metrics}), flush=True)

        frame = Path(temp) / "source-utf8.frame"
        frame.write_bytes(repeated_utf8_frame())
        # The proof must be affirmative, source-lowered and name its input.
        # The exact positive BDD node count may change with simplification.
        proof = re.compile(rb"0 0 [1-9][0-9]* 1 0 x\n")
        metrics = measure(
            engine, linker, module, frame, proof, ["solver", "bdd"],
            115_000_000, 80 << 20, env=[("OAK_SOLVER_VARIANT", "0")],
        )
        print(json.dumps({"case": "source-utf8-repeated-byte", **metrics}), flush=True)


if __name__ == "__main__":
    main()
