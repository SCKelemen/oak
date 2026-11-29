"""Compare the fixed-width model with checked Oak, compiled C, and ARM64."""
import argparse
import json
import operator
import platform
import random
import shutil
import subprocess
import tempfile
from pathlib import Path


HERE = Path(__file__).resolve().parent
WIDE_TYPES = ("u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64")
NARROW_TYPES = ("u8", "u16", "u32", "u32")
OPS = {
    "+": operator.add, "-": operator.sub, "*": operator.mul,
    "&": operator.and_, "|": operator.or_, "^": operator.xor,
    "<<": operator.lshift, ">>": operator.rshift,
}


def generate(rng, depth, names, typ, narrow):
    width = int(typ[1:])
    mask = (1 << width) - 1
    leaf = not depth or (rng.random() < 0.2 if narrow else rng.randrange(8) == 0)
    if leaf:
        choose_name = rng.random() < 0.8 if narrow else rng.randrange(4) != 0
        if choose_name:
            return rng.choice(names)
        values = [0, 1, 3, mask >> 1, 1 << (width - 1), mask]
        if narrow:
            values = [0, 1, 2, 3, 7, 15, 31, mask, mask - 1, 1 << (width - 1)]
        return ("literal", rng.choice(values))
    if narrow:
        choices = ["+", "-", "*", "&", "|", "^", "<<", ">>", "if"]
    elif typ.startswith("u"):
        choices = ["+", "-", "*", "/", "%", "^", "&", "|", "if", "if", "<<", ">>"]
    else:
        choices = ["+", "-", "*", "/", "%", "if", "if", "^", "&", "|"]
    op = rng.choice(choices)
    if op == "if":
        a, b = rng.choice(names), rng.choice(names)
        return (op, a, b, generate(rng, depth - 1, names, typ, narrow),
                generate(rng, depth - 1, names, typ, narrow))
    a = generate(rng, depth - 1, names, typ, narrow)
    if op in ("<<", ">>"):
        b = ("literal", rng.randrange(width))
    elif op in ("/", "%"):
        b = ("literal", rng.choice([1, 2, 3, 7, mask, 1 << (width - 1)]))
    else:
        b = generate(rng, depth - 1, names, typ, narrow)
    return (op, a, b)


def oak(node, typ):
    if isinstance(node, str):
        return node
    op, *args = node
    unsigned = "u" + typ[1:]
    if op == "literal":
        literal = f"{unsigned}({args[0]})"
        return f"{typ}_bits_{unsigned}({literal})" if typ != unsigned else literal
    if op == "if":
        a, b, yes, no = args
        return f"(({a} < {b}) ? {oak(yes, typ)} | {oak(no, typ)})"
    a, b = (oak(child, typ) for child in args)
    if op in ("&", "|", "^") and typ != unsigned:
        a, b = (f"{unsigned}_bits_{typ}({v})" for v in (a, b))
        return f"{typ}_bits_{unsigned}(({a} {op} {b}))"
    return f"({a} {op} {b})"


def scalar(bits, typ):
    if typ.startswith("u"):
        return bits
    sign = 1 << (int(typ[1:]) - 1)
    return (bits ^ sign) - sign


def evaluate(node, values, typ):
    if isinstance(node, str):
        return values[node]
    op, *args = node
    if op == "literal":
        return args[0]
    if op == "if":
        a, b, yes, no = args
        branch = yes if scalar(values[a], typ) < scalar(values[b], typ) else no
        return evaluate(branch, values, typ)
    a, b = (evaluate(child, values, typ) for child in args)
    if op in ("/", "%"):
        a, b = scalar(a, typ), scalar(b, typ)
        quotient = abs(a) // abs(b)
        if (a < 0) != (b < 0):
            quotient = -quotient
        result = quotient if op == "/" else a - quotient * b
    else:
        result = OPS[op](a, b)
    return result & ((1 << int(typ[1:])) - 1)


def inputs(rng, width, narrow):
    if narrow:
        triples = [(0, 0, 0), (1, 1, 1), (0, 1, 0), (255, 256, 257),
                   (127, 128, 255), (2**32 - 1, 0, 1),
                   (2**31 - 1, 2**31, 2**32 - 1), (2**32 - 1,) * 3]
        bits, count = 32, 24
    else:
        sign, mask = 1 << (width - 1), (1 << width) - 1
        edges = [0, 1, 2, sign - 1, sign, mask - 1, mask, 2**32, 2**32 - 1, 2**63, 2**64 - 1]
        triples = [(n, edges[(i + 1) % len(edges)], edges[-1 - i]) for i, n in enumerate(edges)]
        triples.extend([(sign, mask, 0), (mask,) * 3, (sign,) * 3])
        bits, count = 64, 26
    triples.extend(tuple(rng.getrandbits(bits) for _ in range(3)) for _ in range(count))
    return triples


def make_batch(folder, seed, narrow):
    rng = random.Random(seed)
    carrier = 32 if narrow else 64
    shared = inputs(rng, carrier, True) if narrow else None
    sources, rows, declarations, calls = [], [], [], []
    for number, typ in enumerate(NARROW_TYPES if narrow else WIDE_TYPES):
        width = int(typ[1:])
        points = shared if narrow else inputs(rng, width, False)
        name = f"case{number}"
        names, definitions = ["a", "b", "c"], []
        body = [f"pub {name}: (x: u{carrier}, y: u{carrier}, z: u{carrier}): u{carrier} {{"]
        for local, param in zip(names, "xyz"):
            value = f"u{width}_trunc_u{carrier}({param})" if width < carrier else param
            if typ.startswith("i"):
                value = f"{typ}_bits_u{width}({value})"
            body.append(f"  {local}: {typ} = {value}")
        for local in ("v", "q", "r"):
            depth = 2 + rng.randrange(2) if narrow else rng.choice([2, 3])
            node = generate(rng, depth, names, typ, narrow)
            definitions.append((local, node))
            names.append(local)
            body.append(f"  {local}: {typ} = {oak(node, typ)}")
        result = f"u{width}_bits_{typ}(r)" if typ.startswith("i") else "r"
        sources.append("\n".join([*body, f"  u{carrier}({result})", "}\n"]))
        declarations.append(f"extern word oak_{name}(word, word, word);")
        for args in points:
            values = {key: value & ((1 << width) - 1) for key, value in zip("abc", args)}
            for local, node in definitions:
                values[local] = evaluate(node, values, typ)
            numbers = (*args, values["r"])
            rows.append("\t".join([name, *map(str, numbers)]))
            data = ", ".join(f"UINT{carrier}_C({value})" for value in numbers)
            calls.append(f"  {{oak_{name}, {data}}}")
    driver = [
        "#include <stdint.h>", "#include <stdio.h>", "#include <inttypes.h>",
        f"typedef uint{carrier}_t word;", *declarations,
        "static const struct { word (*fn)(word, word, word); word x, y, z, want; } rows[] = {",
        ",\n".join(calls), "};", "int main(void) {",
        "  for (unsigned i = 0; i < sizeof(rows) / sizeof(rows[0]); i++) {",
        "    word got = rows[i].fn(rows[i].x, rows[i].y, rows[i].z);",
        "    if (got != rows[i].want) {",
        '      printf("row %u expected %" PRIu64 " got %" PRIu64 "\\n", i, (uint64_t)rows[i].want, (uint64_t)got);',
        "      return 1;", "    }", "  }", '  puts("ok");', "  return 0;", "}", ""]
    (folder / "batch.oak").write_text("\n".join(sources))
    (folder / "cases.tsv").write_text("\n".join(rows) + "\n")
    (folder / "driver.c").write_text("\n".join(driver))
    return carrier


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("narrow", "wide"), default="wide")
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--batches", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True,
                        help="New JSONL output file; failing inputs are kept beside it.")
    args = parser.parse_args()
    if args.batches < 1:
        parser.error("--batches must be positive")
    if platform.machine().lower() not in ("arm64", "aarch64") or not shutil.which("clang"):
        parser.error("native execution needs an ARM64 host with clang")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    root = HERE.parents[1]
    with tempfile.TemporaryDirectory() as scratch, args.output.open("x") as output:
        driver = Path(scratch) / "check"
        subprocess.run(["go", "build", "-o", driver, "./tools/scalar_differential"], cwd=root, check=True)
        for seed in range(args.seed, args.seed + args.batches):
            folder = Path(scratch) / f"batch-{seed}"
            folder.mkdir()
            carrier = make_batch(folder, seed, args.profile == "narrow")
            try:
                run = subprocess.run([driver, str(carrier), folder], text=True, capture_output=True,
                                     timeout=600, check=True)
                info = json.loads(run.stdout)
            except (subprocess.SubprocessError, ValueError) as exc:
                info = {"error": str(exc), "stderr": str(getattr(exc, "stderr", ""))[-4000:]}
            print(json.dumps(dict(seed=seed, profile=args.profile, **info)), file=output, flush=True)
            if any(info.get(k) != "ok" for k in ("Check", "Interp", "C", "Native")):
                target = args.output.with_name(f"{args.output.name}.seed-{seed}")
                shutil.copytree(folder, target)
                raise SystemExit(f"seed {seed} failed. Inputs and driver retained at {target}")
            shutil.rmtree(folder)


if __name__ == "__main__":
    main()
