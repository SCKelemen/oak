"""Generate one scalar theorem reaching 1–256 mixed-arity helper functions."""

import argparse


def balanced_sum(terms):
    if len(terms) == 1:
        return terms[0]
    middle = len(terms) // 2
    return f"({balanced_sum(terms[:middle])} + {balanced_sum(terms[middle:])})"


def workload(count):
    definitions = []
    calls = []
    coefficient = 0
    constant = 0
    for i in range(count):
        arity = (1, 2, 0)[i % 3]
        parameters = ("", "x: u32", "x: u32, bias: u32")[arity]
        arguments = ("", "x", "x, u32(5)")[arity]
        body = ("", "x + ", "x + bias + ")[arity] + f"u32({i + 1})"
        definitions.append(f"helper{i}: ({parameters}): u32 = {body}")
        calls.append(f"helper{i}({arguments})")
        coefficient += int(arity > 0)
        constant += i + 1 + (5 if arity == 2 else 0)
    law = (f"packed_helpers_{count}: theorem (x: u32) = {balanced_sum(calls)}"
           f" == x * u32({coefficient}) + u32({constant})")
    return "\n".join([*definitions, law, ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    args = parser.parse_args()
    if not 1 <= args.count <= 256:
        parser.error("count must be in [1, 256]")
    print(workload(args.count), end="")
