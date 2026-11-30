"""Compile the two production BDD apply workers and compare every scheduler boundary."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def declarations(source):
    starts = list(re.finditer(r"^(\w+): ", source, re.MULTILINE))
    return {
        start[1]: source[start.start():end].split("\n//")[0].strip()
        for start, end in zip(starts, [s.start() for s in starts[1:]] + [len(source)])
    }


SHARED = """
Layout BDD_FALSE BDD_TRUE NONE OP_AND OP_OR OP_XOR FRAME_WORDS SELECT_SLOT_WORDS TERMINAL_VAR
STATE_COUNT STATE_EXCEEDED STATE_SELECTS STATE_MODE STATE_CLAUSES_USED STATE_CLAUSE_COUNT
STATE_CREATED STATE_SCHEDULED STATE_FUEL STATE_SP STATE_PAUSED STATE_RESULT STATE_CNF_MASK
layout_for next_pow2 hash3 clear_table_words solver_init_mode solver_init node_count exceeded
work_tick mk terminal_case cache_get cache_put push_frame
""".split()

# The external cancellation callback supplies the same flag in each run
# and counts every poll. The scheduler itself comes from the source files.
POLL = """
stream_cancelled: Bool = false
polls: u32 = 0
cancel_tick: (): Bool {
  polls = polls + u32(1)
  stream_cancelled
}
"""

CHECK = """
// Construct all 16 Boolean functions on two variables, indexed by truth table.
make_functions: (l: Layout, mem: [*]u32): [16]u32 {
  fs: [16]u32
  i: u32 = 0
  while i < u32(16) {
    lo: u32 = mk(l, mem, u32(1), i & u32(1), (i >> u32(2)) & u32(1))
    hi: u32 = mk(l, mem, u32(1), (i >> u32(1)) & u32(1), (i >> u32(3)) & u32(1))
    fs[i] = mk(l, mem, u32(0), lo, hi)
    i = i + u32(1)
  }
  fs
}

// Compare node and operation tables, all scheduler words, and live frame data.
observe: (l: Layout, old: []u32, new: []u32): Bool {
  ok: Bool = true
  i: u32 = 0
  while i < l.stack_at && ok {
    ok = old[i] == new[i]
    i = i + u32(1)
  }
  i = u32(0)
  while i < u32(16) && ok {
    ok = old[l.state_at + i] == new[l.state_at + i]
    i = i + u32(1)
  }
  frame: u32 = 0
  while frame < old[l.state_at + STATE_SP] && ok {
    f: u32 = l.stack_at + frame * FRAME_WORDS
    i = u32(0)
    while i < u32(7) && ok {
      ok = old[f+i] == new[f+i]
      i = i + u32(1)
    }
    old[f+u32(3)] == u32(2) ? {ok = ok && old[f+u32(7)] == new[f+u32(7)]} | { }
    frame = frame + u32(1)
  }
  ok
}

// Schedules 0–2 use unit, varying (including zero), and ample fuel.
// Schedules 3–12 cancel before transitions 0–9 when still active.
one: (l: Layout, op: u32, x: u32, y: u32, schedule: u32): Bool {
  old: [4096]u32
  new: [4096]u32
  solver_init(l, span(&old))
  solver_init(l, span(&new))
  fs: [16]u32 = make_functions(l, span(&old))
  gs: [16]u32 = make_functions(l, span(&new))
  expected: u32 = op == OP_AND ? {x & y} | {op == OP_OR ? {x | y} | {x ^ y}}
  old[l.state_at+STATE_SCHEDULED] = u32(1)
  new[l.state_at+STATE_SCHEDULED] = u32(1)
  ok: Bool = true
  done: Bool = false
  t: u32 = 0
  while !done && ok && t < u32(50) {
    fuel: u32 = schedule == u32(1) ? {t % u32(4)} | {schedule == u32(2) ? {u32(4096)} | {u32(1)}}
    old[l.state_at+STATE_FUEL] = fuel
    new[l.state_at+STATE_FUEL] = fuel
    old[l.state_at+STATE_PAUSED] = u32(0)
    new[l.state_at+STATE_PAUSED] = u32(0)
    stream_cancelled = schedule >= u32(3) && t == schedule - u32(3)
    polls = u32(0)
    a: u32 = reference(l, span(&old), op, fs[x], fs[y])
    count: u32 = polls
    polls = u32(0)
    b: u32 = bdd_apply(l, span(&new), op, gs[x], gs[y])
    ok = a == b && polls == count && observe(l, view(&old), view(&new))
    done = old[l.state_at+STATE_SP] == u32(0)
    (done && !stream_cancelled) ? {ok = ok && a == fs[expected] && b == gs[expected]} | { }
    t = t + u32(1)
  }
  stream_cancelled = false
  ok && done
}

main: (): i32 {
  ok: Bool = true
  l: Layout = layout_for(u32(16),u32(0))
  v: u32 = 0
  while v < u32(768) && ok {
    n: u32 = 0
    while n < u32(13) && ok {
      ok = one(l, v >> u32(8), (v >> u32(4)) & u32(15), v & u32(15), n)
      n = n + u32(1)
    }
    v = v + u32(1)
  }
  ok ? {i32(0)} | {i32(1)}
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--oak", default="oak")
    parser.add_argument("--native", action="store_true", help="select the new bdd_apply for Oak ARM64")
    args = parser.parse_args()
    old = declarations(args.before.read_text())
    new = declarations(args.after.read_text())
    for name in SHARED:
        if old[name] != new[name]:
            raise ValueError(f"{name} also changed")
    cnf = declarations((args.after.parent / "cnf.oak").read_text())
    parts = ["package main", cnf["CNF_INITIAL_SLOTS"], POLL, *(new[name] for name in SHARED),
             new["bdd_apply"], old["deliver"], old["bdd_apply"].replace("bdd_apply:", "reference:", 1), CHECK]
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "differential.oak"
        binary = Path(tmp) / "differential"
        source.write_text("\n\n".join(parts))
        flags = ["--native"] if args.native else []
        env = dict(os.environ, OAK_NATIVE_ONLY="bdd_apply") if args.native else os.environ
        subprocess.run([args.oak, "build", *flags, "-o", binary, source], check=True, env=env)
        subprocess.run([binary], check=True)
    print("768 binary-operation cases under 13 schedules agree at every observed boundary.")


if __name__ == "__main__":
    main()
