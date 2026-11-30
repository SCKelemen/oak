"""Check the phase-zero binary fold and cofactor selection against their reference rules."""

import argparse
from pathlib import Path
import subprocess
import tempfile
import textwrap

from bdd_apply_return_check import declarations


# Independent reference for the two Shannon cofactors at the lower variable.
REFERENCE = """  v: u32 = vy < vx ? { vy } | { vx }
  xl: u32 = vx == v ? { mem[l.low_at + nx] ^ px } | { cx }
  xh: u32 = vx == v ? { mem[l.high_at + nx] ^ px } | { cx }
  yl: u32 = vy == v ? { mem[l.low_at + ny] ^ py } | { cy }
  yh: u32 = vy == v ? { mem[l.high_at + ny] ^ py } | { cy }"""


def part(body, start, end):
    if body.count(start) != 1 or body.count(end) != 1:
        raise ValueError(f"expected a unique region from {start!r} to {end!r}")
    return textwrap.dedent(body[body.index(start):body.index(end)]).strip()


def project(source, baseline):
    decls = declarations(source)
    apply = decls["bdd_apply"]
    fold = part(apply, "        t: u32 =", "        t != NONE")
    prefix = part(apply, "            nx: u32 =", "            v: u32 =")
    selection = part(apply, "            v: u32 =", "            mem[f + u32(1)] = cx")
    if baseline:
        old = declarations(baseline)["bdd_apply"]
        if part(old, "        t: u32 =", "        t != NONE") != "t: u32 = terminal_case(op, x, y)":
            raise ValueError("unexpected baseline fold")
        if (part(old, "            nx: u32 =", "            v: u32 =") != prefix
                or part(old, "            v: u32 =", "            mem[f + u32(1)] = cx") != textwrap.dedent(REFERENCE)):
            raise ValueError("unexpected baseline cofactor selection")
    funcs = [decls[name] for name in ("Layout", "OP_AND", "OP_OR", "BDD_FALSE", "BDD_TRUE", "NONE", "terminal_case")]
    funcs.append("fold: (op: u32, x: u32, y: u32): u32 {\n" + fold + "\n  t\n}")
    funcs.append("Edges: type = struct { v: u32, xl: u32, xh: u32, yl: u32, yh: u32 }")
    for name, body in [("prior", REFERENCE), ("current", selection)]:
        funcs.append(name + ": (l: Layout, mem: [*]u32, cx: u32, cy: u32): Edges {\n"
                     + prefix + "\n" + body + "\n  Edges { v: v, xl: xl, xh: xh, yl: yl, yh: yh }\n}")
    return "\n\n".join([*funcs, "main: (): i32 = 0"]) + "\n"


PROOF = """
open PhaseZero

theorem fold_eq (op x y : UInt32) (fuel : Nat) :
    fold op x y fuel = terminal_case op x y fuel := by
  by_cases regular : (1 < x ∧ 1 < y) ∧ 1 < (x ^^^ y)
  · obtain ⟨⟨hx, hy⟩, hd⟩ := regular
    have x0 : x ≠ 0 := by rintro rfl; exact (by decide : ¬(1 : UInt32) < 0) hx
    have x1 : x ≠ 1 := by rintro rfl; exact (by decide : ¬(1 : UInt32) < 1) hx
    have y0 : y ≠ 0 := by rintro rfl; exact (by decide : ¬(1 : UInt32) < 0) hy
    have y1 : y ≠ 1 := by rintro rfl; exact (by decide : ¬(1 : UInt32) < 1) hy
    have diff : x ≠ y := by rintro rfl; simp at hd
    have flip : x ≠ y ^^^ 1 := by
      rintro rfl
      rw [UInt32.xor_comm y 1, UInt32.xor_assoc] at hd
      simp at hd
    simp [fold, terminal_case, BDD_TRUE, BDD_FALSE, hx, hy, hd, x0, x1, y0, y1, diff, flip]
  · have guardFalse : (decide (1 < x) && decide (1 < y) && decide (1 < (x ^^^ y))) = false := by
      cases h : (decide (1 < x) && decide (1 < y) && decide (1 < (x ^^^ y))) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact (regular h).elim
    simp [fold, BDD_TRUE, guardFalse, terminal_case]


theorem cofactors_eq (l : Layout) (mem : Array UInt32) (cx cy : UInt32) (fuel : Nat) :
    current l mem cx cy fuel = prior l mem cx cy fuel := by
  unfold current prior
  dsimp only
  generalize mem.getD (l.var_at + (cx >>> (1 : UInt32))).toNat 0 = vx
  generalize mem.getD (l.var_at + (cy >>> (1 : UInt32))).toNat 0 = vy
  by_cases h : vx = vy
  · subst vy; simp
  · have neNat : vx.toNat ≠ vy.toNat := fun eq => h (UInt32.toNat_inj.mp eq)
    by_cases order : vx < vy
    · have lr : vx ≤ vy := by simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at order ⊢; omega
      have rl : ¬vy ≤ vx := by simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at order ⊢; omega
      have back : ¬vy < vx := by simp only [UInt32.lt_iff_toNat_lt] at order ⊢; omega
      simp [lr, rl, back, Ne.symm h]
    · have rl : vy ≤ vx := by simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at order ⊢; omega
      have lr : ¬vx ≤ vy := by simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at order ⊢; omega
      have back : vy < vx := by simp only [UInt32.lt_iff_toNat_lt] at order ⊢; omega
      simp [lr, rl, back, h]


run_cmd do
  for name in [``fold_eq, ``cofactors_eq] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {name}"

#print axioms fold_eq
#print axioms cofactors_eq
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bdd", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--oak", default="oak")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        source = path / "phase.oak"
        lean = path / "PhaseZero.lean"
        source.write_text(project(args.bdd.read_text(), args.baseline.read_text() if args.baseline else None))
        subprocess.run([args.oak, "build", "--lean", lean, "--lean-namespace", "PhaseZero",
                        "-o", path / "phase.c", source], check=True)
        lean.write_text("import Lean\n" + lean.read_text() + PROOF)
        cwd = Path(__file__).resolve().parents[2] / "spec/lean"
        subprocess.run(["lean", lean], cwd=cwd, check=True)


if __name__ == "__main__":
    main()
