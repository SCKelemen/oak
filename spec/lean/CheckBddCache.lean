import Oak.BddCache
import Lean

open Oak.CNFEmission Oak.BddCache

-- Eight allocated slots for a four-node diagram. All query edges name nodes
-- below the cap. The binary and ITE keys below hash to physical word 44.
private def layout := (layout_for 4 0 16).get!
private def zeroes : Array UInt32 := Array.replicate layout.total.toNat 0
private def binary := Key.binary 0 2 4
private def other := Key.binary 1 4 6
private def iteKey := Key.ite 6 4 2
private def restrictKey := Key.binary 3 2 3
private def put (m : Array UInt32) (k : Key) (r : UInt32) := ((publish layout m r 0 k).get!).2
private def get (m : Array UInt32) (k : Key) (flip : UInt32 := 0) := ((read layout m flip 0 k).get!).1

example : bdd_allocation_fits 4 0 1 16 = some true ∧ layout.cmask = 7 ∧
    binary.slot layout = 44 ∧ iteKey.slot layout = 44 ∧ other.slot layout ≠ 44 := by decide +kernel

-- Exercise both directions of the collision and a preserved third key.
private def m1 := put (put zeroes other 5) binary 4
private def m2 := put m1 iteKey 6
private def m3 := put m2 binary 2
example : get m1 binary = 4 ∧ get m1 iteKey = NONE ∧ get m2 binary = NONE ∧
    get m2 iteKey 1 = 7 ∧ get m3 iteKey = NONE ∧ get m3 binary = 2 ∧ get m3 other = 5 ∧
    (row m3 44).d = 6 := by decide +kernel

-- A restrict query collides with this normalized ITE in a different bucket.
example : restrictKey.slot layout = (Key.ite 2 4 6).slot layout ∧
    get (put zeroes restrictKey 4) (.ite 2 4 6) = NONE ∧
    get (put zeroes (.ite 2 4 6) 4) restrictKey = NONE := by decide +kernel

example : get zeroes (.binary 0 0 0) = 0 ∧ terminal_case 0 0 0 0 = some 0 ∧
    get zeroes binary = NONE ∧ get zeroes restrictKey = NONE ∧ get zeroes iteKey = NONE := by decide +kernel

-- Both bound assumptions exclude genuine aliases.
example : tag 1 0 = tag 0 0x10000000 ∧ restrict_cache_key 0 0 0 = restrict_cache_key 0x80000000 0 0 ∧
    restrict_cache_key 0x3fffffff 1 0 = some 0x7fffffff := by decide +kernel

run_cmd do
  for name in [``allocated, ``Geometry.edge, ``slot_bounds, ``tag_injective, ``restrict_key, ``restrict_distinct,
      ``matches_entry, ``read_eq, ``restrict_publish, ``publish_row, ``read_after_publish, ``cleared, ``empty_binary, ``empty_apply] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
