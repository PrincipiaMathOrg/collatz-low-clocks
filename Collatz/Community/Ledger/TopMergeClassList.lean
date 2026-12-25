import Mathlib

/-!
[lean-g] BACKUP do-not-submit until lean-1d92b3618f38 taken.
90 full mod-2048 top-merge classes (thinking-n run65 verify log):
41 lifted pairs from mod-1024 classes, 7 new singletons
252,336,632,856,1416,1420,1852, plus 1248 (the surviving lift of
224; 224 itself truncated in run65). List arithmetic only;
tree-leaf forcing NOT proved. Gamma NOT established.
-/

namespace CollatzConjecture.TopMergeClassList

def fullClasses : List ℕ :=
  [32, 48, 56, 80, 96, 144, 160, 176, 188, 208, 248, 252, 288, 304, 312,
   336, 352, 400, 416, 432, 480, 544, 560, 568, 572, 600, 608, 632, 656,
   672, 688, 700, 720, 736, 760, 800, 816, 824, 856, 864, 888, 912, 928,
   944, 992, 1056, 1072, 1080, 1104, 1120, 1168, 1184, 1200, 1212, 1232,
   1248, 1272, 1312, 1328, 1336, 1376, 1416, 1420, 1424, 1440, 1456,
   1504, 1568, 1584, 1592, 1596, 1624, 1632, 1680, 1696, 1712, 1724,
   1744, 1760, 1784, 1824, 1840, 1848, 1852, 1888, 1912, 1936, 1952,
   1968, 2016]

theorem fullClasses_length : fullClasses.length = 90 := by decide

theorem fullClasses_nodup : fullClasses.Nodup := by decide

theorem fullClasses_all_div_four :
    ∀ r ∈ fullClasses, 4 ∣ r ∧ r < 2048 := by decide

theorem new_classes_mem :
    252 ∈ fullClasses ∧ 336 ∈ fullClasses ∧ 632 ∈ fullClasses
    ∧ 856 ∈ fullClasses ∧ 1416 ∈ fullClasses ∧ 1420 ∈ fullClasses
    ∧ 1852 ∈ fullClasses ∧ 1248 ∈ fullClasses := by decide

/-- Density contribution of full classes alone: 90/1024 of even
residues mod 2048 (1024 even residues), below the run65 forced
density 3884795/33554432 which also counts partial classes. -/
theorem full_class_density_numeric :
    (90 : ℚ) / 1024 < 3884795 / 33554432 := by norm_num

/-- Generic lift: a property of residues mod 1024 that is invariant
under adding 1024 transfers between the two lifts mod 2048. -/
theorem lift_property {P : ℕ → Prop}
    (hinv : ∀ r, P (r + 1024) ↔ P r) (r : ℕ) :
    P r ∧ P (r + 1024) ↔ P r :=
  ⟨fun h => h.1, fun h => ⟨h, (hinv r).mpr h⟩⟩

/-- Congruence form: lifts agree mod 1024. -/
theorem lift_modEq (r : ℕ) : r + 1024 ≡ r [MOD 1024] := by
  rw [Nat.ModEq, Nat.add_mod_right]

end CollatzConjecture.TopMergeClassList
