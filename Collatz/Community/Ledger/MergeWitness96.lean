import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 96` (length 752)

Witness from n-282aac8d84 (replayed from `a` in exact arithmetic:
both orbits reach the common endpoint at 752 steps, `o = o' = 475`,
prefix heights `3^(o_j) > 2^j` throughout), checked by `decide +kernel`,
fed into `MergeExtension.J_ge_W`:

* `J96_ge`: `W_{H-752} ≤ J_H(96)` for `H ≥ 752`.

The word-constant identity `c_b - c_b' = 96 * 3^475` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness4044` / `MergeWitness5256` / `MergeWitness72` / `MergeWitness92`.
-/

namespace CollatzConjecture.MergeWitness96

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 96` merging pair. -/
def a96 : ℕ :=
  15831090409363680932484776853406818006482685638649651304640378217292700920712209831383579745659656428135477322557902023897614887276516278061782173845827236935697334114993228113836917579678698830872310868217669537104731705343903

/-- Common value `T^752(a96) = T^752(a96 + 96)`. -/
def X96 : ℕ :=
  28678080641571044306117084797330912142037843858944286097415698182443446021677709171398215770455807364986283054148249704090985859227586865564031279807654054733021174980682030057828488936433389000502620990309379517901713521565532

theorem merge96 :
    shortcutStep^[752] a96 = X96 ∧ shortcutStep^[752] (a96 + 96) = X96 ∧
      odd 752 a96 = 475 ∧ odd 752 (a96 + 96) = 475 := by
  decide +kernel

theorem a96_mem : a96 ∈ A 752 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a96_add_mem : a96 + 96 ∈ A 752 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J96_ge {H : ℕ} (hH : 752 ≤ H) : W (H - 752) ≤ J H 96 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge96
  exact J_ge_W hH a96_mem a96_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness96
