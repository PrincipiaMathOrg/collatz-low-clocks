import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witnesses for `τ = 40` (length 324) and `τ = 44` (length 351)

Witnesses from n-23e1122ce3 and n-dc26754f37, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J40_ge`: `W_{H-324} ≤ J_H(40)` for `H ≥ 324` (`o = o' = 205`).
* `J44_ge`: `W_{H-351} ≤ J_H(44)` for `H ≥ 351` (`o = o' = 222`).

The maxdiff DP bounds (`maxdiff_267 < 40`, `maxdiff_293 < 44`, `maxdiff_321 < 48`) are not
formalized here.
-/

namespace CollatzConjecture.MergeWitness4044

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 40` merging pair. -/
def a40 : ℕ :=
  28408603473178065044293288485965084954874156020425644045509279593606360720798931040538541864828999

/-- Common value `T^324(a40) = T^324(a40 + 40)`. -/
def X40 : ℕ :=
  53652320141748121140824349286705811655461893600025576395135755945741304048424604402622430875135505

theorem merge40 :
    shortcutStep^[324] a40 = X40 ∧ shortcutStep^[324] (a40 + 40) = X40 ∧
      odd 324 a40 = 205 ∧ odd 324 (a40 + 40) = 205 := by
  decide +kernel

theorem a40_mem : a40 ∈ A 324 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a40_add_mem : a40 + 40 ∈ A 324 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J40_ge {H : ℕ} (hH : 324 ≤ H) : W (H - 324) ≤ J H 40 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge40
  exact J_ge_W hH a40_mem a40_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

/-- Seed of the `τ = 44` merging pair. -/
def a44 : ℕ :=
  1150089834462989462698223102747059439201760471023847902443881665648565734444261291394130163924841444001519

/-- Common value `T^351(a44) = T^351(a44 + 44)`. -/
def X44 : ℕ :=
  2089882332239830482366785627231596205575454030871693883241958703339215301137455981832562331206000014688337

theorem merge44 :
    shortcutStep^[351] a44 = X44 ∧ shortcutStep^[351] (a44 + 44) = X44 ∧
      odd 351 a44 = 222 ∧ odd 351 (a44 + 44) = 222 := by
  decide +kernel

theorem a44_mem : a44 ∈ A 351 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a44_add_mem : a44 + 44 ∈ A 351 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J44_ge {H : ℕ} (hH : 351 ≤ H) : W (H - 351) ≤ J H 44 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge44
  exact J_ge_W hH a44_mem a44_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness4044
