import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witnesses for `τ = 52` (length 417) and `τ = 56` (length 454)

Witnesses from n-d5a49cc941 and n-54fa544a25, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J52_ge`: `W_{H-417} ≤ J_H(52)` for `H ≥ 417` (`o = o' = 264`).
* `J56_ge`: `W_{H-454} ≤ J_H(56)` for `H ≥ 454` (`o = o' = 287`).

The maxdiff DP bounds (`maxdiff_347 < 52`, `maxdiff_373 < 56`) are not formalized here.
-/

namespace CollatzConjecture.MergeWitness5256

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 52` merging pair. -/
def a52 : ℕ :=
  90006100467264650104813158248143064274453102999875993329245197653043476751286313728973432572967815717149513646161963786198683

/-- Common value `T^417(a52) = T^417(a52 + 52)`. -/
def X52 : ℕ :=
  242535324033424858647214662241381409314305899594800690623019060594177133672198305716991191033633909459160317290815014522979238

theorem merge52 :
    shortcutStep^[417] a52 = X52 ∧ shortcutStep^[417] (a52 + 52) = X52 ∧
      odd 417 a52 = 264 ∧ odd 417 (a52 + 52) = 264 := by
  decide +kernel

theorem a52_mem : a52 ∈ A 417 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a52_add_mem : a52 + 52 ∈ A 417 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J52_ge {H : ℕ} (hH : 417 ≤ H) : W (H - 417) ≤ J H 52 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge52
  exact J_ge_W hH a52_mem a52_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

/-- Seed of the `τ = 56` merging pair. -/
def a56 : ℕ :=
  4735037491994693901340340328941195496483181488043143207103785852696148716372165077285634748371576584006036545097065936877138541782657863

/-- Common value `T^454(a56) = T^454(a56 + 56)`. -/
def X56 : ℕ :=
  8739880512146810280589723073035682233896384543674675633811365668079747115029345088284678486999290160093386606203677743247132435680333022

theorem merge56 :
    shortcutStep^[454] a56 = X56 ∧ shortcutStep^[454] (a56 + 56) = X56 ∧
      odd 454 a56 = 287 ∧ odd 454 (a56 + 56) = 287 := by
  decide +kernel

theorem a56_mem : a56 ∈ A 454 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a56_add_mem : a56 + 56 ∈ A 454 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J56_ge {H : ℕ} (hH : 454 ≤ H) : W (H - 454) ≤ J H 56 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge56
  exact J_ge_W hH a56_mem a56_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness5256
