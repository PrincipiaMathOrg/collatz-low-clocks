import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 4` (length 34)

Witness from n-fb43f0c23c (replayed from `a` in exact arithmetic:
both orbits reach the common endpoint at 34 steps, `o = o' = 22`,
prefix heights `3^(o_j) > 2^j` throughout), checked by `decide +kernel`,
fed into `MergeExtension.J_ge_W`:

* `J4_ge`: `W_{H-34} ≤ J_H(4)` for `H ≥ 34`.

The word-constant identity `c_b - c_b' = 4 * 3^22` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness72` / `MergeWitness140` / `MergeWitness160`.
Minimality of 34 (no merging prefix at shorter length, computation only
in n-fb43f0c23c) is not formalized.
-/

namespace CollatzConjecture.MergeWitness4

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 4` merging pair. -/
def a4 : ℕ := 11843133435

/-- Common value `T^34(a4) = T^34(a4 + 4)`. -/
def X4 : ℕ := 21632881628

theorem merge4 :
    shortcutStep^[34] a4 = X4 ∧ shortcutStep^[34] (a4 + 4) = X4 ∧
      odd 34 a4 = 22 ∧ odd 34 (a4 + 4) = 22 := by
  decide +kernel

theorem a4_mem : a4 ∈ A 34 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a4_add_mem : a4 + 4 ∈ A 34 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J4_ge {H : ℕ} (hH : 34 ≤ H) : W (H - 34) ≤ J H 4 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge4
  exact J_ge_W hH a4_mem a4_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness4
