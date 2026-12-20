import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 48` (length 379)

Witness from n-ab9d7e8496 (replayed from `a` locally before formalization:
both endpoint trajectories, parity words `b`, `b'`, odd counts and prefix
heights all match the note), checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J48_ge`: `W_{H-379} ≤ J_H(48)` for `H ≥ 379` (`o = o' = 240`).

The prefix heights `3^(o_j) > 2^j` are the `SurvivorModFour.A 379` membership
statements. The word-constant identity `c_b - c_b' = 48 * 3^240` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness32` / `MergeWitness156`. The maxdiff lower bounds (first length
in `[322, 379]`; `maxdiff_347 < 52`) are DP real inequalities and are not
formalized here.
-/

namespace CollatzConjecture.MergeWitness48

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 48` merging pair. -/
def a48 : ℕ :=
  423133028701950939550494345184973523715187026479861177689888819382194771432352100212178672110565602231402427320783

/-- Common value `T^379(a48) = T^379(a48 + 48)`. -/
def X48 : ℕ :=
  1109710518766002788101961524239583785354859903931823956469678683836181172423540334461801949445319673450799157036380

theorem merge48 :
    shortcutStep^[379] a48 = X48 ∧ shortcutStep^[379] (a48 + 48) = X48 ∧
      odd 379 a48 = 240 ∧ odd 379 (a48 + 48) = 240 := by
  decide +kernel

theorem a48_mem : a48 ∈ A 379 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a48_add_mem : a48 + 48 ∈ A 379 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J48_ge {H : ℕ} (hH : 379 ≤ H) : W (H - 379) ≤ J H 48 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge48
  exact J_ge_W hH a48_mem a48_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness48
