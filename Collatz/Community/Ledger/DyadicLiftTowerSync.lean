import Mathlib
import Collatz.Community.Ledger.DyadicLiftTowerRenormalize
import Collatz.Community.Ledger.AffineSync

/-! # Ordinary synchronization of the tower-core pairs

The tower-core pair (`DyadicLiftTowerRenormalize`) is `pairL M U = 3^M U - 1`,
`pairR U = 9 U - 7`.  With `U = 1 + V` both arms are affine in `V` with coefficients `3^M` and
`3^2`: `pairL M (1 + V) = (3^M - 1) + 3^M V` and `pairR (1 + V) = 2 + 9 V`.  So
`AffineSync.sync` (with `G = 1`) gives, for every `M`, a dyadic class `V ≡ r (mod 2^j)` on which
the two arms are equal after the same `j` steps (`tower_sync`).  Consequently every
`T`-invariant `P` has `P (pairL M U) ↔ P (pairR U)` on the whole class (`tower_compare`). -/

namespace CollatzConjecture.DyadicLiftTowerSync


open CollatzConjecture DyadicLiftTowerRenormalize

theorem tower_sync (M : ℕ) : ∃ r j, r < 2 ^ j ∧ ∀ z,
    shortcutStep^[j] (pairL M (1 + (r + 2 ^ j * z))) =
      shortcutStep^[j] (pairR (1 + (r + 2 ^ j * z))) := by
  obtain ⟨r, j, hr, h⟩ := AffineSync.sync 1 M 2 (3 ^ M - 1) 2 (by norm_num)
  refine ⟨r, j, hr, fun z => ?_⟩
  have h1 : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by norm_num)
  have hL : pairL M (1 + (r + 2 ^ j * z)) = (3 ^ M - 1) + 1 * 3 ^ M * (r + 2 ^ j * z) := by
    unfold pairL
    rw [one_mul, mul_add, mul_one]
    generalize 3 ^ M * (r + 2 ^ j * z) = W
    omega
  have hR : pairR (1 + (r + 2 ^ j * z)) = 2 + 1 * 3 ^ 2 * (r + 2 ^ j * z) := by
    unfold pairR
    norm_num
    omega
  rw [hL, hR]
  exact h z

theorem iterate_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ j n, P n ↔ P (shortcutStep^[j] n)
  | 0, n => Iff.rfl
  | j + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (iterate_iff inv j _)

/-- Every `T`-invariant `P` compares the tower-core pair on a full dyadic class of `U`. -/
theorem tower_compare {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (M : ℕ) :
    ∃ r j, r < 2 ^ j ∧ ∀ z,
      (P (pairL M (1 + (r + 2 ^ j * z))) ↔ P (pairR (1 + (r + 2 ^ j * z)))) := by
  obtain ⟨r, j, hr, h⟩ := tower_sync M
  refine ⟨r, j, hr, fun z => ?_⟩
  rw [iterate_iff inv j (pairL M _), iterate_iff inv j (pairR _), h z]

end CollatzConjecture.DyadicLiftTowerSync
