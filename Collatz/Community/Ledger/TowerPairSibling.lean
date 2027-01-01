import Mathlib
import Collatz.Community.Ledger.TowerPairChain

/-!
# Tower jump through any sibling (n-402bbeffec, Theorem with general δ)

For the (2;1,4) tower `17 + 243k = 2^h w`, `E = h + 2`, and the sibling `U_δ = 2^a w - 1`
with `a + δ = E`, `1 ≤ a`, the peaks satisfy `3^E w - 1 = 3^δ (3^a w - 1) + (3^δ - 1)`. So if the
pair chain from `(δ, 3^δ - 1)` is absorbed within `b` steps, `4B - 1 = 39 + 576k` meets the
smaller `U_δ`: `T^(4+E+b)(4B-1) = T^(a+b)(U_δ)` and `0 < U_δ < 4B - 1`.
-/

namespace CollatzConjecture.TowerPairSibling

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm
open CollatzConjecture.TowerPairChain

theorem tower_jump_sibling {h w k a δ b : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (ha : 1 ≤ a) (hδ : 1 ≤ δ) (hE : a + δ = h + 2)
    (habs : (run b (3 ^ a * w - 1, 3 ^ (h + 2) * w - 1, δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0)) :
    shortcutStep^[4 + (h + 2) + b] (39 + 576 * k) = shortcutStep^[a + b] (2 ^ a * w - 1) ∧
    0 < 2 ^ a * w - 1 ∧ 2 ^ a * w - 1 < 39 + 576 * k := by
  have hP : 1 ≤ 3 ^ a * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQ : 1 ≤ 3 ^ (h + 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e3 : 3 ^ (h + 2) * w = 3 ^ δ * (3 ^ a * w) := by rw [← hE, pow_add]; ring
  have hz : ((3 ^ (h + 2) * w - 1 : ℕ) : ℤ) =
      3 ^ δ * ((3 ^ a * w - 1 : ℕ) : ℤ) + ((3 : ℤ) ^ δ - 1) := by
    push_cast [Nat.cast_sub hP, Nat.cast_sub hQ]
    have : ((3 ^ (h + 2) * w : ℕ) : ℤ) = 3 ^ δ * ((3 ^ a * w : ℕ) : ℤ) := by rw [e3]; push_cast; ring
    push_cast at this; rw [this]; ring
  have hmeet := absorb hz habs
  have hah : a ≤ h + 1 := by omega
  have hle : 2 ^ a * w ≤ 2 ^ (h + 1) * w :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hah)
  have h2a : 2 ≤ 2 ^ a * w := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    exact le_trans this (Nat.le_mul_of_pos_right _ hw)
  have e2 : 2 ^ (h + 1) * w = 2 * (2 ^ h * w) := by rw [pow_succ]; ring
  have e4 : 2 ^ (h + 2) * w = 4 * (2 ^ h * w) := by rw [pow_succ, pow_succ]; ring
  refine ⟨?_, by omega, by omega⟩
  have L : T^[4 + (h + 2) + b] (39 + 576 * k) = T^[b] (3 ^ (h + 2) * w - 1) := by
    rw [show 4 + (h + 2) + b = b + ((h + 2) + 4) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, four_steps,
      show 67 + 972 * k = 2 ^ (h + 2) * w - 1 by omega, odd_chain (h + 2) w hw]
  have R : T^[a + b] (2 ^ a * w - 1) = T^[b] (3 ^ a * w - 1) := by
    rw [show a + b = b + a by omega, Function.iterate_add_apply, odd_chain a w hw]
  rw [← UnequalClockBothPaid.T_eq, L, R]
  exact hmeet.symm

end CollatzConjecture.TowerPairSibling
