import Mathlib
import Collatz.Community.Ledger.CarryLower

/-!
# Strict carry: the sign-sensitive lower bound

`strict`: if `x` has at least one odd step among its first `ℓ`, then
`3^J x < 2^ℓ T^ℓ x` (`J = oddCount ℓ x`): the carry `2^ℓ T^ℓ x - 3^J x` is strictly positive.
For `T'(y) = (3y-1)/2` the carry is strictly negative instead, so this is false for `3x - 1`.

`cycle_pow`: a periodic point `T^p x = x` with `K ≥ 1` odd steps per period has `3^K < 2^p`.
-/

namespace CollatzConjecture.StrictCarry


open CollatzConjecture.SignedPrefixGate

theorem strict : ∀ ℓ z : ℕ, 1 ≤ oddCount ℓ z →
    3 ^ oddCount ℓ z * z < 2 ^ ℓ * shortcutStep^[ℓ] z
  | 0, z, h => by simp [oddCount] at h
  | ℓ + 1, z, h => by
    rw [Function.iterate_succ_apply]
    rw [oddCount] at h ⊢
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · have he : Even z := Nat.even_iff.mpr hz
      have hs : shortcutStep z = z / 2 := TenHalvingMerger.step_of_even hz
      rw [if_pos he, zero_add, hs] at h ⊢
      have ih := strict ℓ (z / 2) h
      have h2 : z = 2 * (z / 2) := by omega
      generalize oddCount ℓ (z / 2) = J at ih ⊢
      generalize shortcutStep^[ℓ] (z / 2) = X at ih ⊢
      generalize z / 2 = q at ih h2
      subst h2
      rw [pow_succ]
      nlinarith [ih]
    · have hne : ¬ Even z := by rw [Nat.even_iff]; omega
      have hs : shortcutStep z = (3 * z + 1) / 2 := TenHalvingMerger.step_of_odd hz
      rw [if_neg hne, hs]
      have lo := CarryLower.lower ℓ ((3 * z + 1) / 2)
      have h2 : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
      generalize oddCount ℓ ((3 * z + 1) / 2) = J at lo ⊢
      generalize shortcutStep^[ℓ] ((3 * z + 1) / 2) = X at lo ⊢
      generalize (3 * z + 1) / 2 = Y at lo h2
      have hP : 1 ≤ 3 ^ J := Nat.one_le_pow _ _ (by norm_num)
      rw [add_comm 1 J, pow_succ, pow_succ]
      generalize 3 ^ J = P at lo hP ⊢
      have e : P * (2 * Y) = P * (3 * z + 1) := by rw [h2]
      nlinarith [lo, e, hP]

theorem cycle_pow {p x : ℕ} (hx : shortcutStep^[p] x = x) (hK : 1 ≤ oddCount p x) :
    3 ^ oddCount p x < 2 ^ p := by
  have h := strict p x hK
  rw [hx] at h
  exact Nat.lt_of_mul_lt_mul_right h

end CollatzConjecture.StrictCarry
