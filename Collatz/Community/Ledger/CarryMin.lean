import Mathlib
import Collatz.Community.Ledger.StrictCarry

/-!
# Carry lower bound `3^J - 2^J` and the minimal-element bound for cycles

`carry_ge`: `3^J x + 3^J ≤ 2^ℓ T^ℓ x + 2^J` (`J = oddCount ℓ x`): the carry of any block is at least
`3^J - 2^J` (attained when all odd steps come first). Sign-sensitive: for `3x - 1` the carry is
negative.

`cycle_min`: a periodic point `T^p x = x` with `K` odd steps per period satisfies
`3^K + 3^K x ≤ 2^p x + 2^K`, i.e. `x ≥ (3^K - 2^K)/(2^p - 3^K)` (with `2^p > 3^K` from
`StrictCarry.cycle_pow`). This is the standard lower bound for the least element of a cycle.
-/

namespace CollatzConjecture.CarryMin


open CollatzConjecture.SignedPrefixGate

theorem carry_ge : ∀ ℓ z : ℕ,
    3 ^ oddCount ℓ z * z + 3 ^ oddCount ℓ z ≤ 2 ^ ℓ * shortcutStep^[ℓ] z + 2 ^ oddCount ℓ z
  | 0, z => by simp [oddCount]
  | ℓ + 1, z => by
    rw [Function.iterate_succ_apply, oddCount]
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · have he : Even z := Nat.even_iff.mpr hz
      have hs : shortcutStep z = z / 2 := TenHalvingMerger.step_of_even hz
      rw [if_pos he, zero_add, hs]
      have ih := carry_ge ℓ (z / 2)
      have h2 : z = 2 * (z / 2) := by omega
      have hpow : 2 ^ oddCount ℓ (z / 2) ≤ 3 ^ oddCount ℓ (z / 2) :=
        Nat.pow_le_pow_left (by norm_num) _
      generalize oddCount ℓ (z / 2) = J at ih hpow ⊢
      generalize shortcutStep^[ℓ] (z / 2) = X at ih ⊢
      generalize z / 2 = q at ih h2
      subst h2
      rw [pow_succ]
      generalize 3 ^ J = P at ih hpow ⊢
      generalize 2 ^ J = Q at ih hpow ⊢
      nlinarith [ih, hpow]
    · have hne : ¬ Even z := by rw [Nat.even_iff]; omega
      have hs : shortcutStep z = (3 * z + 1) / 2 := TenHalvingMerger.step_of_odd hz
      rw [if_neg hne, hs]
      have ih := carry_ge ℓ ((3 * z + 1) / 2)
      have h2 : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
      generalize oddCount ℓ ((3 * z + 1) / 2) = J at ih ⊢
      generalize shortcutStep^[ℓ] ((3 * z + 1) / 2) = X at ih ⊢
      generalize (3 * z + 1) / 2 = Y at ih h2
      rw [add_comm 1 J, pow_succ, pow_succ, pow_succ]
      generalize 3 ^ J = P at ih ⊢
      generalize 2 ^ J = Q at ih ⊢
      have e : P * (2 * Y) = P * (3 * z + 1) := by rw [h2]
      nlinarith [ih, e]

theorem cycle_min {p x : ℕ} (hx : shortcutStep^[p] x = x) :
    3 ^ oddCount p x + 3 ^ oddCount p x * x ≤ 2 ^ p * x + 2 ^ oddCount p x := by
  have h := carry_ge p x
  rw [hx] at h
  linarith

end CollatzConjecture.CarryMin
