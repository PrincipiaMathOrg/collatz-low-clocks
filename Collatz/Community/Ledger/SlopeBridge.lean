import Mathlib
import Collatz.Community.Ledger.AgreementRunValuation

/-!
# Slope bridge for `AgreementRunValuation.SlopeNotPowThree`

Statement hygiene for `lean-11b0e2b0e353`: the landed file defines
`SlopeNotPowThree A B := ∀ o o', B * 3 ^ o - A * 3 ^ o' ≠ 0` and
comments that this is the precise elementary form of `A / B ∉ 3 ^ ℤ`.
This file proves that equivalence in `ℚ`, so the hypothesis used in
`coeff_valuation_bound` / `agreement_congruence_prescribes` is exactly
the slope condition stated in the delegate goal
(`rho = A / B` not in `3 ^ ℤ`), with no strengthening or weakening.
Only `B ≠ 0` is needed; oddness of `A, B` is not used.
-/

namespace AgreementRunValuation

/-- `SlopeNotPowThree A B` iff `A / B` is not an integer power of
three in `ℚ`. -/
theorem slopeNotPowThree_iff {A B : ℤ} (hB : B ≠ 0) :
    SlopeNotPowThree A B ↔ ∀ k : ℤ, (A : ℚ) / (B : ℚ) ≠ (3 : ℚ) ^ k := by
  constructor
  · intro h k hk
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
    by_cases hk0 : 0 ≤ k
    · -- A = B * 3 ^ k.natAbs, so coeff A B k.natAbs 0 = 0.
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = n := ⟨k.natAbs, by omega⟩
      apply h n 0
      unfold coeff
      have hA : (A : ℚ) = (B : ℚ) * (3 : ℚ) ^ n := by
        have hk' : (A : ℚ) / (B : ℚ) = (3 : ℚ) ^ n := by
          rw [← zpow_natCast, ← hn]
          exact hk
        rw [div_eq_iff hBq] at hk'
        rw [hk']
        ring
      have hAi : A = B * 3 ^ n := by
        have hcast : ((A : ℚ)) = ((B * 3 ^ n : ℤ) : ℚ) := by
          push_cast
          exact hA
        exact_mod_cast hcast
      rw [hAi]
      simp
    · -- A * 3 ^ (-k).natAbs = B, so coeff A B 0 (-k).natAbs = 0.
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -n := ⟨(-k).natAbs, by omega⟩
      apply h 0 n
      unfold coeff
      have hB' : (B : ℚ) = (A : ℚ) * (3 : ℚ) ^ n := by
        have h3 : (3 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        have hk' : (A : ℚ) / (B : ℚ) = ((3 : ℚ) ^ n)⁻¹ := by
          rw [← zpow_natCast, ← zpow_neg, ← hn]
          exact hk
        rw [div_eq_iff hBq] at hk'
        rw [hk', mul_comm ((3 : ℚ) ^ n)⁻¹ (B : ℚ), mul_assoc,
          inv_mul_cancel₀ h3, mul_one]
      have hBi : B = A * 3 ^ n := by
        have hcast : ((B : ℚ)) = ((A * 3 ^ n : ℤ) : ℚ) := by
          push_cast
          exact hB'
        exact_mod_cast hcast
      rw [hBi]
      simp
  · intro h o o' hcoeff
    apply h ((o : ℤ) - (o' : ℤ))
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
    have heq : B * 3 ^ o = A * 3 ^ o' := by
      have := hcoeff
      unfold coeff at this
      linarith [this]
    have heqq : (B : ℚ) * (3 : ℚ) ^ o = (A : ℚ) * (3 : ℚ) ^ o' := by
      have hcast : ((B * 3 ^ o : ℤ) : ℚ) = ((A * 3 ^ o' : ℤ) : ℚ) := by
        rw [heq]
      push_cast at hcast
      exact hcast
    have h3o' : (3 : ℚ) ^ o' ≠ 0 := pow_ne_zero o' (by norm_num)
    have hdiv : (A : ℚ) / (B : ℚ) = (3 : ℚ) ^ o / (3 : ℚ) ^ o' := by
      rw [div_eq_div_iff hBq h3o', mul_comm (A : ℚ) ((3 : ℚ) ^ o'),
        mul_comm ((3 : ℚ) ^ o) (B : ℚ)]
      rw [mul_comm ((3 : ℚ) ^ o') (A : ℚ)]
      exact heqq.symm
    rw [hdiv, ← zpow_natCast, ← zpow_natCast,
      ← zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0)]

#print axioms slopeNotPowThree_iff

end AgreementRunValuation
