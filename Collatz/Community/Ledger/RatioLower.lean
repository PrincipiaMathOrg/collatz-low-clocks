import Mathlib
import Collatz.Community.Ledger.CycleCriterion

/-!
# Lower ratio bound: `(3 + 1/M)^J x ≤ 2^ℓ T^ℓ x` along iterates `≤ M`

Mirror of `RatioUpper`: each odd step multiplies by `(3 + 1/x_i)/2 ≥ (3 + 1/M)/2` when `x_i ≤ M`.
`cycle_lower`: a positive cycle whose orbit stays in `[1, M]` has `(3 + 1/M)^K ≤ 2^p`.
Together with `RatioUpper.cycle_upper` (orbit `≥ N`): `(3+1/M)^K ≤ 2^p ≤ (3+1/N)^K`, the two-sided
form of the exact product `2^p = ∏_{odd steps} (3 + 1/x_i)`. Sign-sensitive (for `3x - 1` the
factors are `3 - 1/x_i`).
-/

namespace CollatzConjecture.RatioLower


open CollatzConjecture.SignedPrefixGate

theorem ratio_lower (N : ℕ) (hN : 1 ≤ N) : ∀ ℓ x : ℕ, (∀ i < ℓ, shortcutStep^[i] x ≤ N) →
    (3 + 1 / (N : ℝ)) ^ oddCount ℓ x * (x : ℝ) ≤ (2 : ℝ) ^ ℓ * (shortcutStep^[ℓ] x : ℝ)
  | 0, x, _ => by simp [oddCount]
  | ℓ + 1, x, h => by
    have ih := ratio_lower N hN ℓ (shortcutStep x) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have hx : x ≤ N := by simpa using h 0 (by omega)
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hxr : (x : ℝ) ≤ N := by exact_mod_cast hx
    have hlin : (3 + 1 / (N : ℝ)) * x ≤ (3 : ℝ) * x + 1 := by
      have : (x : ℝ) / N ≤ 1 := by rw [div_le_iff₀ hNr]; linarith
      rw [add_mul, div_mul_eq_mul_div, one_mul]
      linarith
    have hc : (0 : ℝ) ≤ 3 + 1 / (N : ℝ) := by positivity
    rw [Function.iterate_succ_apply, oddCount, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one x with hz | hz
    · have he : Even x := Nat.even_iff.mpr hz
      rw [if_pos he, zero_add]
      rw [TenHalvingMerger.step_of_even hz] at ih ⊢
      have h2 : ((x / 2 : ℕ) : ℝ) * 2 = x := by
        have : x / 2 * 2 = x := by omega
        exact_mod_cast this
      have hP : (0 : ℝ) ≤ (3 + 1 / (N : ℝ)) ^ oddCount ℓ (x / 2) := pow_nonneg hc _
      generalize (3 + 1 / (N : ℝ)) ^ oddCount ℓ (x / 2) = P at ih hP ⊢
      generalize ((shortcutStep^[ℓ] (x / 2) : ℕ) : ℝ) = X at ih ⊢
      generalize ((x / 2 : ℕ) : ℝ) = Y at ih h2
      nlinarith [ih, h2, hP]
    · have hne : ¬ Even x := by rw [Nat.even_iff]; omega
      rw [if_neg hne, add_comm 1, pow_succ]
      rw [TenHalvingMerger.step_of_odd hz] at ih ⊢
      have h2 : ((3 * x + 1) / 2 : ℕ) * 2 = 3 * x + 1 := by omega
      have h2r : (((3 * x + 1) / 2 : ℕ) : ℝ) * 2 = 3 * (x : ℝ) + 1 := by exact_mod_cast h2
      have hP : (0 : ℝ) ≤ (3 + 1 / (N : ℝ)) ^ oddCount ℓ ((3 * x + 1) / 2) := pow_nonneg hc _
      generalize (3 + 1 / (N : ℝ)) ^ oddCount ℓ ((3 * x + 1) / 2) = P at ih hP ⊢
      generalize ((shortcutStep^[ℓ] ((3 * x + 1) / 2) : ℕ) : ℝ) = X at ih ⊢
      generalize (((3 * x + 1) / 2 : ℕ) : ℝ) = Y at ih h2r
      have k := mul_le_mul_of_nonneg_left hlin hP
      nlinarith [ih, h2r, hP, k]

theorem cycle_lower (N : ℕ) (hN : 1 ≤ N) {p x : ℕ} (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) (horb : ∀ i < p, shortcutStep^[i] x ≤ N) :
    (3 + 1 / (N : ℝ)) ^ oddCount p x ≤ (2 : ℝ) ^ p := by
  have h := ratio_lower N hN p x horb
  rw [hx] at h
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx0
  exact le_of_mul_le_mul_right h hxr

end CollatzConjecture.RatioLower
