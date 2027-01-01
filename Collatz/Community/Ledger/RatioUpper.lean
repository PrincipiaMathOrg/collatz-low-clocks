import Mathlib
import Collatz.Community.Ledger.StrictCarry

/-!
# Upper ratio bound: `2^ℓ T^ℓ x ≤ (3 + 1/N)^J x` along iterates `≥ N`

`ratio_upper`: if `N ≥ 1` and the first `ℓ` iterates of `x` are all `≥ N`, then
`2^ℓ T^ℓ x ≤ (3 + 1/N)^J x` with `J = oddCount ℓ x` (each odd step multiplies by
`(3 + 1/x_i)/2 ≤ (3 + 1/N)/2`). Sign-sensitive: for `3x - 1` the factor is `3 - 1/x_i`.

`cycle_upper`: a positive periodic point `T^p x = x` whose orbit stays `≥ N` satisfies
`2^p ≤ (3 + 1/N)^K`. With `StrictCarry.cycle_pow` (`3^K < 2^p`) this pins `p/K` into
`(log₂ 3, log₂ (3 + 1/N)]`; any verified bound "all `n < N` reach 1" supplies `N`.
-/

namespace CollatzConjecture.RatioUpper


open CollatzConjecture.SignedPrefixGate

theorem ratio_upper (N : ℕ) (hN : 1 ≤ N) : ∀ ℓ x : ℕ, (∀ i < ℓ, N ≤ shortcutStep^[i] x) →
    (2 : ℝ) ^ ℓ * (shortcutStep^[ℓ] x : ℝ) ≤ (3 + 1 / (N : ℝ)) ^ oddCount ℓ x * (x : ℝ)
  | 0, x, _ => by simp [oddCount]
  | ℓ + 1, x, h => by
    have ih := ratio_upper N hN ℓ (shortcutStep x) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have hx : N ≤ x := by simpa using h 0 (by omega)
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hxr : (N : ℝ) ≤ x := by exact_mod_cast hx
    have hlin : (3 : ℝ) * x + 1 ≤ (3 + 1 / (N : ℝ)) * x := by
      have : (1 : ℝ) ≤ x / N := by rw [le_div_iff₀ hNr]; linarith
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

theorem cycle_upper (N : ℕ) (hN : 1 ≤ N) {p x : ℕ} (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) (horb : ∀ i < p, N ≤ shortcutStep^[i] x) :
    (2 : ℝ) ^ p ≤ (3 + 1 / (N : ℝ)) ^ oddCount p x := by
  have h := ratio_upper N hN p x horb
  rw [hx] at h
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx0
  exact le_of_mul_le_mul_right h hxr

end CollatzConjecture.RatioUpper
