import Mathlib

namespace CollatzConjecture.CoarseFourierConcentration

open Finset Complex

/-- At the coarse frequency `1/4`, the Fourier character value at any
`n ≡ 3 (mod 4)` is exactly `-i`. -/
theorem pow_I_of_mod_four_eq_three {n : ℕ} (hn : n % 4 = 3) :
    Complex.I ^ n = -Complex.I := by
  have hdecomp : n = 4 * (n / 4) + 3 := by omega
  rw [hdecomp, pow_add, pow_mul]
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [pow_succ, pow_succ, pow_succ, pow_one, Complex.I_mul_I]
    norm_num
  rw [hI4, one_pow, one_mul]
  rw [pow_succ, pow_succ, pow_one, Complex.I_mul_I]
  norm_num

/-- The coarse-frequency Fourier sum over a finite set contained in the
residue class `3 mod 4` has all terms equal: the sum is `-i * |A|`. -/
theorem coarse_sum_eq (A : Finset ℕ) (hA : ∀ n ∈ A, n % 4 = 3) :
    (∑ n ∈ A, Complex.I ^ n) = -Complex.I * (A.card : ℂ) := by
  rw [Finset.sum_congr rfl (fun n hn => pow_I_of_mod_four_eq_three (hA n hn))]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Hence its magnitude is exactly `|A|`: maximal concentration, with no
cancellation at all. -/
theorem coarse_sum_norm_eq_card (A : Finset ℕ) (hA : ∀ n ∈ A, n % 4 = 3) :
    ‖∑ n ∈ A, Complex.I ^ n‖ = (A.card : ℝ) := by
  rw [coarse_sum_eq A hA, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_natCast]

/-- No unit-modulus weighting can exceed `|A|` in magnitude, so the coarse
frequency value above attains the absolute maximum. -/
theorem unit_sum_norm_le_card (A : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ n ∈ A, ‖f n‖ = 1) :
    ‖∑ n ∈ A, f n‖ ≤ (A.card : ℝ) := by
  calc ‖∑ n ∈ A, f n‖ ≤ ∑ n ∈ A, ‖f n‖ := norm_sum_le A f
    _ = ∑ _n ∈ A, (1 : ℝ) := Finset.sum_congr rfl hf
    _ = (A.card : ℝ) := by simp

/-- Counterexample form: for nonempty `A ⊆ {n | n % 4 = 3}`, no bound
`‖∑ n ∈ A, I^n‖ ≤ c * |A|` with `c < 1` can hold. Any generic
coarse-frequency cancellation/decay claim must exclude such residue-class
concentration by an extra hypothesis. -/
theorem no_cancellation_bound (A : Finset ℕ) (hA : ∀ n ∈ A, n % 4 = 3)
    (hne : A.Nonempty) {c : ℝ} (hc : c < 1) :
    ¬ ‖∑ n ∈ A, Complex.I ^ n‖ ≤ c * (A.card : ℝ) := by
  rw [coarse_sum_norm_eq_card A hA]
  have hcard : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  intro h
  have : (A.card : ℝ) < (A.card : ℝ) := by
    calc (A.card : ℝ) = 1 * (A.card : ℝ) := (one_mul _).symm
      _ > c * (A.card : ℝ) := by
          exact mul_lt_mul_of_pos_right hc hcard
      _ ≥ (A.card : ℝ) := h
  exact lt_irrefl _ this

end CollatzConjecture.CoarseFourierConcentration
