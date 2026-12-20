import Mathlib

/-!
Three-interval extension conditional core (part lean-031196e8732b).
Threshold implications and divisibility-size arithmetic; the eight-moment
estimates, scale transition and exact rational verifiers are explicit
unproved inputs. Conditional interface only.
-/

namespace CollatzConjecture.ThreeIntervalExtension

/-- Stronger threshold gives stronger conclusion range: `r > 1.446M`
implies `r > 1.44M` for `M ≥ 0`. -/
theorem threshold_mono {r M : ℝ} (hM : 0 ≤ M) (h : r > 1.446 * M) :
    r > 1.44 * M := by nlinarith

/-- The `e` lower bounds are ordered: `.10825M ≥ .10709M`. -/
theorem e_bound_mono {e M : ℝ} (hM : 0 ≤ M) (h : e ≥ 0.10825 * M) :
    e ≥ 0.10709 * M := by nlinarith

/-- Cap enlargement arithmetic: `1.447M` cap contains `1.446M` cap. -/
theorem cap_mono {x M : ℝ} (hM : 0 ≤ M) (h : x ≤ 1.446 * M) :
    x ≤ 1.447 * M := by nlinarith

/-- Divisibility size: `3^r ∣ X` with `X ≠ 0` gives `3^r ≤ |X|`. -/
theorem pow_three_le_abs {r : ℕ} {X : ℤ} (hdvd : 3 ^ r ∣ X) (hX : X ≠ 0) :
    (3 : ℤ) ^ r ≤ |X| := by
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    exact hX hk
  have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
  have hpos : (0 : ℤ) ≤ 3 ^ r := by positivity
  rw [hk, abs_mul]
  have habs : |(3 : ℤ) ^ r| = 3 ^ r := abs_of_nonneg hpos
  rw [habs]
  calc (3 : ℤ) ^ r = 3 ^ r * 1 := by ring
    _ ≤ 3 ^ r * |k| := by
        apply mul_le_mul_of_nonneg_left h1 hpos

/-- Exceptional-scale count fraction is a strict fraction of `X`. -/
theorem exceptional_lt {failures X : ℝ} (hX : 0 < X)
    (h : failures < 0.03645854 * X) : failures < X := by nlinarith

/-- Range arithmetic: `4M < 5.732M + 82` for `M ≥ 0`. -/
theorem range_nonempty {M : ℝ} (hM : 0 ≤ M) : 4 * M < 5.732 * M + 82 := by
  nlinarith

end CollatzConjecture.ThreeIntervalExtension
