import Mathlib

namespace CollatzConjecture.RestrictedCylinderDepthBound

/- Conditional core: restricted word-cylinder least source,
excursion cap `(x/w)^3 > (9/8)^D` bounding depth `D`.
Least-source and excursion-cap data are explicit hypotheses;
only the `(9/8)^D` growth bookkeeping is proved here. -/

theorem nine_eighths_pow_strictMono :
    StrictMono fun D : ℕ => (9 / 8 : ℚ) ^ D := by
  apply strictMono_nat_of_lt_succ
  intro D
  rw [pow_succ]
  have h : (0:ℚ) < (9 / 8) ^ D := by positivity
  nlinarith

theorem nine_eighths_pow_ge_one (D : ℕ) : (1:ℚ) ≤ (9 / 8) ^ D := by
  induction D with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [ih]

/-- Assembly: if the excursion ratio is capped by `C` and
`(x/w)^3 > (9/8)^D`, then `(9/8)^D < C`, so depth `D` is
bounded by any `D0` with `C ≤ (9/8)^D0`. Cap and least-source
inputs are hypotheses, not proved here. -/
theorem depth_bounded_of_cap {x w C : ℚ} {D D0 : ℕ}
    (hexc : (9 / 8 : ℚ) ^ D < (x / w) ^ 3)
    (hcap : (x / w) ^ 3 ≤ C)
    (hC : C ≤ (9 / 8 : ℚ) ^ D0) :
    D < D0 := by
  by_contra h
  push_neg at h
  have hmono : (9 / 8 : ℚ) ^ D0 ≤ (9 / 8) ^ D :=
    pow_le_pow_right₀ (by norm_num) h
  linarith

end CollatzConjecture.RestrictedCylinderDepthBound
