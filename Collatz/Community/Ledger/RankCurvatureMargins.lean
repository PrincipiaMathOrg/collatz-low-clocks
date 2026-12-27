import Mathlib

/-!
# Rank-curvature exact rational margins & convergents (n-f42a939630)

Formalizes the exact rational checks audited in `n-f42a939630` (part `m-8a80c252f9a7`,
refereeing `n-ca9a095d72`).
No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace RankCurvatureMargins

set_option exponentiation.threshold 2000 in

/-- Continued-fraction convergents of `log₂ 3` used in the sorted shift. -/
theorem cf_convergents_log2_3 :
    (2 : ℕ) ^ 1054 < 3 ^ 665 ∧
    (3 : ℕ) ^ 971 < 2 ^ 1539 ∧
    (665 : ℤ) * 485 - 306 * 1054 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Exact `p = 1` margin (`q = 75/106`, `u = 56306/100000`, `A = 75/31`). -/
theorem margin_p1_exact :
    let q : ℚ := 75 / 106
    let u : ℚ := 56306 / 100000
    let A : ℚ := 75 / 31
    1 - q - u / 2 - (383 / 100000) * (q - u / 2 + A) = 411660157 / 16430000000000 ∧
    (25 : ℚ) / 1000000 < 1 - q - u / 2 - (383 / 100000) * (q - u / 2 + A) := by
  dsimp only
  norm_num

/-- Exact alternate `p = 1` margin (`0.00404` coefficient). -/
theorem margin_p1_alt_exact :
    let q : ℚ := 75 / 106
    let u : ℚ := 56306 / 100000
    let A : ℚ := 75 / 31
    1 - q - u / 2 - (404 / 100000) * (A + u / 2) = 46231721 / 4107500000000 ∧
    (11 : ℚ) / 1000000 < 1 - q - u / 2 - (404 / 100000) * (A + u / 2) := by
  dsimp only
  norm_num

/-- Exact `(E)`-conditional margin (`0.03748` coefficient). -/
theorem margin_E_exact :
    let q : ℚ := 75 / 106
    let u : ℚ := 56306 / 100000
    let A : ℚ := 75 / 31
    1 - q - u / 3 - (3748 / 100000) * (A + 2 * u / 3) = 20282459 / 1026875000000 ∧
    (19 : ℚ) / 1000000 < 1 - q - u / 3 - (3748 / 100000) * (A + 2 * u / 3) := by
  dsimp only
  norm_num

/-- Exact `p > 1` exponent `21511 / 10275 > 2.09352 > 2.00383`. -/
theorem exponent_p_gt_one_exact :
    1 + 1 / (1 - ((31 : ℚ) / 106) ^ 2) = 21511 / 10275 ∧
    (209352 : ℚ) / 100000 < 21511 / 10275 ∧
    (200383 : ℚ) / 100000 < 209352 / 100000 := by
  norm_num

end RankCurvatureMargins
