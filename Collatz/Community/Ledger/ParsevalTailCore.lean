import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.ParsevalTailCore

/- Parseval orbit tail core for lean-97a9e429db0a.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem ratio_pos : (0:ℚ) < 9/16 := by norm_num
theorem ratio_lt_one : (9:ℚ)/16 < 1 := by norm_num
theorem geom_sum_bound (J : ℕ) :
    (∑ j ∈ Finset.range J, ((9:ℚ)/16)^j) ≤ 16/7 := by
  have h := geom_sum_eq (show ((9:ℚ)/16) ≠ 1 by norm_num) J
  rw [h]
  have hp : (0:ℚ) ≤ (9/16)^J := by positivity
  have heq : (((9:ℚ)/16)^J - 1) / ((9:ℚ)/16 - 1)
      = (16/7) * (1 - (9/16)^J) := by field_simp; ring
  rw [heq]
  nlinarith
theorem tail_sq {K J0 : ℕ} (hK : 0 ≤ (K:ℚ)) :
    (3 * K / 14) * ((9:ℚ)/16)^J0 ≤ (3 * K / 14) := by
  have h1 : ((9:ℚ)/16)^J0 ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0:ℚ) ≤ 3 * K / 14 := by positivity
  calc (3 * K / 14) * ((9:ℚ)/16)^J0 ≤ (3 * K / 14) * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = 3 * K / 14 := mul_one _
theorem decay_step {x : ℚ} (hx : 0 ≤ x) : (9:ℚ)/16 * x ≤ x := by
  nlinarith
theorem decay_two {x : ℚ} (hx : 0 ≤ x) : ((9:ℚ)/16)^2 * x ≤ x := by
  nlinarith [sq_nonneg x]
theorem cauchy_two {a b : ℚ} : (a + b)^2 ≤ 2 * (a^2 + b^2) := by
  nlinarith [sq_nonneg (a - b)]

end CollatzConjecture.ParsevalTailCore
