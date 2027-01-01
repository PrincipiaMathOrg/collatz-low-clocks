import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.SampledSumCore

/- Sampled sum block reduction core for lean-eb18520ef0e2.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem factor_value : (1:ℚ) / (1 - (3/4)^6) = 4096/3367 := by norm_num
theorem factor_gt_one : (1:ℚ) < 4096/3367 := by norm_num
theorem factor_lt_two : (4096:ℚ)/3367 < 2 := by norm_num
theorem block_step {s b : ℚ} (hb : 0 ≤ b)
    (h : s ≤ b + (729:ℚ)/4096 * s) :
    s ≤ 4096/3367 * b := by
  have : (3367:ℚ)/4096 * s ≤ b := by linarith
  have hpos : (0:ℚ) < 3367/4096 := by norm_num
  calc s = (4096/3367) * ((3367/4096) * s) := by ring
    _ ≤ (4096/3367) * b :=
        mul_le_mul_of_nonneg_left this (by norm_num)
theorem decay6 {x : ℚ} (hx : 0 ≤ x) : ((3:ℚ)/4)^6 * x ≤ x := by
  have h1 : ((3:ℚ)/4)^6 ≤ 1 := by norm_num
  calc ((3:ℚ)/4)^6 * x ≤ 1 * x :=
        mul_le_mul_of_nonneg_right h1 hx
    _ = x := one_mul x
theorem sup_mono {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  le_trans h1 h2

end CollatzConjecture.SampledSumCore
