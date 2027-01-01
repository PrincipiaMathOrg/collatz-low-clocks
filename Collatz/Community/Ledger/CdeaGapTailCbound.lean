import Mathlib
import Collatz.Community.Ledger.CdeaGapTailRatio

/-! [lean-c] Stage5 for lean-febf58d527c2: DM tail from a lower
bound clo <= c (finite-box t=d-a ranges per delta), and exact
tail exponents at the delta=4..9 thresholds.
Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem gapM_nonneg_of_cbound {a d s : ℕ} {c clo : ℝ} (ha : 1 ≤ a)
    (hclo : 0 < clo) (hc : clo ≤ c) (had : a ≤ d)
    (h : (clo + 2) / clo ≤ (3 / 2 : ℝ) ^ (d - a)) :
    0 ≤ gapM ((1 / 2) ^ a) ((3 / 2) ^ d) ((3 / 2) ^ s) ((3 / 2) ^ a) c := by
  apply gapM_nonneg_of_ratio ha (lt_of_lt_of_le hclo hc)
  have h' : clo + 2 ≤ (3 / 2 : ℝ) ^ (d - a) * clo :=
    (div_le_iff₀ hclo).mp h
  have hT : (1 : ℝ) ≤ (3 / 2) ^ (d - a) := by
    calc (1 : ℝ) = 1 ^ (d - a) := (one_pow _).symm
      _ ≤ (3 / 2) ^ (d - a) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hmain : c + 2 ≤ c * (3 / 2 : ℝ) ^ (d - a) := by
    nlinarith [h', mul_le_mul_of_nonneg_right hc
      (sub_nonneg.mpr hT)]
  have hpow : (3 / 2 : ℝ) ^ d = (3 / 2) ^ a * (3 / 2) ^ (d - a) := by
    have h2 := pow_add (3 / 2 : ℝ) a (d - a)
    rw [Nat.add_sub_cancel' had] at h2
    exact h2
  have hP : (0 : ℝ) ≤ (3 / 2) ^ a := by positivity
  calc (c + 2) * (3 / 2 : ℝ) ^ a
      ≤ (c * (3 / 2) ^ (d - a)) * (3 / 2) ^ a :=
        mul_le_mul_of_nonneg_right hmain hP
    _ = c * (3 / 2) ^ d := by rw [hpow]; ring

theorem tail_exponents_thr4_9 :
    ((1193954 : ℝ) / 66903183 + 2) / (1193954 / 66903183)
        ≤ (3 / 2) ^ 12 ∧
    ((8192 : ℝ) / 949221 + 2) / (8192 / 949221) ≤ (3 / 2) ^ 14 ∧
    ((32768 : ℝ) / 8579853 + 2) / (32768 / 8579853) ≤ (3 / 2) ^ 16 ∧
    ((131072 : ℝ) / 77366133 + 2) / (131072 / 77366133)
        ≤ (3 / 2) ^ 18 ∧
    ((2592958390 : ℝ) / 2377941263397 + 2)
        / (2592958390 / 2377941263397) ≤ (3 / 2) ^ 19 ∧
    ((5242880 : ℝ) / 10455634611 + 2) / (5242880 / 10455634611)
        ≤ (3 / 2) ^ 21 := by
  norm_num

end CollatzConjecture.CdeaGap
