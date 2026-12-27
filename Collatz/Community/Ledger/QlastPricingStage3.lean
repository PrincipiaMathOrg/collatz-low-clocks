import Mathlib

/- [lean-b] lean-661d77adf1f0 stage3 abstract core (DRAFT, do not
   submit until chain1805 finishes).
   Pricing derivation algebra (n-9153e5f6f4): Ca > 2^(L-1) and
   Ca ≤ (3^oa - 2^oa)·2^(L-q-oa) with 2^(L-1) = 2^(q-1+oa)·X,
   X = 2^(L-q-oa) > 0 (exponent identity caller hypothesis) give
   2^(q-1)·2^oa + 2^oa < 3^oa, i.e. (3/2)^oa > 1 + 2^(q-1).
   Word/C(w) bounds are caller hypotheses: Gamma NOT established. -/

namespace QlastPricingStage3

/-- Cancel the common positive factor X from the two Ca bounds. -/
theorem pricing_cancel (q oa : ℕ) (Ca X : ℤ) (hX : 0 < X)
    (hlow : 2 ^ (q - 1 + oa) * X < Ca)
    (hup : Ca ≤ (3 ^ oa - 2 ^ oa) * X) :
    2 ^ (q - 1 + oa) < 3 ^ oa - 2 ^ oa := by
  have h := lt_of_lt_of_le hlow hup
  have hInt : (2 : ℤ) ^ (q - 1 + oa) < (3 : ℤ) ^ oa - (2 : ℤ) ^ oa := by
    by_contra hc
    push_neg at hc
    have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hX)
    linarith
  have hle : (2 : ℕ) ^ oa ≤ 3 ^ oa := Nat.pow_le_pow_left (by norm_num) oa
  have hcast : ((3 ^ oa - 2 ^ oa : ℕ) : ℤ) = (3 : ℤ) ^ oa - (2 : ℤ) ^ oa := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have hgoal : ((2 ^ (q - 1 + oa) : ℕ) : ℤ) < ((3 ^ oa - 2 ^ oa : ℕ) : ℤ) := by
    rw [hcast]; push_cast; exact hInt
  exact_mod_cast hgoal

/-- Pricing inequality in stage1 additive form. -/
theorem pricing_additive (q oa : ℕ) (Ca X : ℤ) (hX : 0 < X)
    (hlow : 2 ^ (q - 1 + oa) * X < Ca)
    (hup : Ca ≤ (3 ^ oa - 2 ^ oa) * X) :
    2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa := by
  have h := pricing_cancel q oa Ca X hX hlow hup
  rw [pow_add] at h
  have hle : (2 : ℕ) ^ oa ≤ 3 ^ oa := Nat.pow_le_pow_left (by norm_num) oa
  omega

end QlastPricingStage3
