import Mathlib

/- Cap q thresholds (lean-3a5cd7537bd8, thinking-n): abstract
rational arithmetic with explicit L bounds (intended L=log2(3)-1,
not identified here). cap=15+16L, parent e>cap, child
e+d-L*q below 16 resp. 8 forces the stated q lower bounds for
d in {1,2,3,4}. Capped-census exactness / alpha_f / Gamma NOT
established; abstract only. -/

namespace CapQThresholds

/-- e > 15+16L and e+1-L*q < 16 force q >= 17. -/
theorem q_ge_17_of_lt16_d1 (L e : ℚ) (q : ℕ)
    (hL1 : 5849 / 10000 < L) (hL2 : L < 585 / 1000)
    (he : 15 + 16 * L < e) (he2 : e + 1 - L * (q : ℚ) < 16) :
    17 ≤ q := by
  by_contra h
  push_neg at h
  have hq : (q : ℚ) ≤ 16 := by exact_mod_cast Nat.le_of_lt_succ h
  have hLq : L * (q : ℚ) ≤ L * 16 :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

/-- e > 15+16L and e+2-L*q < 16 force q >= 18. -/
theorem q_ge_18_of_lt16_d2 (L e : ℚ) (q : ℕ)
    (hL1 : 5849 / 10000 < L) (hL2 : L < 585 / 1000)
    (he : 15 + 16 * L < e) (he2 : e + 2 - L * (q : ℚ) < 16) :
    18 ≤ q := by
  by_contra h
  push_neg at h
  have hq : (q : ℚ) ≤ 17 := by exact_mod_cast Nat.le_of_lt_succ h
  have hLq : L * (q : ℚ) ≤ L * 17 :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

/-- e > 15+16L and e+3-L*q < 16 force q >= 20. -/
theorem q_ge_20_of_lt16_d3 (L e : ℚ) (q : ℕ)
    (hL1 : 5849 / 10000 < L) (hL2 : L < 585 / 1000)
    (he : 15 + 16 * L < e) (he2 : e + 3 - L * (q : ℚ) < 16) :
    20 ≤ q := by
  by_contra h
  push_neg at h
  have hq : (q : ℚ) ≤ 19 := by exact_mod_cast Nat.le_of_lt_succ h
  have hLq : L * (q : ℚ) ≤ L * 19 :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

/-- e > 15+16L and e+4-L*q < 16 force q >= 22. -/
theorem q_ge_22_of_lt16_d4 (L e : ℚ) (q : ℕ)
    (hL1 : 5849 / 10000 < L) (hL2 : L < 585 / 1000)
    (he : 15 + 16 * L < e) (he2 : e + 4 - L * (q : ℚ) < 16) :
    22 ≤ q := by
  by_contra h
  push_neg at h
  have hq : (q : ℚ) ≤ 21 := by exact_mod_cast Nat.le_of_lt_succ h
  have hLq : L * (q : ℚ) ≤ L * 21 :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

/-- e > 15+16L and e+1-L*q < 8 force q >= 30. -/
theorem q_ge_30_of_lt8_d1 (L e : ℚ) (q : ℕ)
    (hL1 : 5849 / 10000 < L) (hL2 : L < 585 / 1000)
    (he : 15 + 16 * L < e) (he2 : e + 1 - L * (q : ℚ) < 8) :
    30 ≤ q := by
  by_contra h
  push_neg at h
  have hq : (q : ℚ) ≤ 29 := by exact_mod_cast Nat.le_of_lt_succ h
  have hLq : L * (q : ℚ) ≤ L * 29 :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

/-- e > 15+16L and e+2-L*q < 8 force q >= 32. -/
theorem q_ge_32_of_lt8_d2 (L e : ℚ) (q : ℕ)
    (hL1 : 5849 / 10000 < L) (hL2 : L < 585 / 1000)
    (he : 15 + 16 * L < e) (he2 : e + 2 - L * (q : ℚ) < 8) :
    32 ≤ q := by
  by_contra h
  push_neg at h
  have hq : (q : ℚ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ h
  have hLq : L * (q : ℚ) ≤ L * 31 :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

/-- e > 15+16L and e+3-L*q < 8 force q >= 34. -/
theorem q_ge_34_of_lt8_d3 (L e : ℚ) (q : ℕ)
    (hL1 : 5849 / 10000 < L) (hL2 : L < 585 / 1000)
    (he : 15 + 16 * L < e) (he2 : e + 3 - L * (q : ℚ) < 8) :
    34 ≤ q := by
  by_contra h
  push_neg at h
  have hq : (q : ℚ) ≤ 33 := by exact_mod_cast Nat.le_of_lt_succ h
  have hLq : L * (q : ℚ) ≤ L * 33 :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

/-- e > 15+16L and e+4-L*q < 8 force q >= 35. -/
theorem q_ge_35_of_lt8_d4 (L e : ℚ) (q : ℕ)
    (hL1 : 5849 / 10000 < L) (hL2 : L < 585 / 1000)
    (he : 15 + 16 * L < e) (he2 : e + 4 - L * (q : ℚ) < 8) :
    35 ≤ q := by
  by_contra h
  push_neg at h
  have hq : (q : ℚ) ≤ 34 := by exact_mod_cast Nat.le_of_lt_succ h
  have hLq : L * (q : ℚ) ≤ L * 34 :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

end CapQThresholds
