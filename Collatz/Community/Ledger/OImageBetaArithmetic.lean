import Mathlib

/-!
Abstract O-image beta' arithmetic from n-f5702395de (6a1c), using the
parameter formulas and constraints stated there.  This file does not prove
reachability, the F_n invariant, or StepOnS; it formalizes only the
per-class rational arithmetic and attained parameter minima.
-/

namespace OImageBetaArithmetic

private lemma inv_mul_pow_le {C : ℝ} (hC : 0 < C) (k : ℕ) :
    1 / (C * (2 : ℝ) ^ k) ≤ 1 / C := by
  apply one_div_le_one_div_of_le hC
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  calc C = C * 1 := by ring
    _ ≤ C * (2 : ℝ) ^ k := by exact mul_le_mul_of_nonneg_left h hC.le

private lemma inv_mul_pow_pos {C : ℝ} (hC : 0 < C) (k : ℕ) :
    0 < 1 / (C * (2 : ℝ) ^ k) := by positivity

/-- n2 formula is always strictly above `1/32`. -/
theorem n2_gt (i : ℕ) :
    (1 : ℝ) / 32 < 1 / 32 + 1 / (3 * (2 : ℝ) ^ (i + 5)) := by
  have h : 0 < 1 / (3 * (2 : ℝ) ^ (i + 5)) := by positivity
  linarith

/-- n2, a1 case `i = 1`: attained minimum `7/192`. -/
theorem n2_a1_eq :
    (1 : ℝ) / 32 + 1 / (3 * (2 : ℝ) ^ (1 + 5)) = 7 / 192 := by norm_num

/-- n1, a3 case `t = 1`: beta' is exactly `1/24`. -/
theorem n1_a3_eq (i : ℕ) :
    (1 : ℝ) / 24 - ((2 : ℝ) ^ (1 - 1) - 1) / (3 * (2 : ℝ) ^ (i + 3)) = 1 / 24 := by
  norm_num

/-- n1, a1 case `t = 2`, `i ≥ 3`: beta' at least `7/192`. -/
theorem n1_a1_ge {i : ℕ} (hi : 3 ≤ i) :
    (7 : ℝ) / 192 ≤
      1 / 24 - ((2 : ℝ) ^ (2 - 1) - 1) / (3 * (2 : ℝ) ^ (i + 3)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h : 1 / (3 * (2 : ℝ) ^ (3 + k + 3)) ≤ 1 / 192 := by
    have h1 : (3 : ℝ) * (2 : ℝ) ^ (3 + k + 3) = 192 * (2 : ℝ) ^ k := by
      rw [pow_add, pow_add]; ring
    rw [h1]
    exact inv_mul_pow_le (by norm_num) k
  norm_num at h ⊢
  linarith

/-- n1, a5 case `t ≥ 3`, `i ≥ t + 1` (i.e. `p = i - t ≥ 1`):
beta' is strictly above `1/32`. -/
theorem n1_a5_gt {t i : ℕ} (ht : 3 ≤ t) (hi : t + 1 ≤ i) :
    (1 : ℝ) / 32 <
      1 / 24 - ((2 : ℝ) ^ (t - 1) - 1) / (3 * (2 : ℝ) ^ (i + 3)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  -- t = 3 + k, i = (3 + k) + 1 + m
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 + k) := by positivity
  have hfrac : ((2 : ℝ) ^ (3 + k - 1) - 1) / (3 * (2 : ℝ) ^ (3 + k + 1 + m + 3)) < 1 / 96 := by
    have e1 : (3 + k - 1 : ℕ) = 2 + k := by omega
    have e2 : (3 : ℝ) * (2 : ℝ) ^ (3 + k + 1 + m + 3) = 96 * (2 : ℝ) ^ (2 + k) * (2 : ℝ) ^ m := by
      rw [show 3 + k + 1 + m + 3 = (2 + k) + (m + 5) by omega, pow_add, pow_add]
      ring
    rw [e1, e2]
    have hm : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 96 * (2 : ℝ) ^ (2 + k) * (2 : ℝ) ^ m)]
    have : (2 : ℝ) ^ (2 + k) - 1 < (2 : ℝ) ^ (2 + k) := by linarith
    calc (2 : ℝ) ^ (2 + k) - 1 < (2 : ℝ) ^ (2 + k) := this
      _ ≤ (1 / 96) * (96 * (2 : ℝ) ^ (2 + k) * (2 : ℝ) ^ m) := by
          rw [show (1 / 96 : ℝ) * (96 * (2 : ℝ) ^ (2 + k) * (2 : ℝ) ^ m)
              = (2 : ℝ) ^ (2 + k) * (2 : ℝ) ^ m by ring]
          exact le_mul_of_one_le_right hpow.le hm
  linarith

/-- n0, a7 case `i ≥ 11`: beta' at least `341/6144`. -/
theorem n0_a7_ge {i : ℕ} (hi : 11 ≤ i) :
    (341 : ℝ) / 6144 ≤ 1 / 18 - 1 / (9 * (2 : ℝ) ^ i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h : 1 / (9 * (2 : ℝ) ^ (11 + k)) ≤ 1 / 18432 := by
    have h1 : (9 : ℝ) * (2 : ℝ) ^ (11 + k) = 18432 * (2 : ℝ) ^ k := by
      rw [pow_add]; norm_num; ring
    rw [h1]
    exact inv_mul_pow_le (by norm_num) k
  norm_num at h ⊢
  linarith

/-- n0, a3 case `p ≥ 1`: beta' at least `1/24`. -/
theorem n0_a3_ge {p : ℕ} (hp : 1 ≤ p) :
    (1 : ℝ) / 24 ≤ 1 / 18 - (1 / 36) / (2 : ℝ) ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h : (1 / 36 : ℝ) / (2 : ℝ) ^ (1 + k) ≤ 1 / 72 := by
    have h1 : (1 / 36 : ℝ) / (2 : ℝ) ^ (1 + k) = 1 / (72 * (2 : ℝ) ^ k) := by
      rw [pow_add]; field_simp; ring
    rw [h1]
    exact inv_mul_pow_le (by norm_num) k
  norm_num at h ⊢
  linarith

/-- n0, a1 case `p ≥ 1`, `i ≥ 5`: beta' at least `7/192`
(attained at the parameter values `p = 1`, `i = 5`). -/
theorem n0_a1_ge {p i : ℕ} (hp : 1 ≤ p) (hi : 5 ≤ i) :
    (7 : ℝ) / 192 ≤
      1 / 18 - 1 / (9 * (2 : ℝ) ^ (p + 2)) - 1 / (3 * (2 : ℝ) ^ (i + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h1 : 1 / (9 * (2 : ℝ) ^ (1 + k + 2)) ≤ 1 / 72 := by
    have e : (9 : ℝ) * (2 : ℝ) ^ (1 + k + 2) = 72 * (2 : ℝ) ^ k := by
      rw [show 1 + k + 2 = 3 + k by omega, pow_add]; norm_num; ring
    rw [e]; exact inv_mul_pow_le (by norm_num) k
  have h2 : 1 / (3 * (2 : ℝ) ^ (5 + m + 1)) ≤ 1 / 192 := by
    have e : (3 : ℝ) * (2 : ℝ) ^ (5 + m + 1) = 192 * (2 : ℝ) ^ m := by
      rw [show 5 + m + 1 = 6 + m by omega, pow_add]; norm_num; ring
    rw [e]; exact inv_mul_pow_le (by norm_num) m
  norm_num at h1 h2 ⊢
  linarith

theorem n0_a1_attained :
    (1 : ℝ) / 18 - 1 / (9 * (2 : ℝ) ^ (1 + 2)) - 1 / (3 * (2 : ℝ) ^ (5 + 1))
      = 7 / 192 := by norm_num

/-- n0, a5 case `p ≥ 3`, `q ≥ 2`: beta' strictly above `3/64`. -/
theorem n0_a5_p_ge_three_gt {p q i : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q) :
    (3 : ℝ) / 64 <
      1 / 18 + 1 / (3 * (2 : ℝ) ^ (i + 1)) - 1 / (9 * (2 : ℝ) ^ (p + 2))
        - 1 / (3 * (2 : ℝ) ^ (p + q + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hpos : (0:ℝ) < ((2 : ℝ) ^ (i + 1))⁻¹ * (1 / 3) := by positivity
  have h1 : 1 / (9 * (2 : ℝ) ^ (3 + k + 2)) ≤ 1 / 288 := by
    have e : (9 : ℝ) * (2 : ℝ) ^ (3 + k + 2) = 288 * (2 : ℝ) ^ k := by
      rw [show 3 + k + 2 = 5 + k by omega, pow_add]; norm_num; ring
    rw [e]; exact inv_mul_pow_le (by norm_num) k
  have h2 : 1 / (3 * (2 : ℝ) ^ (3 + k + (2 + m) + 1)) ≤ 1 / 192 := by
    have e : (3 : ℝ) * (2 : ℝ) ^ (3 + k + (2 + m) + 1)
        = 192 * (2 : ℝ) ^ (k + m) := by
      rw [show 3 + k + (2 + m) + 1 = 6 + (k + m) by omega, pow_add]
      norm_num; ring
    rw [e]; exact inv_mul_pow_le (by norm_num) (k + m)
  norm_num at h1 h2 ⊢
  linarith

/-- n0, a5 case `p = 1`, `q ≥ 5`: beta' strictly above `5/128`. -/
theorem n0_a5_p_one_q_ge_five_gt {q i : ℕ} (hq : 5 ≤ q) :
    (5 : ℝ) / 128 <
      1 / 18 + 1 / (3 * (2 : ℝ) ^ (i + 1)) - 1 / (9 * (2 : ℝ) ^ (1 + 2))
        - 1 / (3 * (2 : ℝ) ^ (1 + q + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hpos : (0:ℝ) < ((2 : ℝ) ^ (i + 1))⁻¹ * (1 / 3) := by positivity
  have h2 : 1 / (3 * (2 : ℝ) ^ (1 + (5 + m) + 1)) ≤ 1 / 384 := by
    have e : (3 : ℝ) * (2 : ℝ) ^ (1 + (5 + m) + 1) = 384 * (2 : ℝ) ^ m := by
      rw [show 1 + (5 + m) + 1 = 7 + m by omega, pow_add]; norm_num; ring
    rw [e]; exact inv_mul_pow_le (by norm_num) m
  norm_num at h2 ⊢
  linarith

/-- n0, a5 tight case `p = 1`, `q = 3`: beta' equals
`1/32 + 1/(3·2^(i+1))`, hence strictly above `1/32` (sharp infimum). -/
theorem n0_a5_p_one_q_three_eq (i : ℕ) :
    (1 : ℝ) / 18 + 1 / (3 * (2 : ℝ) ^ (i + 1)) - 1 / (9 * (2 : ℝ) ^ (1 + 2))
        - 1 / (3 * (2 : ℝ) ^ (1 + 3 + 1))
      = 1 / 32 + 1 / (3 * (2 : ℝ) ^ (i + 1)) := by
  norm_num
  ring

theorem n0_a5_p_one_q_three_gt (i : ℕ) :
    (1 : ℝ) / 32 <
      1 / 18 + 1 / (3 * (2 : ℝ) ^ (i + 1)) - 1 / (9 * (2 : ℝ) ^ (1 + 2))
        - 1 / (3 * (2 : ℝ) ^ (1 + 3 + 1)) := by
  rw [n0_a5_p_one_q_three_eq]
  have h : 0 < 1 / (3 * (2 : ℝ) ^ (i + 1)) := by positivity
  linarith

#print axioms n2_gt
#print axioms n1_a5_gt
#print axioms n0_a7_ge
#print axioms n0_a5_p_one_q_three_gt

end OImageBetaArithmetic
