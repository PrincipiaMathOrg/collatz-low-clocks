import Mathlib

/- E_peak sharp eps/theta stage 1 (lean-a461b7154a56).
Abstract ingredients from n-b7664c6637 / n-4f2317d269:
the E-family defect sign lemma phi >= 0 for ratio r in [2,4]
(both shift signs), the i=0 defect coefficient bound
d_u = (2/3)^u - (1/3)^u <= 1/3, and the theta numeric caps
at G <= 1. The printed i=1 cap sum 7/4 + 43/72 + 1/1000
= 2.34822 exceeds 2.348, so only <= 2349/1000 is proved
here; the exact 2348/1000 needs a tighter Vc34 term.
NOT established: gap-line definitions, family-min identities,
exc identity, eps <= 2/(3V) itself, theta formula, mu/Gamma.
Abstract-conditional only. -/

namespace EPeakSharpStage1

theorem aux_nat (n : ℕ) :
    0 ≤ 1 - 2 * (2 / 3 : ℚ) ^ n + (1 / 3 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (1 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hid : 1 - 2 * (2 / 3 : ℚ) ^ (n + 1) + (1 / 3 : ℚ) ^ (n + 1)
        = (1 - 2 * (2 / 3 : ℚ) ^ n + (1 / 3 : ℚ) ^ n)
          + (2 / 3) * ((2 / 3 : ℚ) ^ n - (1 / 3 : ℚ) ^ n) := by
      rw [pow_succ, pow_succ]; ring
    rw [hid]; linarith

theorem phi_nonneg_nat {r : ℚ} (hr : 2 ≤ r) (n : ℕ) :
    0 ≤ r * (1 - (2 / 3 : ℚ) ^ n) - (1 - (1 / 3 : ℚ) ^ n) := by
  have hle : (2 / 3 : ℚ) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hmul : 2 * (1 - (2 / 3 : ℚ) ^ n) ≤ r * (1 - (2 / 3 : ℚ) ^ n) :=
    mul_le_mul_of_nonneg_right hr (by linarith)
  have haux := aux_nat n
  linarith

theorem aux_neg (v : ℕ) :
    0 ≤ (3 : ℚ) ^ v - 4 * (3 / 2 : ℚ) ^ v + 3 := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    have hpow : (3 / 2 : ℚ) ^ v ≤ (3 : ℚ) ^ v :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) v
    have hid : (3 : ℚ) ^ (v + 1) - 4 * (3 / 2 : ℚ) ^ (v + 1) + 3
        = ((3 : ℚ) ^ v - 4 * (3 / 2 : ℚ) ^ v + 3)
          + (2 * (3 : ℚ) ^ v - 2 * (3 / 2 : ℚ) ^ v) := by
      rw [pow_succ, pow_succ]; ring
    rw [hid]; linarith

theorem phi_nonneg_neg {r : ℚ} (hr : r ≤ 4) (v : ℕ) :
    0 ≤ ((3 : ℚ) ^ v - 1) - r * ((3 / 2 : ℚ) ^ v - 1) := by
  have hge : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ v := one_le_pow₀ (by norm_num)
  have hmul : r * ((3 / 2 : ℚ) ^ v - 1) ≤ 4 * ((3 / 2 : ℚ) ^ v - 1) :=
    mul_le_mul_of_nonneg_right hr (by linarith)
  have haux := aux_neg v
  linarith

theorem aux_d (u : ℕ) :
    3 * ((2 : ℚ) ^ (u + 1) - 1) ≤ (3 : ℚ) ^ (u + 1) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    have h3 : (3 : ℚ) ≤ (3 : ℚ) ^ (u + 1) := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3)
        (show 1 ≤ u + 1 by omega)
      simpa using h
    rw [pow_succ (3 : ℚ) (u + 1), pow_succ (2 : ℚ) (u + 1)]
    linarith [ih, h3]

theorem d_le (u : ℕ) :
    (2 / 3 : ℚ) ^ u - (1 / 3 : ℚ) ^ u ≤ 1 / 3 := by
  cases u with
  | zero => norm_num
  | succ u =>
    have hpos : (0 : ℚ) < (3 : ℚ) ^ (u + 1) := pow_pos (by norm_num) _
    have haux := aux_d u
    rw [div_pow, div_pow, one_pow, ← sub_div, div_le_iff₀ hpos]
    linarith

theorem theta3_cap {G : ℚ} (hG : G ≤ 1) :
    43 / 16 + 5 * G / 16 + 26 / 10000 ≤ 3003 / 1000 := by linarith

theorem theta2_cap {G : ℚ} (hG : G ≤ 1) :
    17 / 8 + 2 * G / 3 + 1 / 1000 ≤ 2793 / 1000 := by linarith

theorem theta1_cap_printed {G : ℚ} (hG : G ≤ 1) :
    7 / 4 + 43 * G / 72 + 1 / 1000 ≤ 2349 / 1000 := by linarith

end EPeakSharpStage1
