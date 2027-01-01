import Mathlib

/- E_peak peak-location stage 1 (lean-b8af73ae8066).
Abstract affine-line core coordinating with a461 stage1:
two gap lines with slopes a<0<b meet at a unique c*;
min of the two lines is maximised exactly at c* (peak),
value equal on both lines. Plus regime bookkeeping:
i in {1,2,3}, s>=16 gives j=s+2-i>=15>=6; m=3 if t>=1
else m=4; alpha=beta*2^(1-m+i) sign/ratio facts (rational
form alpha*(2^(m-1)) = beta*2^i for m>=1).
NOT established: EACD line definitions/coefficients,
c_m>0 for the concrete family, every-family-line bound,
exact theta formula, mu/Gamma. Abstract-conditional only. -/

namespace EPeakLocationStage1

theorem intersect_eq {a b p q : ℚ} (hab : a ≠ b) :
    a * ((p - q) / (b - a)) + p = b * ((p - q) / (b - a)) + q := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [hba]
  ring

theorem peak_le {a b p q c : ℚ} (ha : a < 0) (hb : 0 < b) :
    min (a * c + p) (b * c + q)
      ≤ a * ((p - q) / (b - a)) + p := by
  set cstar := (p - q) / (b - a) with hc
  have hba : (0 : ℚ) < b - a := by linarith
  have heq : a * cstar + p = b * cstar + q := by
    have hne : b - a ≠ 0 := ne_of_gt hba
    rw [hc]; field_simp [hne]; ring
  by_cases h : c ≤ cstar
  · have h1 : b * c + q ≤ b * cstar + q := by
      have := mul_le_mul_of_nonneg_left h (le_of_lt hb); linarith
    calc min (a * c + p) (b * c + q) ≤ b * c + q := min_le_right _ _
      _ ≤ b * cstar + q := h1
      _ = a * cstar + p := heq.symm
  · push_neg at h
    have h1 : a * c + p ≤ a * cstar + p := by
      have := mul_le_mul_of_nonpos_left (le_of_lt h) (le_of_lt ha); linarith
    calc min (a * c + p) (b * c + q) ≤ a * c + p := min_le_left _ _
      _ ≤ a * cstar + p := h1

theorem peak_at {a b p q : ℚ} (ha : a < 0) (hb : 0 < b) :
    min (a * ((p - q) / (b - a)) + p) (b * ((p - q) / (b - a)) + q)
      = a * ((p - q) / (b - a)) + p := by
  have heq : a * ((p - q) / (b - a)) + p
      = b * ((p - q) / (b - a)) + q := by
    have hne : b - a ≠ 0 := by
      have hba : (0 : ℚ) < b - a := by linarith
      exact ne_of_gt hba
    field_simp [hne]; ring
  rw [← heq]; exact min_self _

theorem cstar_pos {a b p q : ℚ} (ha : a < 0) (hb : 0 < b)
    (hpq : q < p) : 0 < (p - q) / (b - a) := by
  apply div_pos <;> linarith

theorem regime_j {s i : ℕ} (hs : 16 ≤ s) (hi : i ≤ 3) :
    6 ≤ s + 2 - i := by omega

theorem regime_m (t : ℕ) :
    (if 1 ≤ t then 3 else 4) = 3 ∨ (if 1 ≤ t then 3 else 4) = 4 := by
  by_cases h : 1 ≤ t <;> simp [h]

theorem alpha_ratio {beta : ℚ} {m i : ℕ} (hm : 1 ≤ m) :
    (beta * (2 : ℚ) ^ i / (2 : ℚ) ^ (m - 1)) * (2 : ℚ) ^ (m - 1)
      = beta * (2 : ℚ) ^ i := by
  field_simp

theorem alpha_pos {beta : ℚ} {m i : ℕ} (hbeta : 0 < beta) :
    0 < beta * (2 : ℚ) ^ i / (2 : ℚ) ^ (m - 1) := by
  positivity

end EPeakLocationStage1
