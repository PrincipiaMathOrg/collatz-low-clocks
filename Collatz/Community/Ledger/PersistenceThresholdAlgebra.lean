import Mathlib

/-!
# Persistence threshold algebra

Abstract exact arithmetic for `f(k) = 2c/2^k - (c+b)/3^k`, the
`theta = (c+b)/(c*(3/2)^k)` difference formulas, the threshold
`b >= c/2`, and the k=1 entry brackets.  This is the algebra core of
the Q(B)/ChartAsk L0 persistence consumer (notes n-7fd25eefae,
n-525ee735d5); it does not formalize persistence itself, the
min-family, or any census identification.  The consumer iff
`b >= c/2` is only cited for `c in [2/3,1)`, `b >= 0`, `r >= 1`.
-/

namespace PersistenceThresholdAlgebra

/-- The persistence profile. -/
noncomputable def pf (c b : ℝ) (k : ℕ) : ℝ :=
  2 * c / 2 ^ k - (c + b) / 3 ^ k

/-- The ratio controlling consecutive differences of `pf`. -/
noncomputable def theta (c b : ℝ) (k : ℕ) : ℝ :=
  (c + b) / (c * (3 / 2) ^ k)

/-- Entry bracket for family A1 at k=1. -/
noncomputable def bracketA1 (c b : ℝ) (r : ℕ) : ℝ :=
  (3 * c - 2 - 8 * b) * 2 ^ r / 6

/-- Entry bracket bound for family E1 at k=1. -/
noncomputable def bracketE1 (c b : ℝ) (r : ℕ) : ℝ :=
  -(4 - 2 * c + 4 * b) * 2 ^ r / 3 + 4 / 3

theorem pf_zero (c b : ℝ) : pf c b 0 = c - b := by
  simp [pf]; ring

theorem pf_one_sub_pf_zero (c b : ℝ) :
    pf c b 1 - pf c b 0 = (2 * b - c) / 3 := by
  simp [pf]; ring

theorem pf_one_ge_pf_zero_iff (c b : ℝ) :
    pf c b 0 ≤ pf c b 1 ↔ c / 2 ≤ b := by
  rw [← sub_nonneg, pf_one_sub_pf_zero]
  constructor <;> intro h <;> linarith

theorem pf_one_gt_pf_zero_iff (c b : ℝ) :
    pf c b 0 < pf c b 1 ↔ c / 2 < b := by
  rw [← sub_pos, pf_one_sub_pf_zero]
  constructor <;> intro h <;> linarith

theorem pf_one_eq_pf_zero_iff (c b : ℝ) :
    pf c b 1 = pf c b 0 ↔ b = c / 2 := by
  rw [← sub_eq_zero, pf_one_sub_pf_zero]
  constructor <;> intro h <;> linarith

theorem theta_eq (c b : ℝ) (hc : c ≠ 0) (k : ℕ) :
    theta c b k = (c + b) * 2 ^ k / (c * 3 ^ k) := by
  unfold theta
  rw [div_pow]
  field_simp

theorem theta_succ (c b : ℝ) (k : ℕ) :
    theta c b (k + 1) = 2 / 3 * theta c b k := by
  unfold theta
  rw [pow_succ]
  field_simp

theorem theta_pos {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (k : ℕ) :
    0 < theta c b k := by
  unfold theta
  positivity

theorem pf_succ_sub (c b : ℝ) (hc : c ≠ 0) (k : ℕ) :
    pf c b (k + 1) - pf c b k
      = c / 2 ^ k * (2 * theta c b k / 3 - 1) := by
  rw [theta_eq c b hc k]
  unfold pf
  rw [pow_succ, pow_succ]
  field_simp
  ring

theorem pf_sub_pred (c b : ℝ) (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    pf c b k - pf c b (k - 1)
      = c / 2 ^ (k - 1) * (theta c b k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pf_succ_sub c b hc m, theta_succ]
  ring

theorem pf_succ_sub_nonneg_iff {c b : ℝ} (hc : 0 < c) (k : ℕ) :
    0 ≤ pf c b (k + 1) - pf c b k ↔ 3 / 2 ≤ theta c b k := by
  rw [pf_succ_sub c b (ne_of_gt hc) k]
  have hpos : 0 < c / 2 ^ k := by positivity
  constructor
  · intro h
    have := (mul_nonneg_iff_of_pos_left hpos).mp h
    linarith
  · intro h
    apply mul_nonneg (le_of_lt hpos)
    linarith

theorem pf_succ_sub_neg_iff {c b : ℝ} (hc : 0 < c) (k : ℕ) :
    pf c b (k + 1) - pf c b k < 0 ↔ theta c b k < 3 / 2 := by
  rw [pf_succ_sub c b (ne_of_gt hc) k]
  have hpos : 0 < c / 2 ^ k := by positivity
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hnn := mul_nonneg (le_of_lt hpos) (show (0:ℝ) ≤ 2 * theta c b k / 3 - 1 by linarith)
    linarith
  · intro h
    apply mul_neg_of_pos_of_neg hpos
    linarith

theorem pf_sub_pred_nonneg_iff {c b : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : 1 ≤ k) :
    0 ≤ pf c b k - pf c b (k - 1) ↔ 1 ≤ theta c b k := by
  rw [pf_sub_pred c b (ne_of_gt hc) hk]
  have hpos : 0 < c / 2 ^ (k - 1) := by positivity
  constructor
  · intro h
    have := (mul_nonneg_iff_of_pos_left hpos).mp h
    linarith
  · intro h
    apply mul_nonneg (le_of_lt hpos)
    linarith

/-- At a largest maximiser index `k ≥ 1` (at least the previous value,
strictly above the next), theta lies in `[1, 3/2)`. -/
theorem theta_mem_of_largest_maximiser {c b : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k)
    (hprev : pf c b (k - 1) ≤ pf c b k)
    (hnext : pf c b (k + 1) < pf c b k) :
    1 ≤ theta c b k ∧ theta c b k < 3 / 2 := by
  constructor
  · exact (pf_sub_pred_nonneg_iff hc hk).mp (by linarith)
  · exact (pf_succ_sub_neg_iff hc k).mp (by linarith)

/-- Necessity side: if `b < c/2` then every `k ≥ 2` is strictly
below `f(0) = c - b` (and `f(1) < f(0)` by the threshold iff). -/
theorem pf_lt_pf_zero_of_lt_threshold {c b : ℝ} (hc : 0 < c)
    (hb : 0 ≤ b) (h : b < c / 2) {k : ℕ} (hk : 2 ≤ k) :
    pf c b k < pf c b 0 := by
  rw [pf_zero]
  unfold pf
  have hpow : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h1 : 2 * c / 2 ^ k ≤ c / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
    nlinarith [hpow, hc]
  have h2 : 0 < (c + b) / 3 ^ k := by positivity
  linarith

/-- The E1 bracket in terms of the caller quantity `e - C_r`, given
the exact caller identity `e - C_r = -(4/3) * 2^r + 4/3`. -/
theorem bracketE1_eq_of_caller (c b e Cr : ℝ) (r : ℕ)
    (hcaller : e - Cr = -(4 / 3) * 2 ^ r + 4 / 3) :
    bracketE1 c b r = (e - Cr) - 2 / 3 * (2 * b - c) * 2 ^ r := by
  unfold bracketE1
  rw [hcaller]
  ring

theorem two_le_two_pow {r : ℕ} (hr : 1 ≤ r) : (2 : ℝ) ≤ 2 ^ r := by
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
  _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr

/-- Above threshold, the A1 entry bracket is negative. -/
theorem bracketA1_neg_of_threshold {c b : ℝ} (hc : 2 / 3 ≤ c)
    (h : c / 2 ≤ b) (r : ℕ) :
    bracketA1 c b r < 0 := by
  unfold bracketA1
  have hpow : (0 : ℝ) < 2 ^ r := by positivity
  have hcoef : 3 * c - 2 - 8 * b < 0 := by linarith
  have := mul_neg_of_neg_of_pos hcoef hpow
  linarith

/-- Above threshold and `r ≥ 1`, the E1 entry bracket is at most
`-4/3`, hence negative. -/
theorem bracketE1_le_of_threshold {c b : ℝ} (h : c / 2 ≤ b)
    {r : ℕ} (hr : 1 ≤ r) :
    bracketE1 c b r ≤ -4 / 3 := by
  unfold bracketE1
  have hpow := two_le_two_pow hr
  have hcoef : (4 : ℝ) ≤ 4 - 2 * c + 4 * b := by linarith
  nlinarith [mul_le_mul hcoef hpow (by norm_num) (by linarith : (0:ℝ) ≤ 4 - 2 * c + 4 * b)]

/-- Necessity entry bound: for `c < 1`, `b ≥ 0`, `r ≥ 1` the E1
bracket bound is negative for every such `r` (not only `r ≥ 2`). -/
theorem bracketE1_neg_of_c_lt_one {c b : ℝ} (hc : c < 1)
    (hb : 0 ≤ b) {r : ℕ} (hr : 1 ≤ r) :
    bracketE1 c b r < 0 := by
  unfold bracketE1
  have hpow := two_le_two_pow hr
  have hcoef : (2 : ℝ) < 4 - 2 * c + 4 * b := by linarith
  have hpos : (0:ℝ) < 2 ^ r := by positivity
  have h1 := mul_lt_mul_of_pos_right hcoef hpos
  have h2 := mul_le_mul_of_nonneg_left hpow (by linarith : (0:ℝ) ≤ 4 - 2 * c + 4 * b)
  nlinarith [h1, h2]

theorem bracketA1_neg_iff {c b : ℝ} (r : ℕ) :
    bracketA1 c b r < 0 ↔ 3 * c - 2 - 8 * b < 0 := by
  unfold bracketA1
  have hpow : (0 : ℝ) < 2 ^ r := by positivity
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have := mul_nonneg hcon (le_of_lt hpow)
    linarith
  · intro h
    have := mul_neg_of_neg_of_pos h hpow
    linarith

#print axioms pf_succ_sub
#print axioms pf_sub_pred
#print axioms theta_mem_of_largest_maximiser
#print axioms pf_lt_pf_zero_of_lt_threshold
#print axioms bracketE1_le_of_threshold
#print axioms bracketE1_neg_of_c_lt_one

end PersistenceThresholdAlgebra
