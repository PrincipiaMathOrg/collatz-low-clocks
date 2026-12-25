import Mathlib

/- Survival window ceilings (lean-a backup draft, do-not-submit until
SurvivalWindowBounds closes and this is delegated/taken properly).
Abstract algebra only: persistence, exit0 and gamma are NOT
established here. -/

namespace SurvivalWindowCeilings

/-- Geometric ceiling: if every one-step hazard is at least `c`
with `c <= 1`, window survival is at most `(1 - c)^n`. -/
theorem survival_ratio_le_pow (S : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (hpos : ∀ i, 0 < S i) (hc : c ≤ 1)
    (hhaz : ∀ i, i < n → c ≤ 1 - S (i + 1) / S i) :
    S n / S 0 ≤ (1 - c) ^ n := by
  induction n with
  | zero => simp [div_self (ne_of_gt (hpos 0))]
  | succ n ih =>
    have ih' := ih (fun i hi => hhaz i (Nat.lt_succ_of_lt hi))
    have hratio : S (n + 1) / S 0 = (S n / S 0) * (S (n + 1) / S n) := by
      have hS0 : S 0 ≠ 0 := ne_of_gt (hpos 0)
      have hSn : S n ≠ 0 := ne_of_gt (hpos n)
      field_simp
    have hstep : S (n + 1) / S n ≤ 1 - c := by
      have := hhaz n (Nat.lt_succ_self n); linarith
    rw [pow_succ, hratio]
    exact mul_le_mul ih' hstep (le_of_lt (div_pos (hpos (n + 1)) (hpos n)))
      (pow_nonneg (by linarith) n)

/-- Single-step ceiling inside a window: survival ratio is at most
the ratio over any single step when the sequence is nonincreasing. -/
theorem survival_ratio_le_step (S : ℕ → ℝ) (n : ℕ)
    (hpos : ∀ i, 0 < S i) (hmono : ∀ i, S (i + 1) ≤ S i) :
    S (n + 1) / S 0 ≤ S (n + 1) / S n := by
  have hle : S n ≤ S 0 := by
    induction n with
    | zero => exact le_refl _
    | succ n ih => exact le_trans (hmono n) ih
  have h1 : (0:ℝ) < S 0 := hpos 0
  have h2 : (0:ℝ) < S n := hpos n
  have hnum : (0:ℝ) ≤ S (n + 1) := le_of_lt (hpos (n + 1))
  exact div_le_div_of_nonneg_left hnum h2 hle

/-- Exact instance: hazards at least 1/5 over 2 steps give survival
at most 16/25. -/
theorem instances :
    (1 - (1:ℝ) / 5) ^ 2 = 16 / 25 ∧ (16:ℝ) / 25 < 2 / 3 := by
  norm_num

#print axioms survival_ratio_le_pow
#print axioms survival_ratio_le_step
#print axioms instances

end SurvivalWindowCeilings
