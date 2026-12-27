import Mathlib

/-!
Slack nonzero: `2^j - 3^o ≠ 0` unless `j = o = 0`, hence `|2^j - 3^o| ≥ 1`,
and the explicit Baker-type hypothesis form used for the slack threshold:
a lower bound `2^j / (C (j+o)^κ) ≤ |2^j - 3^o|` turns any slack bound
`|2^j - 3^o| ≤ S` into `2^j ≤ S·C·(j+o)^κ`.
-/

namespace CollatzConjecture.SlackNonzeroPowers

theorem three_pow_ne_two_pow {j o : ℕ} (hj : 0 < j) : (3:ℤ) ^ o ≠ 2 ^ j := by
  intro h
  have hodd : Odd ((3:ℤ) ^ o) := Odd.pow (by decide)
  have heven : Even ((2:ℤ) ^ j) := (even_two).pow_of_ne_zero hj.ne'
  rw [h] at hodd
  exact (Int.not_even_iff_odd.mpr hodd) heven

/-- The slack `2^j - 3^o` never vanishes once `j > 0` or `o > 0`. -/
theorem slack_ne_zero {j o : ℕ} (h : 0 < j ∨ 0 < o) : (2:ℤ) ^ j - 3 ^ o ≠ 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have ho : 0 < o := h.resolve_left (lt_irrefl 0)
    have : (1:ℤ) < 3 ^ o := one_lt_pow₀ (by norm_num) ho.ne'
    simp only [pow_zero]
    omega
  · intro h0
    exact three_pow_ne_two_pow (o := o) hj (by linarith)

theorem one_le_abs_slack {j o : ℕ} (h : 0 < j ∨ 0 < o) : 1 ≤ |(2:ℤ) ^ j - 3 ^ o| :=
  Int.one_le_abs (slack_ne_zero h)

theorem one_le_abs_slack_real {j o : ℕ} (h : 0 < j ∨ 0 < o) :
    1 ≤ |(2:ℝ) ^ j - 3 ^ o| := by
  have := one_le_abs_slack h
  exact_mod_cast this

/-- Explicit Baker-type hypothesis with constants `C, κ`. -/
def BakerBound (C κ : ℝ) : Prop :=
  ∀ j o : ℕ, 0 < j → 0 < o → (2:ℝ) ^ j / (C * ((j:ℝ) + o) ^ κ) ≤ |(2:ℝ) ^ j - 3 ^ o|

/-- Slack threshold: under `BakerBound C κ`, a slack bound `|2^j - 3^o| ≤ S`
forces `2^j ≤ S·C·(j+o)^κ`. -/
theorem pow_le_of_slack {C κ S : ℝ} (hB : BakerBound C κ) (hC : 0 < C)
    {j o : ℕ} (hj : 0 < j) (ho : 0 < o) (hS : |(2:ℝ) ^ j - 3 ^ o| ≤ S) :
    (2:ℝ) ^ j ≤ S * (C * ((j:ℝ) + o) ^ κ) := by
  have hpos : 0 < C * ((j:ℝ) + o) ^ κ := by
    have : (0:ℝ) < (j:ℝ) + o := by positivity
    exact mul_pos hC (Real.rpow_pos_of_pos this κ)
  have h1 := hB j o hj ho
  rw [div_le_iff₀ hpos] at h1
  nlinarith [abs_nonneg ((2:ℝ) ^ j - 3 ^ o)]

/-- Contrapositive form: if `S·C·(j+o)^κ < 2^j` the slack exceeds `S`. -/
theorem slack_gt_of_lt {C κ S : ℝ} (hB : BakerBound C κ) (hC : 0 < C)
    {j o : ℕ} (hj : 0 < j) (ho : 0 < o) (hlt : S * (C * ((j:ℝ) + o) ^ κ) < (2:ℝ) ^ j) :
    S < |(2:ℝ) ^ j - 3 ^ o| := by
  by_contra h
  exact absurd (pow_le_of_slack hB hC hj ho (not_lt.mp h)) (not_le.mpr hlt)

end CollatzConjecture.SlackNonzeroPowers
