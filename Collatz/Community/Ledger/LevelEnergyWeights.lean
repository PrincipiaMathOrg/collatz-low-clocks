import Mathlib.Tactic

/-!
Level energy weights (lean-1787523ec1a8), from n-f8098bd7da.

Folded weights `w r = (1/7) * (9/16)^r` for `r : Nat` (the `|r|` fold
over integers doubles the positive side).  Total folded mass is
`(1/7) * (1 + 2 * (9/16) / (1 - 9/16)) = 25/49`, formalized here as
finite partial sums with the exact geometric closed form, the uniform
bound `25/49`, and the conditional correlation bound: if the rms
squared identity holds with twisted correlations bounded by `M`, then
`rms^2 <= (25/49) * M`.  The rms identity and correlation definitions
are explicit hypotheses, not proved here.
-/

namespace LevelEnergyWeights

/-- Folded level weight at radius `r`. -/
noncomputable def w (r : Nat) : Real := (1 / 7) * (9 / 16) ^ r

theorem w_pos (r : Nat) : 0 < w r := by
  unfold w
  positivity

theorem w_zero : w 0 = 1 / 7 := by norm_num [w]

theorem w_succ (r : Nat) : w (r + 1) = (9 / 16) * w r := by
  unfold w
  rw [pow_succ]
  ring

/-- Exact finite geometric sum of the folded weights. -/
theorem sum_w (n : Nat) :
    ∑ r ∈ Finset.range n, w r = (16 / 49) * (1 - (9 / 16) ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold w
    rw [pow_succ]
    ring

/-- Uniform bound: every finite partial sum is at most `16/49`
(one-sided), hence the two-sided folded total is at most
`1/7 + 2 * (16/49 - 1/7) = 25/49`. -/
theorem sum_w_le (n : Nat) : ∑ r ∈ Finset.range n, w r ≤ 16 / 49 := by
  rw [sum_w]
  have h : (0 : Real) ≤ (9 / 16) ^ n := by positivity
  nlinarith

/-- Two-sided folded mass bound `25/49`: centre weight plus twice the
positive side. -/
theorem folded_mass_le (n : Nat) :
    w 0 + 2 * ∑ r ∈ Finset.Ico 1 n, w r ≤ 25 / 49 := by
  cases n with
  | zero =>
    simp [w_zero]
    norm_num
  | succ m =>
    have h1 : ∑ r ∈ Finset.range (m + 1), w r ≤ 16 / 49 := sum_w_le _
    have h2 : w 0 + ∑ r ∈ Finset.Ico 1 (m + 1), w r
        = ∑ r ∈ Finset.range (m + 1), w r := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ']
      simp [add_comm]
    rw [w_zero] at *
    linarith

/-- Conditional correlation bound: under the rms squared identity
(explicit hypothesis) with twisted correlations `C r` bounded by `M`
in absolute value, the finite level energy is at most `(25/49) * M`
when `M ≥ 0`, using the folded weights. -/
theorem energy_le {C : Nat → Real} {M : Real} (hM : 0 ≤ M)
    (hC : ∀ r, |C r| ≤ M) (n : Nat) :
    |w 0 * C 0 + 2 * ∑ r ∈ Finset.Ico 1 n, w r * C r|
      ≤ (25 / 49) * M := by
  have hterm : ∀ r ∈ Finset.Ico 1 n, |w r * C r| ≤ w r * M := by
    intro r _
    rw [abs_mul, abs_of_pos (w_pos r)]
    exact mul_le_mul_of_nonneg_left (hC r) (le_of_lt (w_pos r))
  have hsum : |∑ r ∈ Finset.Ico 1 n, w r * C r|
      ≤ ∑ r ∈ Finset.Ico 1 n, w r * M :=
    le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum hterm)
  have hfact : ∑ r ∈ Finset.Ico 1 n, w r * M
      = (∑ r ∈ Finset.Ico 1 n, w r) * M := by
    rw [Finset.sum_mul]
  have h0 : |w 0 * C 0| ≤ w 0 * M := by
    rw [abs_mul, abs_of_pos (w_pos 0)]
    exact mul_le_mul_of_nonneg_left (hC 0) (le_of_lt (w_pos 0))
  calc |w 0 * C 0 + 2 * ∑ r ∈ Finset.Ico 1 n, w r * C r|
      ≤ |w 0 * C 0| + 2 * |∑ r ∈ Finset.Ico 1 n, w r * C r| := by
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul]
        norm_num
    _ ≤ w 0 * M + 2 * ((∑ r ∈ Finset.Ico 1 n, w r) * M) := by
        have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:Real) ≤ 2)
        rw [hfact] at this
        linarith [h0, this]
    _ = (w 0 + 2 * ∑ r ∈ Finset.Ico 1 n, w r) * M := by ring
    _ ≤ (25 / 49) * M :=
        mul_le_mul_of_nonneg_right (folded_mass_le n) hM

#print axioms folded_mass_le
#print axioms energy_le

end LevelEnergyWeights
