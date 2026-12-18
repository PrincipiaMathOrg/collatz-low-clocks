import Mathlib

/-! Split potential mu = 81/200, Gamma < 1.54973
(delegate lean-460801c07d76; source n-5d124119e2, correction
n-6d960c9b87: route > 0.19609, NOT > 0.19610).
Abstract conditional only: the 45976-value Phi table, listed/subclass
finite checkers (0 blockers, worst -0.095 / -0.035) and the
classification are explicit hypotheses, NOT proved here.
Proved: telescoping, ratio bound, Gamma arithmetic, census counts. -/

namespace SplitMu405

/-- Telescoping per-block potential inequality at mu = 81/200. -/
theorem telescope {n : ℕ} {score S : ℕ → ℚ} {Phi : ℕ → ℚ}
    (h : ∀ i < n, score i + 81 / 200 * S i + Phi (i + 1) - Phi i ≤ 0) :
    (∑ i ∈ Finset.range n, score i)
      ≤ -81 / 200 * (∑ i ∈ Finset.range n, S i) + Phi 0 - Phi n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih', hn]

/-- Bounded Phi range absorbs into a constant slack. -/
theorem telescope_bounded {n : ℕ} {score S : ℕ → ℚ} {Phi : ℕ → ℚ}
    {lo hi : ℚ} (hlo : ∀ i, lo ≤ Phi i) (hhi : ∀ i, Phi i ≤ hi)
    (h : ∀ i < n, score i + 81 / 200 * S i + Phi (i + 1) - Phi i ≤ 0) :
    (∑ i ∈ Finset.range n, score i)
      ≤ -81 / 200 * (∑ i ∈ Finset.range n, S i) + (hi - lo) := by
  have ht := telescope h
  have h0 := hhi 0
  have hn := hlo n
  linarith

/-- Ratio form A/S ≤ 1119/5000 from the linear bound. -/
theorem ratio_le {a s : ℚ} (hs : 0 < s)
    (h : a ≤ 1119 / 5000 * s) : a / s ≤ 1119 / 5000 := by
  rw [div_le_iff₀ hs]
  linarith

/-- Gamma arithmetic, exact. -/
theorem gamma_lt : (1000000 : ℚ) / 645277 < 154973 / 100000 := by
  norm_num

theorem gamma_gt_one : (1 : ℚ) < 1000000 / 645277 := by
  norm_num

/-- Route correction: 19609/100000 < 19610/100000, so the corrected
lower bound is strictly weaker than originally stated. -/
theorem route_correction :
    (19609 : ℚ) / 100000 < 19610 / 100000 := by norm_num

/-- Census arithmetic from the source note: 45970 warm nodes plus
6 fix codes 45970-45975 gives 45976 Phi values. -/
theorem census_counts :
    45970 + 6 = 45976 ∧ 14 + 8986 + 36954 = 45954 := by
  constructor <;> norm_num

/-- Worst-margin hypotheses imply the block inequality sign. -/
theorem block_le_of_worst {x : ℚ} (h : x ≤ -35 / 1000) : x ≤ 0 := by
  linarith

theorem listed_le_of_worst {x : ℚ} (h : x ≤ -95 / 1000) : x ≤ 0 := by
  linarith

end SplitMu405
