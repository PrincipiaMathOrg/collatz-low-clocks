import Collatz.Community.Ledger.ForwardEditObstruction

/-! Upper bounds on the drift available from an edited reference word.
The incoming word is on the left. Each edit can spend c bits, with extra
credit only from reference gaps exceeding 1+c. -/

namespace CollatzConjecture.ExitGapBudget

open ForwardWordScripts FirstHitOddWords NearCostSource

/-- Total excess in a reference word above the cutoff 1+c. -/
noncomputable def excess (c : ℝ) (w : List ℕ) : ℝ :=
  (w.map fun a => max ((a : ℝ) - 1 - c) 0).sum

/-- Unit-cost edits with no bound on the size of a substituted gap. -/
theorem delta_le_budget {v w : List ℕ} (s : EditScript v w)
    (hv : ∀ a ∈ v, 0 < a) {c : ℝ} (hc : Real.logb 2 3 - 1 ≤ c) :
    delta v w ≤ s.cost * c + excess c w := by
  have hL : (1 : ℝ) ≤ Real.logb 2 3 :=
    (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  induction s <;>
    simp_all [delta, excess, EditScript.cost, max_def] <;>
    (try split_ifs) <;>
    first | linarith | linarith [(Nat.one_le_cast (α := ℝ)).mpr hv.1]

/-- The incoming and reference suffixes first hit the same unbounded target.
This is applicable at any aligned cut, including a cut at the endpoint. -/
theorem log_ratio_le_budget {y u z : ℕ} {v w : List ℕ}
    (hv : FirstHitWord z y v) (hw : FirstHitWord z u w)
    (hz : HasUnboundedOrbit z) (s : EditScript v w)
    {c : ℝ} (hc : Real.logb 2 3 - 1 ≤ c) :
    Real.log ((u : ℝ) / y) ≤
      (s.cost * c + excess c w) * Real.log 2 + correctionBound := by
  have h := (abs_le.mp (abs_shortcut_common_hit_clock_sub_log_ratio_le
    hv.1.pos hw.1.pos hz hv.hit hw.hit)).1
  linarith only [h, drift_sub_eq_delta hv hw,
    mul_le_mul_of_nonneg_right (delta_le_budget s hv.2.2.1 hc)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le,
    show correctionBound = 300 * (99 / 50 : ℝ) ^ 10 from rfl]

end CollatzConjecture.ExitGapBudget

#print axioms CollatzConjecture.ExitGapBudget.delta_le_budget
#print axioms CollatzConjecture.ExitGapBudget.log_ratio_le_budget
