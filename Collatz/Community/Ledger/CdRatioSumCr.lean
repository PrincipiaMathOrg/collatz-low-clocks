import Collatz.Community.Ledger.ProtectedCrestMerger

namespace CollatzConjecture.CdRatioSumCr

/-- c_d ratio bound from grid max hypothesis 1.098 <= 1.11. -/
theorem cd_bound {cd cdinf : ℝ} (hinf : 0 ≤ cdinf)
    (hgrid : cd ≤ 1.098 * cdinf) : cd ≤ 1.11 * cdinf := by
  linarith

theorem grid_margin : (1.098:ℝ) < 1.11 ∧ (1.11:ℝ) - 1.098 = 0.012 := by
  norm_num

/-- sum_cr ell19 conditional arithmetic: inputs as explicit hyps. -/
theorem sum_cr_bound {sumcr bound : ℝ}
    (hform : sumcr ≤ bound) (hbound : bound ≤ 0.904) :
    sumcr ≤ 0.904 := le_trans hform hbound

theorem sum_cr_numeric : (1.11:ℝ) * 6 * 0.147 / 6 ≤ 0.904 := by norm_num

end CollatzConjecture.CdRatioSumCr
