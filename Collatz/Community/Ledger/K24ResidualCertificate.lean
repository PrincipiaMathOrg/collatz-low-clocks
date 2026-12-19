import Mathlib.Tactic

namespace CollatzConjecture.K24ResidualCertificate

/-- Conditional certificate interface: aggregate union data are explicit
hypotheses; no residual list is asserted here. -/
structure Aggregate3196 where
  residualCount : ℕ
  coveredCount : ℕ
  total : ℕ
  total_eq : total = 2 ^ 34
  partition : coveredCount + residualCount = total

theorem residual_le_total (a : Aggregate3196) : a.residualCount ≤ 2 ^ 34 := by
  have h := a.partition
  rw [a.total_eq] at h
  omega

theorem covered_le_total (a : Aggregate3196) : a.coveredCount ≤ 2 ^ 34 := by
  have h := a.partition
  rw [a.total_eq] at h
  omega

theorem kraft_numerator (a : Aggregate3196) :
    a.coveredCount + a.residualCount = 17179869184 := by
  rw [a.partition, a.total_eq]
  norm_num

end CollatzConjecture.K24ResidualCertificate
