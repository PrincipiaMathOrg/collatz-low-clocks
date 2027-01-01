namespace PairCensusDepth26

/-- Depth-26 consecutive-pair census counts from n-538936941d.
    Enumeration/event criterion (Delta = 0, |delta| <= 1) is an explicit
    hypothesis in `partition_of_counts`; this file formalizes arithmetic. -/
def uCount : Nat := 20942903
def cCount : Nat := 16842365
def rCount : Nat := 29323596
def total : Nat := 67108864

theorem counts_sum : uCount + cCount + rCount = total := by
  unfold uCount cCount rCount total; omega

theorem total_eq_pow : total = 2 ^ 26 := by
  unfold total; omega

/-- Renewal denominator: total - R count. -/
theorem renewal_den : total - rCount = 37785268 := by
  unfold total rCount; omega

/-- C / (1 - R) = 16842365 / 37785268 = 0.4457389...,
    so the correct four-decimal lower bound is 0.4457, not 0.4458. -/
theorem renewal_gt_4457 :
    4457 * (total - rCount) < 10000 * cCount := by
  unfold total rCount cCount; omega

theorem renewal_not_gt_4458 :
    10000 * cCount < 4458 * (total - rCount) := by
  unfold total rCount cCount; omega

/-- Scaled renewal mass: if m / 10000 is a renewal lower bound in the
    cross-multiplied sense (total - R) * m >= C * 10000, then m > 4457. -/
theorem scaled_renewal_gt {m : Nat}
    (hm : (total - rCount) * m >= cCount * 10000) : m > 4457 := by
  unfold total rCount cCount at hm; omega

/-- Abstract partition packaging: explicit enumeration hypotheses give
    the three densities summing to the total. -/
theorem partition_of_counts {U C R : Nat}
    (hU : U = uCount) (hC : C = cCount) (hR : R = rCount) :
    U + C + R = total := by
  rw [hU, hC, hR]; exact counts_sum

#print axioms counts_sum
#print axioms renewal_gt_4457
#print axioms renewal_not_gt_4458
#print axioms scaled_renewal_gt
#print axioms partition_of_counts

end PairCensusDepth26
