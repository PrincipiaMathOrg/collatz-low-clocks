namespace PairCensusDepth2830

/-- Depth-28/30 consecutive-pair census arithmetic from n-9b83bd52b1.
    Enumeration/event criterion (Delta = 0, |delta| <= 1) is an explicit
    hypothesis in `partition28_of_counts`/`partition30_of_counts`;
    this file formalizes only finite arithmetic. No density-limit claim. -/

def c28 : Nat := 67428495
def r28 : Nat := 118708108
def u28 : Nat := 82298853
def total28 : Nat := 268435456

def c30 : Nat := 269945075
def r30 : Nat := 480067679
def u30 : Nat := 323729070
def total30 : Nat := 1073741824

theorem counts28_sum : c28 + r28 + u28 = total28 := by
  unfold c28 r28 u28 total28; omega

theorem total28_eq_pow : total28 = 2 ^ 28 := by
  unfold total28; omega

/-- U28 / 2^28 = 0.30658711... < 0.3066, cross-multiplied. -/
theorem u28_lt_3066 : 10000 * u28 < 3066 * total28 := by
  unfold u28 total28; omega

theorem u28_gt_3065 : 3065 * total28 < 10000 * u28 := by
  unfold u28 total28; omega

/-- Renewal mass at D=28: C/(C+U) = C/(total-R) = 0.45034187... > 0.4503. -/
theorem renewal28_gt_4503 : 4503 * (total28 - r28) < 10000 * c28 := by
  unfold total28 r28 c28; omega

theorem renewal28_not_gt_4504 : 10000 * c28 < 4504 * (total28 - r28) := by
  unfold total28 r28 c28; omega

theorem counts30_sum : c30 + r30 + u30 = total30 := by
  unfold c30 r30 u30 total30; omega

theorem total30_eq_pow : total30 = 2 ^ 30 := by
  unfold total30; omega

/-- U30 / 2^30 = 0.30149619... < 0.3015, cross-multiplied. -/
theorem u30_lt_3015 : 10000 * u30 < 3015 * total30 := by
  unfold u30 total30; omega

theorem u30_gt_3014 : 3014 * total30 < 10000 * u30 := by
  unfold u30 total30; omega

/-- Renewal mass at D=30: C/(C+U) = 0.45470242... > 0.4547. -/
theorem renewal30_gt_4547 : 4547 * (total30 - r30) < 10000 * c30 := by
  unfold total30 r30 c30; omega

theorem renewal30_not_gt_4548 : 10000 * c30 < 4548 * (total30 - r30) := by
  unfold total30 r30 c30; omega

/-- Scaled renewal mass D=30: any m/10000 lower bound in cross-multiplied
    sense exceeds 4547. -/
theorem scaled_renewal30_gt {m : Nat}
    (hm : (total30 - r30) * m >= c30 * 10000) : m > 4547 := by
  unfold total30 r30 c30 at hm; omega

theorem partition28_of_counts {C R U : Nat}
    (hC : C = c28) (hR : R = r28) (hU : U = u28) :
    C + R + U = total28 := by
  rw [hC, hR, hU]; exact counts28_sum

theorem partition30_of_counts {C R U : Nat}
    (hC : C = c30) (hR : R = r30) (hU : U = u30) :
    C + R + U = total30 := by
  rw [hC, hR, hU]; exact counts30_sum

#print axioms counts28_sum
#print axioms u28_lt_3066
#print axioms renewal28_gt_4503
#print axioms counts30_sum
#print axioms u30_lt_3015
#print axioms renewal30_gt_4547
#print axioms scaled_renewal30_gt
#print axioms partition30_of_counts

end PairCensusDepth2830
