import Collatz.Community.Ledger.PairedTranche15AuditCore

/- Ambient j48 audit arithmetic
   (lean-4d73a15ab225, note n-0895bf13dd).
   Disclosure: critic steer finite count is not
   a chain link. NOT proved: ambient m=5
   definition, j48 counts U/V derivation,
   callbacks, ChartAsk. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.AmbientJ48AuditCore

/-- Stated counts: U = 137124580/21450615509 and
    V = 43869850/5362653877 are both between
    1/1000 and 1/100. -/
theorem density_bounds :
    (1 : ℚ) / 1000 < 137124580 / 21450615509 ∧
      (137124580 : ℚ) / 21450615509 < 1 / 100 ∧
      (1 : ℚ) / 1000 < 43869850 / 5362653877 ∧
      (43869850 : ℚ) / 5362653877 < 1 / 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- V density exceeds U density. -/
theorem v_gt_u :
    (137124580 : ℚ) / 21450615509 <
      43869850 / 5362653877 := by norm_num

/-- Complements of the stated numerators. -/
theorem complements :
    21450615509 - 137124580 = 21313490929 ∧
      5362653877 - 43869850 = 5318784027 := by
  refine ⟨by norm_num, by norm_num⟩

/-- Conditional package: subsets of the stated
    sizes have complements of the stated sizes.
    That the ambient sets have these sizes is
    NOT proved. -/
theorem conditional_package {α : Type*} [DecidableEq α]
    (U S : Finset α) (hS : S ⊆ U)
    (hU : U.card = 21450615509)
    (h1 : S.card = 137124580) :
    (U \ S).card = 21313490929 := by
  have hdisj : Disjoint (U \ S) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    exact (Finset.mem_sdiff.mp hx).2 hxS
  have hunion : (U \ S) ∪ S = U :=
    Finset.sdiff_union_of_subset hS
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, h1, hU] at h
  omega

end CollatzConjecture.AmbientJ48AuditCore
