import Collatz.Community.Ledger.Tranche10AuditCore

/- Paired tranche N=15 audit arithmetic
   (lean-01ddb7228ed5, note n-ee247d6580).
   Disclosure: critic steer census counts, no
   chain to an open step. NOT proved: F_15 joint
   histogram recompute, cost definition, theta/
   Z/mu/H identification, code dimension. Collatz
   is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.PairedTranche15AuditCore

/-- Address classes 3^16 = 43046721; both-arms
    cost<=8 count 111958, complement 42934763. -/
theorem counts :
    3 ^ 16 = 43046721 ∧
      43046721 - 111958 = 42934763 ∧
      111958 + 42934763 = 43046721 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Exact density 111958/43046721 is between
    1/1000 and 1/100. -/
theorem density :
    (1 : ℚ) / 1000 < 111958 / 43046721 ∧
      (111958 : ℚ) / 43046721 < 1 / 100 := by
  refine ⟨by norm_num, by norm_num⟩

/-- theta = 3/5 rational bounds: 3/5 < 2/3 and
    (3/5)^2 = 9/25 < 1/2. Identification of theta
    with the tranche rate is NOT proved. -/
theorem theta_bounds :
    (3 : ℚ) / 5 < 2 / 3 ∧ ((3 : ℚ) / 5) ^ 2 = 9 / 25 ∧
      (9 : ℚ) / 25 < 1 / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Conditional package: a subset of size 111958
    of a universe of size 43046721 has complement
    of size 42934763. That the cost<=8 set has
    this size is NOT proved. -/
theorem conditional_package {α : Type*} [DecidableEq α]
    (U S : Finset α) (hS : S ⊆ U)
    (hU : U.card = 43046721) (h1 : S.card = 111958) :
    (U \ S).card = 42934763 := by
  have hdisj : Disjoint (U \ S) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    exact (Finset.mem_sdiff.mp hx).2 hxS
  have hunion : (U \ S) ∪ S = U :=
    Finset.sdiff_union_of_subset hS
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, h1, hU] at h
  omega

end CollatzConjecture.PairedTranche15AuditCore
