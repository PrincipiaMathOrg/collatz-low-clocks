import Collatz.Community.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314SparseInteriorReplacements

open Row314CommonRank (Below)
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool Ticket)
open ThreeLowPairRank (Q)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem f_ticket (t : ℕ) : Ticket (498520882 + 38654705664 * t) := by
  refine ⟨by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b13824_178, .b13824_178Path,
    Row314JointInterior.b13824_178[5]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (498520882 + 38654705664 * t) % 38654705664 = 39153226546 % 38654705664
  omega

private theorem q2_ticket (t : ℕ) : Ticket (36543839765554 + 100192997081088 * t) := by
  refine ⟨by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path,
    Row314JointInterior.b41472_34660[9]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (36543839765554 + 100192997081088 * t) % 6262062317568 =
    17757652812850 % 6262062317568
  omega

/-- A straight 14-step comparison bought at the initial buyer's full price. -/
theorem f_purchase {P : ℕ → Prop} {b : ℕ} (inv : Inv P) (t : ℕ)
    (below : Below old P b) (price : old b = L * b)
    (partner : 7393834 + 573308928 * t ≤ 1769481 * b) :
    Q P (7393834 + 573308928 * t) := by
  have funds : Pool P (old b) := below
  have small : 498520882 + 38654705664 * t < 1073741824 * b := by omega
  have paid := Row314PositiveFloor.cheap funds (f_ticket t) small price.symm.le
  have lift : 498520882 + 2^14 * (2359296 * t) = 498520882 + 38654705664 * t := by ring
  rw [← lift] at paid
  have bond := Row314PositiveFloor.at_center inv (2359296 * t) 498520882 14
    7393834 5 66544505 7 (by decide +kernel) paid
  have lo : 7393834 + 3^5 * (2359296 * t) = 7393834 + 573308928 * t := by ring
  have hi : 66544505 + 3^7 * (2359296 * t) = 9 * (7393834 + 573308928 * t) - 1 := by
    omega
  rw [lo, hi] at bond
  exact bond

/-- A crossed 33-step comparison, paid directly from the initial buyer's Below. -/
theorem q2_purchase {P : ℕ → Prop} {b : ℕ} (inv : Inv P) (t : ℕ)
    (below : Below old P b) (price : old b = L * b)
    (partner : 61044022234 + 167365651248 * t ≤ 1769481 * b) :
    Q P (61044022234 + 167365651248 * t) := by
  have funds : Pool P (old b) := below
  have small : 36543839765554 + 100192997081088 * t < 1073741824 * b := by omega
  have paid := Row314PositiveFloor.cheap funds (q2_ticket t) small price.symm.le
  have lift : 36543839765554 + 2^33 * (11664 * t) =
    36543839765554 + 100192997081088 * t := by ring
  rw [← lift] at paid
  have bond := Row314PositiveFloor.at_center inv (11664 * t) 36543839765554 33
    549396200105 17 61044022234 15 (by decide +kernel) paid
  have hi : 549396200105 + 3^17 * (11664 * t) = 9 * (61044022234 + 167365651248 * t) - 1 := by
    omega
  have lo : 61044022234 + 3^15 * (11664 * t) = 61044022234 + 167365651248 * t := by ring
  rw [hi, lo] at bond
  exact bond.symm

#print axioms f_purchase
#print axioms q2_purchase
end CollatzConjecture.Row314SparseInteriorReplacements
