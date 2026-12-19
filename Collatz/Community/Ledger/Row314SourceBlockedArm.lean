import Collatz.Community.Ledger.Row314LiveArms

/-! # A `Live` parent lies within `intervalCost` of every member of its blocked arm's component

Formalizes the Lean part of n-094bfcee05 (@mali), part lean-3fcda1bb840d. It generalises
`Row314LiveArms.live_large` from the member `a = 1` to every member of the blocked component.

* `blocked_arm`: some arm `x ∈ {b, 9b-1}` of a `Live` buyer meets no positive `a ≤ previous b / intervalCost`.
* `lt_of_member`: for that arm, every positive `a` it meets has `b < intervalCost * (a + 1)`.
* `single_component_bound`: if every positive `n` not meeting `1` meets one fixed `m > 0`, then every
  `Live` buyer is below `intervalCost * (m + 1)`.

So one bad ordinary component carries boundedly many `Live` buyers: the `Source` census counts cuts
between components, not the volume of one component. Nothing here proves a link of the open steps. -/

namespace CollatzConjecture.Row314SourceBlockedArm
open Row314ResidualBuyerRank (Live live_facts)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (intervalCost Gap)
open Row314SmallerTransfers (Meets)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem blocked_arm {b : ℕ} (live : Live b) :
    ∃ x, (x = b ∨ x = 9*b-1) ∧ ∀ a, 0<a → Meets x a → previous b / intervalCost < a := by
  rcases (show (∀ a, 0<a → a ≤ previous b/intervalCost →
        ¬Row314FundedBasin.Path previous (previous b) b a) ∨
      (∀ a, 0<a → a ≤ previous b/intervalCost →
        ¬Row314FundedBasin.Path previous (previous b) (9*b-1) a) from (live_facts live).2.1)
    with lower | upper
  · refine ⟨b, Or.inl rfl, fun a ap meet => ?_⟩
    by_contra hle
    exact lower a ap (Nat.le_of_not_lt hle) (Row314FundedBasin.of_meets meet)
  · refine ⟨9*b-1, Or.inr rfl, fun a ap meet => ?_⟩
    by_contra hle
    exact upper a ap (Nat.le_of_not_lt hle) (Row314FundedBasin.of_meets meet)

theorem lt_of_member {b : ℕ} (live : Live b) :
    ∃ x, (x = b ∨ x = 9*b-1) ∧ ∀ a, 0<a → Meets x a → b < intervalCost*(a+1) := by
  obtain ⟨x, hx, blk⟩ := blocked_arm live
  have phys : b ≤ previous b :=
    Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra (live_facts live).1)
  have pos : 0 < intervalCost := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  refine ⟨x, hx, fun a ap meet => ?_⟩
  have h := blk a ap meet
  have h2 : previous b < a * intervalCost := by
    exact (Nat.div_lt_iff_lt_mul pos).mp h
  calc b ≤ previous b := phys
    _ < a * intervalCost := h2
    _ ≤ intervalCost * (a+1) := by
      rw [Nat.mul_comm a intervalCost]
      exact Nat.mul_le_mul_left _ (Nat.le_succ a)

theorem single_component_bound {b m : ℕ} (live : Live b) (hm : 0 < m)
    (single : ∀ n, 0 < n → ¬Meets n 1 → Meets n m) : b < intervalCost*(m+1) := by
  obtain ⟨x, hx, bound⟩ := lt_of_member live
  have h82 : b % 576 = 82 := (live_facts live).1
  have xpos : 0 < x := by
    rcases hx with e | e <;> rw [e] <;> omega
  by_cases one : Meets x 1
  · exact (bound 1 Nat.one_pos one).trans_le (Nat.mul_le_mul_left _ (by omega))
  · exact bound m hm (single x xpos one)

#print axioms blocked_arm
#print axioms lt_of_member
#print axioms single_component_bound
end CollatzConjecture.Row314SourceBlockedArm
