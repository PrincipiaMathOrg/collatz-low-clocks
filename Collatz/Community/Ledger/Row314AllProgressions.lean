-- Community port of Collatz/Ledger/Row314AllProgressions.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314ExternalFrontier
import Collatz.Community.Ledger.Row314BinaryProgressions

namespace CollatzConjecture.Row314AllProgressions
open Function
open Row314ExternalBudget (previous rank)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314ExternalFrontier (Gap intervalCost)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- On every physical input progression, two fixed forward clocks bring
    both arms into the affordable interval on one entire binary refinement. -/
theorem inside {a s : ℕ} (ap : 0<a) (sp : 0<s) :
    ∃ m r : ℕ, 0<r ∧ ∀ z : ℕ, let b := a+s*(r+2^m*z)
      Row314BudgetBasin.Inside b b := by
  obtain ⟨m,r,i,j,rp,both⟩ := Row314BinaryProgressions.pair ap sp intervalCost
  refine ⟨m,r,rp,?_⟩
  intro z
  let b := a+s*(r+2^m*z)
  obtain ⟨⟨xp,xb⟩,yp,yb⟩ := both z
  let x := shortcutStep^[i] b
  let y := shortcutStep^[j] (9*b-1)
  have bound : intervalCost*max x y < b := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]; exact yb
    · rw [max_eq_left h]; exact xb
  refine ⟨x,y,⟨i,0,rfl⟩,⟨j,0,rfl⟩,xp,yp,?_⟩
  exact (Nat.mul_assoc ..).symm.le.trans bound.le

/-- Every progression contained in physical row 314 has a whole binary
    refinement that is genuinely discharged at the latest common rank. -/
theorem certified {a s : ℕ} (ap : 0<a) (sp : 0<s) (row : ∀ t, (a+s*t)%288=82) :
    ∃ m r : ℕ, 0<r ∧ ∀ z : ℕ, let b := a+s*(r+2^m*z)
      previous b=b ∧ ¬Gap b ∧
      ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → Below rank P b → Q P b := by
  obtain ⟨m,r,rp,hit⟩ := inside ap sp
  refine ⟨m,r,rp,?_⟩
  intro z
  let b := a+s*(r+2^m*z)
  have physical : b≤Row314PrepaidFrontier.old b := Row314LargeReentry.physical Extra (row _)
  have cert := Row314BudgetBasin.support Row314GlobalLinearPrice.old_price (hit z)
  have eq : previous b=b := Row314PrepaidRank.at_prepaid physical cert
  have paid : Row314FundedBasin.Covered previous b (previous b) := by
    rw [eq]
    exact Row314FundedBasin.of_inside (hit z)
  exact ⟨eq,fun gap => Row314ExternalFrontier.gap_iff.mp gap paid,
    fun P inv => Row314ExternalFrontier.basin_pays inv paid⟩

/-- A nonempty residual cannot contain a full arithmetic progression in
    physical row 314, even after restricting the original parameter. -/
theorem no_whole_gap {a s : ℕ} (ap : 0<a) (sp : 0<s) (row : ∀ t, (a+s*t)%288=82) :
    ¬ ∀ t, Gap (a+s*t) := by
  obtain ⟨m,r,_,all⟩ := certified ap sp row
  exact fun whole => (all 0).2.1 (whole _)

#print axioms inside
#print axioms certified
#print axioms no_whole_gap
end CollatzConjecture.Row314AllProgressions
