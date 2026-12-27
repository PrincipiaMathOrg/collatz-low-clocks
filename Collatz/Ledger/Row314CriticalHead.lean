import Collatz.Ledger.Row314Ray40ThreeGates
import Collatz.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314CriticalHead
open Row314CommonRank (parent Guard Below)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314CriticalTransfer (Active Inv)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8192

def Head (h : ℕ) : Prop :=
  Source h ∧ ¬Purchased (parent h) ∧
    ∀ t, parent h=value Row314Ray40Expanded.caller t → ¬Row314Ray40ThreeGates.Funded t

theorem step {P : ℕ → Prop} (inv : Inv P) (b : ℕ) :
    (Below old P b → Q P b) ↔ (Below rank P b → Q P b) :=
  (Row314PrepaidRank.step_iff inv b).trans (Row314CertifiedBudgetRank.step_iff inv b)

theorem active_iff (b : ℕ) : Active old b ↔ Active rank b := by
  constructor
  · rintro ⟨v,P,inv,low,bad⟩
    have p : Below rank P b := by
      by_contra no
      exact bad ((step inv b).mpr (fun l => (no l).elim) low)
    exact ⟨v,P,inv,p,bad⟩
  rintro ⟨v,P,inv,low,bad⟩
  have p : Below old P b := by
    by_contra no
    exact bad ((step inv b).mp (fun l => (no l).elim) low)
  exact ⟨v,P,inv,p,bad⟩

/-- Every exclusion in the current head is rechecked at its actual
caller. In particular no change of budget is inferred by monotonicity. -/
theorem guards {b : ℕ} (a : Active old b) : ∃ h, b=parent h ∧ Head h := by
  obtain ⟨h,rfl,gd,cb,paid,seed⟩ := Row314CriticalOriginal.critical a
  obtain ⟨_,P,inv,low,bad⟩ := a
  have fail : ¬ (Below old P (parent h) → Q P (parent h)) := fun step => bad (step low)
  have pre : ¬ (Below previous P (parent h) → Q P (parent h)) :=
    fun act => fail ((Row314PrepaidRank.step_iff inv _).mpr act)
  have ext : ¬ (Below Row314ExternalBudget.rank P (parent h) → Q P (parent h)) :=
    fun act => pre ((Row314CertifiedBudgetRank.step_iff inv _).mpr act)
  have current : ¬ (Below rank P (parent h) → Q P (parent h)) :=
    fun act => fail ((step inv _).mpr act)
  refine ⟨h,rfl,⟨gd,cb,paid,seed,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun hit => bad (Row314BatchFloorRay16.successor_pay inv hit low)
  · rintro ⟨one,hit,m,r,reg,addr⟩
    exact bad (Row314BatchFloorAllScales.pay (extra:=Extra) inv reg addr one hit low)
  · rintro ⟨one,hit⟩
    exact bad (Row314BatchMixedPrice.pay (extra:=Extra) inv one hit low)
  · exact fun hit => bad (Row314BatchJointFrontier.quarter_pay inv hit low)
  · exact fun hit => bad (Row314NestedPhysicalPayments.successor inv hit low)
  · by_contra no
    exact bad (Row314FloorSourceJointFrontier.pay (extra:=Extra) (fun _ p => Or.inl p) inv
      (Row314CostedPointed.only_height_one cb) no low)
  · rintro ⟨t,eq⟩
    apply bad
    rw [eq] at low ⊢
    exact Row314FloorTerminalPayment.physical_pay inv t low
  · exact fun hit => bad (Row314BatchRationalSquare.pay inv hit low)
  · exact fun hit => pre (Row314PrepaidFrontier.pay inv hit)
  · exact fun hit => ext (Row314ExternalBudget.pay inv hit)
  · exact Row314ExternalFrontier.gap_iff.mpr (fun hit => ext (Row314ExternalFrontier.basin_pays inv hit))
  · exact fun hit => current (Row314ResidualBuyerRank.pay inv hit)
  intro t eq hit
  apply current
  rw [eq]
  exact Row314Ray40ThreeGates.pay inv hit

theorem head_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h, Head h → ¬Active old (parent h)) := by
  constructor
  · intro done h _ a
    obtain ⟨_,P,inv,_,bad⟩ := a
    have all := collatz_of_open_steps done.1 done.2
    have label (n : ℕ) (pos : 0<n) : P n ↔ P 1 := by
      obtain ⟨j,e⟩ := (reachesOne_iff_shortcut n).mp (all n pos)
      suffices P n ↔ P (shortcutStep^[j] n) by rwa [e] at this
      clear e
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
    exact bad ((label (parent h) (by unfold parent; omega)).trans
      (label (9*parent h-1) (by unfold parent; omega)).symm)
  intro none
  apply Row314Ray40ThreeGates.open_steps_iff.mpr
  intro h source unpaid veto
  apply (step invariant _).mp
  intro below
  by_contra bad
  exact none h ⟨source,unpaid,veto⟩
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,below,bad⟩

#print axioms active_iff
#print axioms guards
#print axioms head_iff
end CollatzConjecture.Row314CriticalHead
