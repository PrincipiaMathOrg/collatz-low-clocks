import Collatz.Community.Ledger.Row314CrossedQuarterCriterion
import Collatz.Community.Ledger.Row314CrossedBatchFrontier
import Collatz.Community.Ledger.Row314BatchMixedPrice
import Collatz.Community.Ledger.Row314NestedPhysicalCriterion

namespace CollatzConjecture.Row314BatchJointFrontier

open Row314CommonRank (Guard Below parent)
open Row314CrossedFloorBatchCriterion (weight)
open Row314DirectShieldCrossings (Root)
open ThreeLowPairRank (Q)
open private Callback Extra Discounted discounted_iff from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

/-- A direct-table caller remains undiscounted on the CrossedFloor successor. -/
theorem direct_unmarked {f : Root} {v : ℕ} (hit : Row314DirectCrossedTable.Covered f v) :
    ¬Discounted (f.buyer v) := by
  intro marked
  obtain ⟨own,h,guard,prior,_,_,row,terminal,bound⟩ := (discounted_iff _).mp marked
  exact Row314DirectBatchCertified.unmarked hit ⟨own,h,guard,prior,row,terminal,bound⟩

private noncomputable local instance : DecidablePred Discounted := fun x => Classical.propDecidable (Discounted x)

/-- Every continuation of the 1,804 table cells buys its crossed helper at the successor price. -/
theorem direct_purchase {f : Root} {v : ℕ} (hit : Row314DirectCrossedTable.Covered f v) :
    Original54CrossedRank.Swapped weight (f.buyer v) := by
  have unmarked := direct_unmarked hit
  obtain ⟨r,k,j,z,rfl,ok⟩ := Row314DirectCrossedTable.witness hit
  apply Row314DirectShieldCrossings.purchase ok z
  have old := Row314DirectShieldCrossings.promotion_order f (r+2^k*z) (fun _ => False) ThreeRow224Closed.scale
  rw [empty_promotion] at old
  exact Row314UnmarkedPurchases.strict_at_unmarked Row314CostlyTerminalLift.admissible (Nat.succ_pos _)
    (fun h _ => positive (parent h)) unmarked _ old

theorem direct_paid {h : ℕ} (hit : Row314CrossedBatchFrontier.Direct h) : Row314PaidCrossed.PaidCrossed weight h := by
  obtain ⟨f,v,eq,cell⟩ := hit
  obtain ⟨d,i,j,k,l,dp,dr,lt,up,low⟩ := direct_purchase cell
  apply Or.inr
  unfold Row314PaidCrossed.Crossed
  rw [eq]
  exact ⟨d,dp,dr,lt,⟨k,l,low⟩,⟨i,j,up⟩⟩

def Quarter (b : ℕ) : Prop := ∃ s : ℕ, b=8297248978+10871635968*s ∧
  (s%9 ∈ [3,6] ∨ s%27 ∈ [2,9,17,18,19,23,25] ∨
   s%81 ∈ [0,1,5,14,32,35,37,38,43,54,59,65] ∨
   s%243 ∈ [7,16,22,27,28,41,55,67,74,88,94,115,122,136,148,149,175,178,188,202,215,236,242])

theorem quarter_pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b : ℕ} (hit : Quarter b) : Below weight P b → Q P b := by
  obtain ⟨s,rfl,part⟩ := hit
  exact Row314UndiscountedQuarterFamilies.children_paid (Extra:=Extra) inv s part

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) →
    ¬Quarter (parent h) → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314BatchMixedPrice.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h guard cb unpaid seed ray scales mixed _ _ below
    exact prior h guard cb unpaid seed ray scales mixed below
  intro rest h guard cb unpaid seed ray scales mixed below
  by_cases q : Quarter (parent h)
  · exact quarter_pay inv q below
  by_cases nested : Row314NestedPhysicalFamilies.Whole (parent h)
  · exact Row314NestedPhysicalPayments.successor inv nested below
  exact rest h guard cb unpaid seed ray scales mixed q nested below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchMixedPrice.open_steps_iff.trans (remaining_iff invariant)

#print axioms direct_unmarked
#print axioms direct_purchase
#print axioms direct_paid
#print axioms quarter_pay
#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchJointFrontier
