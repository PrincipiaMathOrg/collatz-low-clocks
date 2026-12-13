-- Community port of Collatz/Ledger/Row314ExternalFrontier.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314ExternalBudget
import Collatz.Community.Ledger.Row314FundedBasin

namespace CollatzConjecture.Row314ExternalFrontier
open Row314CommonRank (Guard Below parent)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous rank External Purchased)
open Row314FloorSourceJointFrontier (Stalled)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open Row314FundedBasin (Path Covered)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Every step or paid helper in a path is priced against the same caller. -/
theorem external_iff_path {c b : ℕ} (one : b%576=82) (marked : External c)
    (oldCost : ¬previous c<previous b) :
    rank c<rank b ↔ Path previous (previous b) c (9*c-1) :=
  (Row314CertifiedBudgetRank.purchase_iff (fun ext => ext one) marked oldCost).trans
    (Row314FundedBasin.supports_iff_path ..)

abbrev intervalCost : ℕ := 2^4096*196609

def Gap (b : ℕ) : Prop :=
  let B := previous b
  (∀ a, 0<a → a≤B/intervalCost → ¬Path previous B b a) ∨
    (∀ a, 0<a → a≤B/intervalCost → ¬Path previous B (9*b-1) a)

theorem gap_iff {b : ℕ} : Gap b ↔ ¬Covered previous b (previous b) := by
  let B := previous b
  have positive : 0 < intervalCost := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  constructor
  · intro avoid hit
    obtain ⟨a,c,lo,hi,ap,cp,bound⟩ := hit
    have room : max a c ≤ B/intervalCost := by
      apply (Nat.le_div_iff_mul_le positive).mpr
      simpa only [intervalCost,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound
    rcases avoid with lower|upper
    · exact lower a ap ((le_max_left a c).trans room) lo
    · exact upper c cp ((le_max_right a c).trans room) hi
  · intro fail
    apply Row314FundedBasin.misses_interval fail
    simpa only [intervalCost,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.div_mul_le_self B intervalCost

theorem basin_pays {b : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Covered previous b (previous b)) : Below rank P b → Q P b :=
  (Row314CertifiedBudgetRank.step_iff inv b).mp
    (Row314FundedBasin.support Row314GlobalLinearPrice.rank_price hit P inv)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed old h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) →
    ¬Row314BatchJointFrontier.Quarter (parent h) → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    Stalled Extra (parent h) → (¬∃ t, parent h=value Row314FloorTerminalAudit.caller t) →
    ¬Row314BatchRationalSquare.Covered old (parent h) → ¬Row314PrepaidFrontier.NewPurchase (parent h) →
    ¬Purchased (parent h) → Gap (parent h) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314PrepaidFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro old h gd cb paid seed ray scales mixed quarter whole stuck special sq prepaid _ _
    exact (Row314CertifiedBudgetRank.step_iff inv (parent h)).mp
      (old h gd cb paid seed ray scales mixed quarter whole stuck special sq prepaid)
  intro rest h gd cb paid seed ray scales mixed quarter whole stuck special sq prepaid
  apply (Row314CertifiedBudgetRank.step_iff inv (parent h)).mpr
  by_cases external : Purchased (parent h)
  · exact Row314ExternalBudget.pay inv external
  by_cases basin : Covered previous (parent h) (previous (parent h))
  · exact basin_pays inv basin
  exact rest h gd cb paid seed ray scales mixed quarter whole stuck special sq prepaid external (gap_iff.mpr basin)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314PrepaidFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms external_iff_path
#print axioms gap_iff
#print axioms basin_pays
#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314ExternalFrontier
