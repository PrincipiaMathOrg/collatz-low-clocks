import Collatz.Ledger.Row314NestedOriginTables
import Collatz.Ledger.Row314NestedOriginBank
import Collatz.Ledger.Row314NestedOutsideShield

namespace CollatzConjecture.Row314NestedPhysicalFamilies
open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (Guard Below Paid parent)
open Row314NestedOriginPurchasing (routes marked_pay)
open Row314NestedOriginTables (table3484 table3502 safe3484 safe3502)
open Row314NestedOriginBank (bank3484 bank3502 bank3484_ok bank3502_ok)
open Row314NestedSiblingPurchases (circuit3484 circuit3502)
open Row314NestedSiblingRule (Base Mark price)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 100000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 4096

theorem all3484 : (List.range 4865).all (routes table3484 bank3484)=true := by decide +kernel
theorem all3502 : (List.range 4865).all (routes table3502 bank3502)=true := by decide +kernel

/-- Each possible discount owner is handled by a circuit whose helpers are
strictly cheaper than the original physical caller at the submitted rank. -/
theorem marked3484 {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (mark : Mark extra (value circuit3484.caller t))
    (below : Below (price extra) P (value circuit3484.caller t)) : Q P (value circuit3484.caller t) :=
  marked_pay safe3484 all3484 bank3484_ok inc inv t mark below

theorem marked3502 {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (mark : Mark extra (value circuit3502.caller t))
    (below : Below (price extra) P (value circuit3502.caller t)) : Q P (value circuit3502.caller t) :=
  marked_pay safe3502 all3502 bank3502_ok inc inv t mark below

def Whole (b : ℕ) : Prop :=
  (∃ t, b=value circuit3484.caller t) ∨ ∃ t, b=value circuit3502.caller t

theorem physical {b : ℕ} (hit : Whole b) : OwnOne b ∧ ∃ h, b=parent h ∧ Guard h := by
  have row : OwnOne b := by
    rcases hit with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · change (460135862761352914+547187354725515264*t)%576=82 ∧
        (460135862761352914+547187354725515264*t)%147456≠65170
      omega
    · change (194437884514605082346386+306354878664883681886208*t)%576=82 ∧
        (194437884514605082346386+306354878664883681886208*t)%147456≠65170
      omega
  exact ⟨row,ownOne_admissible b row⟩

/-- No selected-owner, discount or footprint witness is required from the caller. -/
theorem pay {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (cb : Row314CostlyTerminalLift.Callback (Base extra) (Mark extra) h)
    (hit : Whole (parent h)) (below : Below (price extra) P (parent h)) : Q P (parent h) := by
  rcases hit with ⟨t,eq⟩ | ⟨t,eq⟩
  · have off := eq ▸ Row314NestedOutsideShield.outside3484 t
    have marked := Row314NestedOutsideShield.marked_of_outside cb off
    rw [eq] at marked below ⊢
    exact marked3484 inc inv t marked below
  · have off := eq ▸ Row314NestedOutsideShield.outside3502 t
    have marked := Row314NestedOutsideShield.marked_of_outside cb off
    rw [eq] at marked below ⊢
    exact marked3502 inc inv t marked below

theorem contains {extra b} (cut : Row314NestedSiblingPurchases.Cut extra b) : Whole b := by
  rcases cut with ⟨_,z,_,eq⟩ | ⟨_,z,_,eq⟩
  · exact Or.inl ⟨z,eq⟩
  · exact Or.inr ⟨z,eq⟩

def SuccessorRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Whole (parent h) →
    Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h)

theorem successor_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314NestedSiblingPurchases.SuccessorRemaining P ↔ SuccessorRemaining P := by
  constructor
  · intro prior h g cb old seed _out below
    exact prior h g cb old seed (fun a => _out (contains a)) below
  · intro next h g cb old seed _ below
    by_cases found : Whole (parent h)
    · exact pay (extra:=Extra) (fun _ m => Or.inl m) inv cb found below
    exact next h g cb old seed found below

theorem successor_open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ SuccessorRemaining ReachesOne :=
  Row314NestedSiblingPurchases.successor_open_steps_iff.trans (successor_iff invariant)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Row314BatchPointed.Callback h → ¬Paid Row314BatchPointed.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314Cell28ThreeGates.Whole h →
    ¬Row314TwoDonorCuts.Cut h → ¬Row314BatchSiblingCircuits.Cut (parent h) →
    ¬Row314BatchShieldCrossed.Cut h → ¬Whole (parent h) →
    Below Row314BatchPointed.weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314NestedSiblingPurchases.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h g cb paid seed whole cat sibling cross outside below
    exact prior h g cb paid seed whole cat sibling cross (fun a => outside (contains a)) below
  · intro next h g cb paid seed whole cat sibling cross _ below
    by_cases found : Whole (parent h)
    · exact pay (extra:=Row314BatchPointed.Extra) (fun _ p => p) inv cb found below
    exact next h g cb paid seed whole cat sibling cross found below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314NestedSiblingPurchases.open_steps_iff.trans (remaining_iff invariant)

#print axioms all3484
#print axioms all3502
#print axioms marked3484
#print axioms marked3502
#print axioms physical
#print axioms pay
#print axioms successor_open_steps_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314NestedPhysicalFamilies
