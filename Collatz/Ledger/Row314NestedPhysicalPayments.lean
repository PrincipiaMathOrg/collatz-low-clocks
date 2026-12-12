import Collatz.Ledger.Row314NestedPhysicalFamilies

namespace CollatzConjecture.Row314NestedPhysicalPayments
open Row314CommonRank (Below parent)
open Row314OwnTwoLift (OwnOne)
open Row314FootRank (Foot)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NestedSiblingRule (Mark price)
open Row314NestedPhysicalFamilies (Whole physical marked3484 marked3502)
open Row314NestedOutsideShield (outside3484 outside3502)
open Row314BatchRetainedShield (stock)
open ThreeLowPairRank (Q)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private ownOne_admissible live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
open private extended_purchases from Collatz.Community.Ledger.Row314BatchPointed
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

/-- A marked-only payment outside Foot yields the full pointwise purchase for
any promotion on this stock. Unmarked callers use the ordinary height-one purchase. -/
theorem off_foot {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (own : OwnOne b) (off : ¬Foot b)
    (discount : Mark extra b → Below (price extra) P b → Q P b)
    (below : Below (price extra) P b) : Q P b := by
  classical
  by_cases hit : Mark extra b
  · exact discount hit below
  have old : Below stock P b := Row314OwnTwoLift.subset_old_below
    Row314CostlyTerminalLift.admissible (Nat.succ_pos _) (fun _ _ => positive _) hit below
  obtain ⟨h,rfl,guard⟩ := ownOne_admissible b own
  have row : (82+288*h)%576=82 := own.1
  have even : h%2=0 := by omega
  have outside : ¬Shield (parent h) := fun sh =>
    off (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset sh))
  exact (extended_purchases inv).one h even outside (live_of_guard guard) old

/-- Both whole physical progressions are paid for every invariant, whether
or not the physical caller appears in the residual callback. -/
theorem physical_pay {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hit : Whole b)
    (below : Below (price extra) P b) : Q P b := by
  have own := (physical hit).1
  rcases hit with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact off_foot inv own (outside3484 t) (marked3484 inc inv t) below
  · exact off_foot inv own (outside3502 t) (marked3502 inc inv t) below

theorem batch {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : Whole b) : Below Row314BatchPointed.weight P b → Q P b :=
  physical_pay (extra:=Row314BatchPointed.Extra) (fun _ p => p) inv hit

theorem successor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : Whole b) : Below Row314CrossedFloorBatchCriterion.weight P b → Q P b :=
  physical_pay (extra:=Extra) (fun _ p => Or.inl p) inv hit

#print axioms off_foot
#print axioms physical_pay
#print axioms batch
#print axioms successor
end CollatzConjecture.Row314NestedPhysicalPayments
