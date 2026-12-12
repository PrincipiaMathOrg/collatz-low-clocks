import Collatz.Community.Ledger.Row314MatchedPriceAnchors
import Collatz.Community.Ledger.Row314BuyerCentreUnchecked
import Collatz.Community.Ledger.Row314OppositeAnchorChecked

namespace CollatzConjecture.Row314PortablePriceMatchedRays

open Row314CommonRank (parent Guard Paid Below)
open Row314MatchedPriceAnchors (one five)
open Row314MiddleRaise (weight)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield Donors Checked)
open ThreeLowPairRank (Q)
open OriginalPaidRayResidual (Merged)

set_option exponentiation.threshold 2048

/-- At E = Row314BuyerFootprints.Allowed L these definitions reduce to the canonical
Buyer Kept and Explicit definitions. All results hold independently of Allowed. -/
def Kept (E : ℕ → Prop) (b : ℕ) : Prop :=
  Row314StratifiedPrice.Keep LowDonors Donors b ∧ ¬Row314MiddleRaise.Promoted E b

def Explicit (E : ℕ → Prop) (h : ℕ) : Prop := Row314TariffBottom.Tight Shield (Kept E) h ∧
  h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h

/-- Every height-one buyer on this phase satisfies the original Buyer explicit guard. -/
theorem one_explicit (E : ℕ → Prop) (v : ℕ) : Guard (one (1+9*v)) ∧ Explicit E (one (1+9*v)) := by
  let t := 1+9*v
  have even : one t % 2 = 0 := by unfold one Row314OppositeAnchorPayments.ownOneSource; omega
  have cuts := Row314MatchedPriceAnchors.one_cuts t
  refine ⟨Row314MatchedPriceAnchors.one_guard t,Or.inl ⟨even,Row314MatchedPriceAnchors.one_shield t⟩,
    cuts.1,cuts.2,?_⟩
  have ternary : (3:ℕ)^5=243 := by decide +kernel
  simpa only [one,Row314OppositeAnchorPayments.ownOneSource,Nat.mul_assoc,ternary] using
    Row314BuyerCentreUnchecked.noChecked_phase v

/-- Every companion-five buyer in this family is a guarded Kept buyer on the literal Floor. -/
theorem five_explicit (E : ℕ → Prop) (t : ℕ) : Guard (five t) ∧ Explicit E (five t) := by
  have phase : five t % 8 = 7 := by unfold five Row314OppositeAnchorPayments.compFiveSource; omega
  have cuts := Row314MatchedPriceAnchors.five_cuts t
  have unchecked := Row314OppositeAnchorChecked.five_not_checked Donors t
  have address : five t = Row314OppositeAnchorChecked.five t := by
    unfold five Row314OppositeAnchorPayments.compFiveSource Row314OppositeAnchorChecked.five; omega
  refine ⟨Row314MatchedPriceAnchors.five_guard t,Or.inr ⟨phase,Row314MatchedPriceAnchors.five_kept t E⟩,
    cuts.1,cuts.2,?_⟩
  rw [address]; exact unchecked

/-- The comparisons hold on both entire raw families with the exact Buyer induction hypothesis. -/
theorem purchase {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) :
    (∀ v, Below (weight E L) P (parent (one (1+9*v))) → Q P (parent (one (1+9*v)))) ∧
    (∀ t, Below (weight E L) P (parent (five t)) → Q P (parent (five t))) :=
  ⟨fun _ => Row314OppositeAnchorPayments.ownOne_q inv E L _,
   fun _ => Row314OppositeAnchorPayments.compFive_q inv E L _⟩

/-- Each of the two raw families contains an actual paid buyer whose arms never merge at equal clocks. -/
theorem witnesses (E : ℕ → Prop) (L : ℕ) :
    (Guard (one 1) ∧ Explicit E (one 1) ∧ Paid (weight E L) (one 1) ∧ ¬Merged (parent (one 1))) ∧
    (Guard (five 1) ∧ Explicit E (five 1) ∧ Paid (weight E L) (five 1) ∧ ¬Merged (parent (five 1))) := by
  have o := one_explicit E 0
  have f := five_explicit E 1
  have done := Row314MatchedPriceAnchors.opposite_pair E L
  exact ⟨⟨o.1,o.2,done.1⟩,⟨f.1,f.2,done.2⟩⟩

#print axioms one_explicit
#print axioms five_explicit
#print axioms purchase
#print axioms witnesses
end CollatzConjecture.Row314PortablePriceMatchedRays
