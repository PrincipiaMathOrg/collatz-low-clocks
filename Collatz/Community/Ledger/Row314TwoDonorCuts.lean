import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.TwoHelperIndependentFloor

namespace CollatzConjecture.Row314TwoDonorCuts

open ThreeLowPairRank (Q)
open TwoHelperCatalog (B D E minimumFee)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TariffBottom (parent)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 2048
set_option maxRecDepth 36000

/-- Gate four of book 729/591 is paid for by the first ticket of replacement 243/119. -/
theorem caller_shield (t : ℕ) : Shield (B 1 t) := by
  let u := 1785380909+4294967296*t
  let buyer := 5997508687785394+14427791579676672*t
  have g : B 1 t=48668050+26873856*u := by
    change 47980069502283154+115422332637413376*t=_
    dsimp [u]; omega
  have src : buyer=6083506+3359232*u := by dsimp [buyer,u]; omega
  have low : CheapSix buyer := by
    apply Or.inl
    refine ⟨by dsimp [buyer]; omega, Row314IndependentOwnOne.replace243_119,
      .breplace243_119, Row314IndependentOwnOne.replace243_119[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),4519245429+10871635968*t,?_⟩
    change buyer=1977778+1327104*(4519245429+10871635968*t)
    dsimp [buyer]; omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_591,.of729_591,by decide +kernel,
      Row314FootRank.b729_591[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change B 1 t%26873856=48668050%26873856
    rw [g]; simp [Nat.add_mod]
  · exact Or.inr ⟨buyer,low,_,_,Row314CarrySix.Book.b729_591,
      Row314FootRank.b729_591[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),u,src,g⟩

theorem h1_weight (allowed : ℕ → Prop) (L n : ℕ) (one : n%576=82) (held : Shield n) :
    Row314MiddleRaise.weight allowed L n = 2^30*n := by
  have stays : ¬Row314MiddleRaise.Promoted allowed n := fun p => by
    have := p.1
    omega
  rw [Row314MiddleRaise.weight_eq stays]
  exact TwoHelperCatalogCarry.at_one (A:=LowDonors) (X:=Donors) grade L n one held

/-- Both helpers are priced at the original caller for every permitted Middle promotion. -/
theorem covered (allowed : ℕ → Prop) (L : ℕ) {i : Fin 10} (outside : i ≠ 4) (t : ℕ) :
    TwoHelperCatalog.Covered (Row314MiddleRaise.weight allowed L) (B i t) := by
  obtain ⟨sd,se⟩ := TwoHelperCatalogCarry.donor_shields (R:=CheapSix) (fun _ h => Or.inl h) i t
  obtain ⟨dr,er,cap⟩ := TwoHelperCatalogCarry.residues i t
  refine ⟨i,t,rfl,?_,(h1_weight allowed L _ dr sd).le,(h1_weight allowed L _ er se).le⟩
  by_cases one : i=1
  · subst i
    have phase : B 1 t % 576 = 82 := by
      change (47980069502283154+115422332637413376*t)%576=82
      omega
    rw [h1_weight allowed L _ phase (caller_shield t)]
    exact Nat.mul_le_mul_right _ cap
  obtain ⟨five,ordinary⟩ := TwoHelperIndependentFloor.height_two one t
  have fee := TwoHelperCatalogCarry.at_five_off_floor (R:=CheapSix) (X:=Donors)
    grade L _ five ordinary (TwoHelperIndependentFloor.no_floor outside t)
  exact (Nat.mul_le_mul_right _ (cap.trans (by decide : (2:ℕ)^30≤2^65))).trans
    (fee.trans (Row314MiddleRaise.weight_le allowed L _))

def Cut (h : ℕ) : Prop := ∃ i : Fin 10, i≠4 ∧ ∃ t : ℕ, parent h=B i t

/-- Restrict the same-rank residual, preserving its existing Paid guard at each caller. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314MiddleFootprints.Explicit h →
    ¬Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h → ¬Cut h →
    Row314TariffBottom.Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff (L : ℕ) {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h ⟨tight,sp,six,checked⟩ paid _
    exact old h tight sp six paid checked
  intro rest h tight sp six paid checked below
  by_cases cut : Cut h
  · obtain ⟨i,outside,t,eq⟩ := cut
    apply TwoHelperCatalog.pays inv _ below
    rw [eq]
    exact covered _ _ outside t
  exact rest h ⟨tight,sp,six,checked⟩ paid cut below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff L invariant)

/-- The same nine cuts at the buyer-specific successor, with its actual Paid filter. -/
def BuyerRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h →
    ¬Row314CommonRank.Paid (Row314BuyerFootprints.weight L) h → ¬Cut h →
    Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P h

theorem buyer_remaining_iff (L : ℕ) {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BuyerFootprints.Remaining L P ↔ BuyerRemaining L P := by
  constructor
  · intro old h ⟨tight,sp,six,checked⟩ paid _
    exact old h tight sp six paid checked
  intro rest h tight sp six paid checked below
  by_cases cut : Cut h
  · obtain ⟨i,outside,t,eq⟩ := cut
    apply TwoHelperCatalog.pays inv _ below
    rw [eq]
    exact covered _ _ outside t
  exact rest h ⟨tight,sp,six,checked⟩ paid cut below

theorem open_steps_iff_buyer_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ BuyerRemaining L ReachesOne :=
  (Row314BuyerFootprints.open_steps_iff_remaining big).trans (buyer_remaining_iff L invariant)

#print axioms caller_shield
#print axioms covered
#print axioms open_steps_iff_remaining
#print axioms open_steps_iff_buyer_remaining
end CollatzConjecture.Row314TwoDonorCuts
