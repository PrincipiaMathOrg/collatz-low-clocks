import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314Floor127PromotionAudit

/-!
# Shield-conditioned promotion of row 314 companion-five helpers

Successor proposed by @mali (n-cc230d0d92). This proof adapts the original
Row314MiddleRaise, MiddleOwnOne, MiddleMenus, MiddleLegacy, MiddleDirectMenu
and MiddleFootprints proofs and reuses @kelvinleung's Floor127PromotionAudit.
All original grade tables, donor predicates, 53 named cuts, the Shield
closure and the tariff criterion are imported from the ledger.

Only a live Shield buyer needs the cheap 127 receipt in source226. At all
other buyers the old donor exclusions still apply. The final equivalence
uses one weight for both residual callbacks. The exact difference of the
explicit guards is separate from the rank-dependent Paid predicate.
-/

namespace CollatzConjecture.Row314ShieldFloor
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Keep Middle Floor middleCharge highCharge baseCharge)
open Row314TariffBottom (parent)
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

open Row314MiddleRaise (old)
open Row314MiddleFootprints (Allowed)
set_option maxHeartbeats 4000000

abbrev Floor' := Row314Floor127PromotionAudit.FloorPrime

theorem floor_subset {b : ℕ} (hit : Floor' b) : Floor LowDonors b := by
  rcases hit with a|⟨t,eq,shield⟩|image
  · exact Or.inl a
  · exact Or.inr (Or.inl ⟨t,eq,Row314RebookedFootprints.shield_foot
      (Row314CarrySixShield.subset shield)⟩)
  · exact Or.inr (Or.inr image)

def Promoted' (E : ℕ → Prop) (b : ℕ) : Prop :=
  b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b ∧ Keep LowDonors Donors b ∧ ¬Floor' b ∧ E b
noncomputable def price' (E : ℕ → Prop) (b : ℕ) : ℕ := by
  classical
  exact if Promoted' E b then highCharge else old b
noncomputable abbrev weight' (E : ℕ → Prop) (L : ℕ) := Row314TariffBottom.weight Row314FootRank.high (price' E) L

theorem on {E b} (hit : Promoted' E b) : price' E b=highCharge := by
  classical
  simp [price',hit]
theorem off {E b} (hit : ¬Promoted' E b) : price' E b=old b := by
  classical
  simp [price',hit]
theorem non_five {E b} (n : b%2304≠2098) : price' E b=old b := off (fun h => n h.1)
theorem at_floor {E b} (floor : Floor' b) : price' E b=old b := off (fun h => h.2.2.2.1 floor)

theorem old_le (E : ℕ → Prop) (b : ℕ) : old b ≤ price' E b := by
  by_cases h : Promoted' E b
  · rw [on h]
    obtain ⟨five,nr,keep,_,_⟩ := h
    rw [old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact (Row314StratifiedPrice.at_kept grade five nr keep).trans (by decide)
  exact (off h).ge

theorem positive (E : ℕ → Prop) (b : ℕ) : 0 < price' E b :=
  (Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade b).trans_le (old_le E b)

theorem protected_tariff (E : ℕ → Prop) :
    Row314TariffBottom.Protected Row314FootRank.high (price' E) := by
  have prior := Row314TwoFamilyPrice.protected_tariff CheapSix Shield LowDonors Donors grade
  refine ⟨prior.positive,?_,?_⟩
  · intro b
    by_cases hit : Promoted' E b
    · rw [on hit]
      have pos : 0< Row314CompSixRank.price b := by
        unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
        split_ifs <;> decide
      exact (by decide : highCharge ≤ Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ pos)
    rw [off hit]; exact prior.dominated b
  · intro b nr
    rw [off (fun h => h.2.1 nr)]
    exact prior.fixed b nr

theorem five_tariff (E : ℕ → Prop) : Row314CompFiveHigh.Tariff (price' E) baseCharge := by
  have prior := Row314TwoFamilyPrice.compFive_tariff CheapSix Shield LowDonors Donors grade
  refine ⟨by decide,?_,?_⟩
  · intro b nr
    by_cases hit : Promoted' E b
    · rw [on hit]; exact le_rfl
    rw [off hit]; exact prior.ordinary _ nr
  · intro b nr notFive
    rw [non_five notFive]
    exact prior.off _ nr notFive

theorem comp_five {E P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {L h : ℕ}
    (cls : h%8=7) (free : ¬(Keep LowDonors Donors (parent h) ∧ ¬Promoted' E (parent h)))
    (live : Live (parent h)) (below : TriplingAgreementBelowWith (weight' E L) P (parent h)) : Q P (parent h) := by
  apply Row314CompFiveHigh.compFive_paid (five_tariff E) inv cls live _ below
  classical
  by_cases hit : Promoted' E (parent h)
  · rw [on hit]; exact le_rfl
  have outside : ¬Keep LowDonors Donors (parent h) := fun k => free ⟨k,hit⟩
  rw [off hit]
  have six : (parent h)%4608≠946 := by unfold parent; omega
  have one : (parent h)%576≠82 := by unfold parent; omega
  have five : (parent h)%2304=2098 := by unfold parent; omega
  rw [old,Row314TwoFamilyPrice.off_six grade six,Row314FlexiblePrice.at_not_one grade one]
  by_cases raised : Row314OwnThreeFourFive.Raised (parent h)
  · rw [Row314StratifiedPrice.at_protected grade raised,Row314FootRank.price,if_pos raised]
    have pos : 0< Row314CompSixRank.price (parent h) := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact (by decide : baseCharge*Row314CompFiveHigh.unit≤ Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ pos)
  exact (Row314StratifiedPrice.at_high grade five raised outside).ge

theorem weight_eq {E b} (hit : ¬Promoted' E b) (L : ℕ) :
    weight' E L b=Row314TwoFamilyIndependentFootprints.weight L b := by
  by_cases active : Live b ∧ b%288=82
  · simp only [weight',Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,
      Row314TariffBottom.weight,ThreeRow314Price.at_open314 active.1 active.2,off hit]
  simp only [weight',Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,
    Row314TariffBottom.weight,ThreeRow314Price.at_protected active]

theorem weight_le (E : ℕ → Prop) (L b : ℕ) :
    Row314TwoFamilyIndependentFootprints.weight L b ≤ weight' E L b := by
  by_cases active : Live b ∧ b%288=82
  · simp only [weight',Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 active.1 active.2]
    exact Nat.mul_le_mul_right _ (old_le E b)
  simp only [weight',Row314TwoFamilyIndependentFootprints.weight,Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,
    ThreeRow314Price.at_protected active,le_refl]

def Kept' (b : ℕ) : Prop := Keep LowDonors Donors b ∧ ¬Promoted' Allowed b

theorem promotion_preserved {E : ℕ → Prop} {b : ℕ} (hit : Row314MiddleRaise.Promoted E b) :
    Promoted' E b := by
  obtain ⟨five,nr,mid,off,eligible⟩ := hit
  exact ⟨five,nr,(Row314TwoFamilyIndependentFootprints.protected_five_iff b).mpr (Or.inr mid),
    fun h => off (floor_subset h),eligible⟩

theorem kept_subset {b : ℕ} (k : Kept' b) : Row314MiddleFootprints.Kept b :=
  ⟨k.1,fun h => k.2 (promotion_preserved h)⟩

end CollatzConjecture.Row314ShieldFloor

namespace CollatzConjecture.Row314ShieldFloor.Own
open Row314MiddleOwnOne (FiveDonor paid_of_fee)

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)

theorem paid {E : ℕ → Prop} (guard : ∀ b, FiveDonor b → ¬Row314ShieldFloor.Promoted' E b)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (outside : ¬Shield (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.weight' E L) P (82+288*h)) : Q P (82+288*h) := by
  apply paid_of_fee (fee:=Row314ShieldFloor.price' E) _ inv family _ live below
  · have old := Row314IndependentOwnOne.flexible (S:=Shield) (A:=LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
        (fun _ h => h.2.elim) (fun _ h => Or.inr (Or.inl h))
    constructor
    · intro b one
      rw [Row314ShieldFloor.non_five (by omega),Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega)]
      exact old.own b one
    · intro b nr sup active
      have five := active.1
      rw [Row314ShieldFloor.off (guard _ active),Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega)]
      exact old.five b nr sup
    · intro b nr one five used
      rw [Row314ShieldFloor.non_five five,Row314MiddleRaise.old]
      by_cases isSix : b%4608=946
      · rw [Row314TwoFamilyPrice.low_six grade isSix (show CheapSix b from Or.inl (used isSix))]
        decide
      rw [Row314TwoFamilyPrice.off_six grade isSix]
      exact old.other b nr one five
  · change _ ≤ Row314ShieldFloor.price' E (82+288*h)
    rw [Row314ShieldFloor.non_five (by omega),Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega)]
    exact (Row314FlexiblePrice.at_grade grade (by omega) outside).ge
end CollatzConjecture.Row314ShieldFloor.Own

namespace CollatzConjecture.Row314ShieldFloor.Menus
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314ShieldFloor (Promoted' price' weight')
open Row314TariffBottom (parent)
set_option exponentiation.threshold 2048
set_option maxRecDepth 15000

theorem no_five (E : ℕ → Prop) : Row314SixWithoutFive.Tariff (price' E) := by
  constructor
  · intro b six
    rw [Row314ShieldFloor.non_five (by omega),Row314MiddleRaise.old]
    by_cases hit : CheapSix b
    · rw [Row314TwoFamilyPrice.low_six grade six hit]; decide
    rw [Row314TwoFamilyPrice.high_six grade six hit]; decide
  · intro b nr five six
    rw [Row314ShieldFloor.non_five five,Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade six]
    by_cases one : b%576=82
    · exact (Row314FlexiblePrice.own_cap grade one).trans (Row314FootRank.factor_mono (Row314TwoFamilyPrice.grade_bound _))
    rw [Row314FlexiblePrice.at_not_one grade one,Row314StratifiedPrice.at_noncomp5 grade five]
    simp only [Row314FootRank.price,if_neg nr,if_neg six,if_neg one]; decide

theorem expensive {E : ℕ → Prop} {b : ℕ} (six : b%4608=946) (high : ¬CheapSix b) :
    2^600≤ price' E b := by
  rw [Row314ShieldFloor.non_five (by omega),Row314MiddleRaise.old,Row314TwoFamilyPrice.high_six grade six high]
  exact le_rfl

private theorem floor_fix {E b} (a : LowDonors b) : ¬ Promoted' E b := fun h => h.2.2.2.1 (Or.inl a)

theorem cheap (E : ℕ → Prop) (L : ℕ) : Row314CheapFlex.Menu (weight' E L) := by
  have was := Row314TwoFamilyMenus.cheap (R:=CheapSix) (S:=Shield) (X:=Donors) grade L
    (fun _ h => Or.inl h : ∀ b, Row314FootCallerCheap.Called b → LowDonors b)
  constructor
  intro b c one lb called lc five nr size
  rw [Row314ShieldFloor.weight_eq (b:=c) (floor_fix (Or.inl called)) L]
  exact (was.buy _ _ one lb called lc five nr size).trans_le (Row314ShieldFloor.weight_le E L b)

theorem interior (E : ℕ → Prop) (L : ℕ) : Row314ConditionalInterior.Menu Shield (weight' E L) := by
  have was := Row314TwoFamilyMenus.interior (R:=CheapSix) (S:=Shield) (X:=Donors) grade L
    (fun _ _ h e => .next h e) (fun _ h => Or.inr (Or.inl h) : ∀ b, Row314JointInterior.Donors b → LowDonors b)
  constructor
  · intro b c on edge caller lb lc donor foot congr less
    rw [Row314ShieldFloor.weight_eq (b:=c) (floor_fix (Or.inr (Or.inl donor))) L]
    exact (was.smaller_one _ _ on edge caller lb lc donor foot congr less).trans_le (Row314ShieldFloor.weight_le E L b)
  · intro b c on caller lb lc donor row nr six one less
    rw [Row314ShieldFloor.weight_eq (b:=c) (floor_fix (Or.inr (Or.inl donor))) L]
    exact (was.bounded_other _ _ on caller lb lc donor row nr six one less).trans_le (Row314ShieldFloor.weight_le E L b)

theorem virtual {E P : ℕ → Prop} {L v : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (hit : Row314VirtualLocalRays.Cells LowDonors Donors grade v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (weight' E L) P (2098+2304*v)) :
    Q P (2098+2304*v) := by
  apply Row314VirtualTariff.covered inv _ _ live below
  · intro b donor five good
    have low : LowDonors b := Or.inr (Or.inr (Or.inr donor))
    rw [Row314ShieldFloor.at_floor (Or.inl low),Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact (Row314StratifiedPrice.of_A grade five good low).le
  apply Row314VirtualTariff.of_local _ hit
  intro b five
  apply le_trans _ (Row314ShieldFloor.old_le E b)
  rw [Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
end CollatzConjecture.Row314ShieldFloor.Menus

namespace CollatzConjecture.Row314ShieldFloor.LegacyMenu
open Row314MiddleLegacy (Legacy)
open Row314StratifiedPrice
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314CommonRank (Paid)
open private donorLive from Collatz.Community.Ledger.Row314SmallerTransfers
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
private theorem source226 {E : ℕ → Prop} {L : ℕ}
    (t : ℕ) (shield : Shield (parent (226+512*t))) : Paid (Row314ShieldFloor.weight' E L) (226+512*t) := by
  have required := Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shield)
  let a : TriplingLowerAffineForm := ⟨65170,147456⟩
  let c : TriplingLowerAffineForm := ⟨36658,82944⟩
  apply Row314CompSixCuts.path (a:=a) (c:=c) (j:=127+288*t) (i:=10) (k:=6) (n:=14) (l:=10) t
  · dsimp [a,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have keep : Keep LowDonors Donors (parent (127+288*t)) := Or.inr (Or.inl ⟨t,rfl,required⟩)
    have helper : price LowDonors Donors grade (parent (127+288*t))=1 :=
      Row314StratifiedPrice.at_floor grade (by unfold parent Row314JointPrice.parent; omega)
        (by unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega)
        keep (.inr (.inl ⟨t,rfl,required⟩))
    have floor : Floor' (parent (127+288*t)) := Or.inr (Or.inl ⟨t,rfl,shield⟩)
    rw [Row314ShieldFloor.at_floor floor]
    apply le_trans _ (Row314ShieldFloor.old_le E _)
    unfold Row314MiddleRaise.old
    rw [Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega),helper]
    exact Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade _
  · exact Row314ShieldFloor.positive E _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source4775 {E : ℕ → Prop} {L : ℕ} (guard : ∀ b, Legacy b → ¬Row314ShieldFloor.Promoted' E b)
    (t : ℕ) (required : Keep LowDonors Donors (parent (4775+8192*t))) : Paid (Row314ShieldFloor.weight' E L) (4775+8192*t) := by
  let a : TriplingLowerAffineForm := ⟨1375282,2359296⟩
  let c : TriplingLowerAffineForm := ⟨290098,497664⟩
  apply Row314CompSixCuts.path (a:=a) (c:=c) (j:=1007+1728*t) (i:=14) (k:=7) (n:=18) (l:=11) t
  · dsimp [a,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · classical
    rw [Row314ShieldFloor.off (guard _ ⟨t,rfl,required⟩)]
    apply le_trans _ (Row314ShieldFloor.old_le E _)
    unfold Row314MiddleRaise.old
    rw [Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega),
        Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega)]
    have base : Row314JointPrice.Base (Row314StratifiedPrice.Extra LowDonors Donors) (parent (4775+8192*t)) := by
      rcases required with b|⟨j,e,_⟩|⟨j,e,_⟩
      · exact b
      all_goals change 82+288*(4775+8192*t)=82+288*(_) at e; omega
    have keep : Keep LowDonors Donors (parent (1007+1728*t)) := .inr (.inr ⟨t,rfl,base⟩)
    have hd : parent (1007+1728*t)%2304=2098 := by unfold parent Row314JointPrice.parent; omega
    have hs : parent (4775+8192*t)%2304=2098 := by unfold parent Row314JointPrice.parent; omega
    have gd : ¬Row314OwnThreeFourFive.Raised (parent (1007+1728*t)) := by
      unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega
    have gs : ¬Row314OwnThreeFourFive.Raised (parent (4775+8192*t)) := by
      unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega
    by_cases low : Floor LowDonors (parent (4775+8192*t))
    · have srcA : LowDonors (parent (4775+8192*t)) := by
        rcases low with v|⟨u,e,_⟩|⟨u,e,_⟩
        · exact v
        all_goals change 82+288*(4775+8192*t)=82+288*(_) at e; omega
      have hp := Row314StratifiedPrice.at_floor grade hd gd keep (.inr (.inr ⟨t,rfl,srcA⟩))
      exact hp.symm ▸ Row314StratifiedPrice.positive LowDonors Donors grade _
    by_cases mid : Middle (parent (4775+8192*t))
    · have foot : Row314FootRank.Foot (parent (4775+8192*t)) := by
        rcases mid with f|⟨u,e,_⟩
        · exact f
        change 82+288*(4775+8192*t)=82+288*(_) at e
        omega
      have hp := at_middle grade hd gd keep (.inr ⟨t,rfl,foot⟩)
      have sp : price LowDonors Donors grade (parent (4775+8192*t))=middleCharge := by simp [price,hs,gs,required,low,mid]
      exact sp.symm ▸ hp
    have sp : price LowDonors Donors grade (parent (4775+8192*t))=gradeCharge := by simp [price,hs,gs,required,low,mid]
    exact sp.symm ▸ at_kept grade hd gd keep
  · exact Row314ShieldFloor.positive E _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega


theorem paid {E P : ℕ → Prop} {L : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (guard : ∀ b, Legacy b → ¬Row314ShieldFloor.Promoted' E b) {h : ℕ}
    (tight : Row314TariffBottom.Tight Shield (Keep LowDonors Donors) h) (named : Row314CompSixCuts.Six h) :
    Row314TariffBottom.Goal (Row314ShieldFloor.weight' E L) P h := by
  obtain ⟨t,tag⟩ := named
  rcases tag with e|e|e|e|e|e <;> subst h <;> rcases tight with ⟨one,fo⟩|⟨five,keep⟩
  all_goals first | omega | skip
  · exact Row314CommonRank.pay inv (source226 t fo)
  · exact Row314CommonRank.pay inv (source4775 guard t keep)
end CollatzConjecture.Row314ShieldFloor.LegacyMenu

namespace CollatzConjecture.Row314ShieldFloor.Direct
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (Donors)

/-- Preserving only the four physical middle-priced helper progressions
retains the direct comparisons when arbitrary other middle callers are raised. -/
theorem menu {E : ℕ → Prop} {L : ℕ}
    (keep : ∀ b, Row314RaisedFiveLower.MiddleImages b → ¬ Row314ShieldFloor.Promoted' E b) :
    Row314RaisedFiveLower.Menu LowDonors Donors grade L
      (Row314TwoFamilyIndependentFootprints.weight L) (Row314ShieldFloor.weight' E L) := by
  constructor
  · exact Row314TwoFamilyLower.menu (fun _ h => Row314CarrySixShield.direct h)
      (fun _ h => Or.inr (Or.inr h))
  · intro b _ off
    exact (Row314ShieldFloor.weight_eq (fun h => off h.1) L).le
  · intro b _ _ covered
    apply (Row314ShieldFloor.weight_eq ?_ L).le
    rcases covered with a|m
    · exact fun h => h.2.2.2.1 (Or.inl a)
    · exact keep _ m
  · intro b _ _
    exact Row314ShieldFloor.weight_le E L b
end CollatzConjecture.Row314ShieldFloor.Direct

namespace CollatzConjecture.Row314ShieldFloor
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TariffBottom (parent)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

open Row314MiddleFootprints (Allowed)
noncomputable abbrev joint (L : ℕ) := weight' Allowed L
abbrev Remaining' (L : ℕ) (P : ℕ → Prop) := Row314TariffBottom.Sparse (joint L) Shield Kept' Checked P

private theorem six {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (family : h%16=3) (live : Live (parent h)) (below : TriplingAgreementBelowWith (joint L) P (parent h)) : Q P (parent h) := by
  apply Row314ChooseSix.paid (R:=CheapSix) (X:=Donors) (L:=L) _ (Menus.no_five Allowed)
    (fun _ row high => Menus.expensive row high) inv family live below
  intro b c edge alive earliest less
  have old := Row314CarrySixShield.order (R:=CheapSix) (X:=Donors) (L:=L)
    (fun a _ e res => Or.inr (Or.inl ⟨res,a,e⟩)) b c edge alive less
  have same : ¬Promoted' Allowed c := fun t => t.2.2.2.2 (Or.inl ⟨b,earliest,edge⟩)
  change Row314ShieldFloor.weight' Allowed L c < Row314ShieldFloor.weight' Allowed L b
  rw [Row314ShieldFloor.weight_eq (b:=c) same L]
  exact old.trans_le (Row314ShieldFloor.weight_le Allowed L b)

private theorem own {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (family : h%2=0) (off : ¬Shield (parent h)) (live : Live (parent h))
    (below : TriplingAgreementBelowWith (joint L) P (parent h)) : Q P (parent h) :=
  Own.paid (E:=Allowed) (fun _ h t => t.2.2.2.2 (Or.inr (Or.inl h))) inv family off live below

private theorem purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases (joint L) Shield Kept' Checked P := by
  constructor
  · exact six inv
  · exact own inv
  · intro h family _ outside live below
    exact Row314ShieldFloor.comp_five inv family outside live below
  · intro h tight named _
    apply LegacyMenu.paid (E:=Allowed) inv (fun _ h t => t.2.2.2.2 (Or.inr (Or.inr (Or.inr h)))) _ named
    rcases tight with one|⟨five,kept⟩
    · exact Or.inl one
    exact Or.inr ⟨five,kept.1⟩
  intro h named live below
  rcases named with cheap|splice|inside|⟨v,rfl,direct|virtual⟩
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.cheap_paid inv (Menus.cheap Allowed L) cheap
        (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset held)) live below
    exact own inv h (cheap_even cheap) held live below
  · by_cases held : Shield (parent h)
    · exact Row314CheapFlex.splice_paid inv (Menus.cheap Allowed L) splice
        (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset held)) live below
    exact own inv h (splice_even splice) held live below
  · by_cases held : Shield (parent h)
    · exact Row314ConditionalInterior.paid (Menus.interior Allowed L) inv inside held live below
    exact own inv h (interior_even inside) held live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Row314RaisedFiveDirectPlus.covered inv (Direct.menu (E:=Allowed) (fun _ h t => t.2.2.2.2 (Or.inr (Or.inr (Or.inl h)))))
      (fun _ h => Or.inr (Or.inr (Or.inl h))) direct live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Menus.virtual inv virtual live below

def Explicit' (h : ℕ) : Prop := Row314TariffBottom.Tight Shield Kept' h ∧
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h


theorem explicit_subset {h : ℕ} (hit : Explicit' h) : Row314MiddleFootprints.Explicit h := by
  obtain ⟨tight,sp,six,extra⟩ := hit
  refine ⟨?_,sp,six,extra⟩
  rcases tight with one|⟨five,kept⟩
  · exact Or.inl one
  exact Or.inr ⟨five,kept_subset kept⟩

open Row314StratifiedPrice (Floor)
open Row314TariffBottom (parent)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Checked)
open Row314MiddleFootprints (Allowed)
open Row314Floor127PromotionAudit (caller buyer Retained previous_floor previous_keep promoted_iff)

/-- Exactly the 127-image callers whose Foot buyer passes the successor
promotion audit leave `Kept`. -/
theorem kept_removed_iff {b : ℕ} : Row314MiddleFootprints.Kept b ∧ ¬Kept' b ↔
    ∃ t : ℕ, b=caller t ∧ Row314FootRank.Foot (buyer t) ∧ ¬Retained t := by
  classical
  constructor
  · rintro ⟨oldKept, removed⟩
    have promoted : Promoted' Allowed b := by
      by_contra no
      exact removed ⟨oldKept.1,no⟩
    obtain ⟨five,ordinary,keep,off,allowed⟩ := promoted
    have oldFloor : Floor LowDonors b := by
      rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mp keep with floor|middle
      · exact floor
      by_contra no
      exact oldKept.2 ⟨five,ordinary,middle,no,allowed⟩
    rcases oldFloor with low|⟨t,eq,foot⟩|image
    · exact (off (Or.inl low)).elim
    · subst b
      exact ⟨t,rfl,foot,(promoted_iff foot).mp ⟨five,ordinary,keep,off,allowed⟩⟩
    · exact (off (Or.inr (Or.inr image))).elim
  · rintro ⟨t,rfl,foot,removed⟩
    have promoted : Promoted' Allowed (caller t) := (promoted_iff foot).mpr removed
    exact ⟨⟨previous_keep foot,fun old => old.2.2.2.1 (previous_floor foot)⟩,
      fun kept => kept.2 promoted⟩

/-- The old named guards still apply to every caller removed from the
explicit residual domain. -/
theorem explicit_removed_iff {h : ℕ} : Row314MiddleFootprints.Explicit h ∧ ¬Explicit' h ↔
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h ∧
      ∃ t : ℕ, h=127+288*t ∧ Row314FootRank.Foot (buyer t) ∧ ¬Retained t := by
  constructor
  · rintro ⟨⟨tight,special,six,checked⟩,outside⟩
    rcases tight with one|⟨five,keep⟩
    · exact (outside ⟨Or.inl one,special,six,checked⟩).elim
    have removed : Row314MiddleFootprints.Kept (parent h) ∧ ¬Kept' (parent h) :=
      ⟨keep,fun kept => outside ⟨Or.inr ⟨five,kept⟩,special,six,checked⟩⟩
    obtain ⟨t,eq,foot,notRetained⟩ := kept_removed_iff.mp removed
    refine ⟨special,six,checked,t,?_,foot,notRetained⟩
    change 82+288*h=82+288*(127+288*t) at eq
    omega
  · rintro ⟨special,six,checked,t,rfl,foot,notRetained⟩
    have five : (127+288*t)%8=7 := by omega
    have removed : Row314MiddleFootprints.Kept (parent (127+288*t)) ∧ ¬Kept' (parent (127+288*t)) :=
      kept_removed_iff.mpr ⟨t,rfl,foot,notRetained⟩
    refine ⟨⟨Or.inr ⟨five,removed.1⟩,special,six,checked⟩,?_⟩
    rintro ⟨tight,_,_,_⟩
    rcases tight with ⟨even,_⟩|⟨_,keep⟩
    · omega
    · exact removed.2 keep


theorem collatz_iff_remaining' {L : ℕ} (big : 2^77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining' L ReachesOne :=
  Row314TariffBottom.collatz_iff_sparse big (protected_tariff Allowed) (purchases invariant)

theorem open_steps_iff_remaining' {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse (weight' Allowed L) Shield Kept' Checked ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (protected_tariff Allowed) (purchases invariant)

#print axioms kept_removed_iff
#print axioms explicit_removed_iff
#print axioms collatz_iff_remaining'
#print axioms open_steps_iff_remaining'
end CollatzConjecture.Row314ShieldFloor
