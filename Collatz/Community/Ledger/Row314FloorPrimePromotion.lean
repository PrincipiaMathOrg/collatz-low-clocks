import Collatz.Community.Ledger.Row314FloorPrime226
import Collatz.Community.Ledger.Row314Floor127PromotionAudit

namespace CollatzConjecture.Row314FloorPrimePromotion
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Keep Middle Floor middleCharge highCharge baseCharge)
open Row314TariffBottom (parent)
open Row314FloorPrime226 (Floor' Promoted')
open Row314MiddleFootprints (Allowed SixDonor)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

noncomputable abbrev old := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade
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

/-- The old ordinary tariff cap also covers legacy Floor receivers. -/
theorem old_le (E : ℕ → Prop) (b : ℕ) : old b ≤ price' E b := by
  by_cases hit : Promoted' E b
  · rw [on hit]
    apply (Row314TwoFamilyPrice.compFive_tariff CheapSix Shield LowDonors Donors grade).ordinary b
    have ordinary := hit.2.1
    change ¬(b%2304=1522 ∨ b%4608=370 ∨ b%9216=2674 ∨ b%9437184=6010930) at ordinary
    change b%2304≠1522 ∧ b%4608≠370 ∧ b%9216≠2674 ∧ b%9437184≠6010930
    simpa only [not_or] using ordinary
  exact (off hit).ge

theorem positive (E : ℕ → Prop) (b : ℕ) : 0 < price' E b :=
  (Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade b).trans_le (old_le E b)

theorem protected_tariff (E : ℕ → Prop) :
    Row314TariffBottom.Protected Row314FootRank.high (price' E) := by
  have prior := Row314TwoFamilyPrice.protected_tariff CheapSix Shield LowDonors Donors grade
  refine ⟨prior.positive,?_,?_⟩
  · intro b
    by_cases hit : Promoted' E b
    · rw [on hit]
      have pos : 0<Row314CompSixRank.price b := by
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
    have pos : 0<Row314CompSixRank.price (parent h) := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact (by decide : baseCharge*Row314CompFiveHigh.unit≤Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ pos)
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

namespace Menus

theorem no_five (E : ℕ → Prop) : Row314SixWithoutFive.Tariff (price' E) := by
  constructor
  · intro b six
    rw [Row314FloorPrimePromotion.non_five (by omega),Row314FloorPrimePromotion.old]
    by_cases hit : CheapSix b
    · rw [Row314TwoFamilyPrice.low_six grade six hit]; decide
    rw [Row314TwoFamilyPrice.high_six grade six hit]; decide
  · intro b nr five six
    rw [Row314FloorPrimePromotion.non_five five,Row314FloorPrimePromotion.old,Row314TwoFamilyPrice.off_six grade six]
    by_cases one : b%576=82
    · exact (Row314FlexiblePrice.own_cap grade one).trans (Row314FootRank.factor_mono (Row314TwoFamilyPrice.grade_bound _))
    rw [Row314FlexiblePrice.at_not_one grade one,Row314StratifiedPrice.at_noncomp5 grade five]
    simp only [Row314FootRank.price,if_neg nr,if_neg six,if_neg one]; decide

theorem expensive {E : ℕ → Prop} {b : ℕ} (six : b%4608=946) (high : ¬CheapSix b) :
    2^600≤price' E b := by
  rw [Row314FloorPrimePromotion.non_five (by omega),Row314FloorPrimePromotion.old,Row314TwoFamilyPrice.high_six grade six high]
  exact le_rfl

private theorem floor_fix {E b} (a : LowDonors b) : ¬ Promoted' E b := fun h => h.2.2.2.1 (Or.inl a)

theorem cheap (E : ℕ → Prop) (L : ℕ) : Row314CheapFlex.Menu (weight' E L) := by
  have was := Row314TwoFamilyMenus.cheap (R:=CheapSix) (S:=Shield) (X:=Donors) grade L
    (fun _ h => Or.inl h : ∀ b, Row314FootCallerCheap.Called b → LowDonors b)
  constructor
  intro b c one lb called lc five nr size
  rw [Row314FloorPrimePromotion.weight_eq (b:=c) (floor_fix (Or.inl called)) L]
  exact (was.buy _ _ one lb called lc five nr size).trans_le (Row314FloorPrimePromotion.weight_le E L b)

theorem interior (E : ℕ → Prop) (L : ℕ) : Row314ConditionalInterior.Menu Shield (weight' E L) := by
  have was := Row314TwoFamilyMenus.interior (R:=CheapSix) (S:=Shield) (X:=Donors) grade L
    (fun _ _ h e => .next h e) (fun _ h => Or.inr (Or.inl h) : ∀ b, Row314JointInterior.Donors b → LowDonors b)
  constructor
  · intro b c on edge caller lb lc donor foot congr less
    rw [Row314FloorPrimePromotion.weight_eq (b:=c) (floor_fix (Or.inr (Or.inl donor))) L]
    exact (was.smaller_one _ _ on edge caller lb lc donor foot congr less).trans_le (Row314FloorPrimePromotion.weight_le E L b)
  · intro b c on caller lb lc donor row nr six one less
    rw [Row314FloorPrimePromotion.weight_eq (b:=c) (floor_fix (Or.inr (Or.inl donor))) L]
    exact (was.bounded_other _ _ on caller lb lc donor row nr six one less).trans_le (Row314FloorPrimePromotion.weight_le E L b)

theorem virtual {E P : ℕ → Prop} {L v : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (hit : Row314VirtualLocalRays.Cells LowDonors Donors grade v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (weight' E L) P (2098+2304*v)) :
    Q P (2098+2304*v) := by
  apply Row314VirtualTariff.covered inv _ _ live below
  · intro b donor five good
    have low : LowDonors b := Or.inr (Or.inr (Or.inr donor))
    rw [Row314FloorPrimePromotion.at_floor (Or.inl low),Row314FloorPrimePromotion.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact (Row314StratifiedPrice.of_A grade five good low).le
  apply Row314VirtualTariff.of_local _ hit
  intro b five
  apply le_trans _ (Row314FloorPrimePromotion.old_le E b)
  rw [Row314FloorPrimePromotion.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]

end Menus

namespace LegacyReplay
open Row314StratifiedPrice (price gradeCharge at_floor at_middle at_kept positive)
open Row314CommonRank (Paid)
open Row314MiddleLegacy (Legacy)
open private donorLive from Collatz.Community.Ledger.Row314SmallerTransfers

theorem source226 {E : ℕ → Prop} {L : ℕ}
    (t : ℕ) (shell : Shield (parent (226+512*t))) : Paid (Row314FloorPrimePromotion.weight' E L) (226+512*t) := by
  let a : TriplingLowerAffineForm := ⟨65170,147456⟩
  let c : TriplingLowerAffineForm := ⟨36658,82944⟩
  apply Row314CompSixCuts.path (a:=a) (c:=c) (j:=127+288*t) (i:=10) (k:=6) (n:=14) (l:=10) t
  · dsimp [a,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have required : Row314FootRank.Foot (parent (226+512*t)) :=
      Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shell)
    have unchanged := (Row314FloorPrime226.floor'_and_not_promoted'_of_shield (E:=E) shell).2
    have keep : Keep LowDonors Donors (parent (127+288*t)) := Or.inr (Or.inl ⟨t,rfl,required⟩)
    have helper : price LowDonors Donors grade (parent (127+288*t))=1 :=
      Row314StratifiedPrice.at_floor grade (Row314Floor127PromotionAudit.caller_residues t).2.2.1
        (Row314Floor127PromotionAudit.ordinary t)
        keep (.inr (.inl ⟨t,rfl,required⟩))
    rw [Row314FloorPrimePromotion.off unchanged]
    apply le_trans _ (Row314FloorPrimePromotion.old_le E _)
    unfold Row314FloorPrimePromotion.old
    rw [Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),
        Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega),helper]
    exact Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade _
  · exact Row314FloorPrimePromotion.positive E _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source4775 {E : ℕ → Prop} {L : ℕ} (guard : ∀ b, Legacy b → ¬Row314FloorPrime226.Promoted' E b)
    (t : ℕ) (required : Keep LowDonors Donors (parent (4775+8192*t))) : Paid (Row314FloorPrimePromotion.weight' E L) (4775+8192*t) := by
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
    rw [Row314FloorPrimePromotion.off (guard _ ⟨t,rfl,required⟩)]
    apply le_trans _ (Row314FloorPrimePromotion.old_le E _)
    unfold Row314FloorPrimePromotion.old
    rw [Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega),
        Row314TwoFamilyPrice.off_six grade (by change (82+288*_)%4608≠946; omega),Row314FlexiblePrice.at_not_one grade (by change (82+288*_)%576≠82; omega)]
    have base : Row314JointPrice.Base (Row314StratifiedPrice.Extra LowDonors Donors) (parent (4775+8192*t)) := by
      rcases required with b|⟨j,e,_⟩|⟨j,e,_⟩
      · exact b
      all_goals change 82+288*(4775+8192*t)=82+288*(_) at e; omega
    have keep : Keep LowDonors Donors (parent (1007+1728*t)) := .inr (.inr ⟨t,rfl,base⟩)
    have hd : parent (1007+1728*t)%2304=2098 := by unfold parent; omega
    have hs : parent (4775+8192*t)%2304=2098 := by unfold parent; omega
    have gd : ¬Row314OwnThreeFourFive.Raised (parent (1007+1728*t)) := by
      unfold Row314OwnThreeFourFive.Raised parent; omega
    have gs : ¬Row314OwnThreeFourFive.Raised (parent (4775+8192*t)) := by
      unfold Row314OwnThreeFourFive.Raised parent; omega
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
  · exact Row314FloorPrimePromotion.positive E _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega


theorem paid {E P : ℕ → Prop} {L : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (guard : ∀ b, Legacy b → ¬Row314FloorPrime226.Promoted' E b) {h : ℕ}
    (tight : Row314TariffBottom.Tight Shield (Keep LowDonors Donors) h) (named : Row314CompSixCuts.Six h) :
    Row314TariffBottom.Goal (Row314FloorPrimePromotion.weight' E L) P h := by
  obtain ⟨t,tag⟩ := named
  rcases tag with e|e|e|e|e|e <;> subst h <;> rcases tight with ⟨one,fo⟩|⟨five,keep⟩
  all_goals first | omega | skip
  · exact Row314CommonRank.pay inv (source226 t fo)
  · exact Row314CommonRank.pay inv (source4775 guard t keep)
end LegacyReplay

namespace DirectReplay

theorem menu {E : ℕ → Prop} {L : ℕ}
    (keep : ∀ b, Row314RaisedFiveLower.MiddleImages b → ¬ Row314FloorPrime226.Promoted' E b) :
    Row314RaisedFiveLower.Menu LowDonors Donors grade L
      (Row314TwoFamilyIndependentFootprints.weight L) (Row314FloorPrimePromotion.weight' E L) := by
  constructor
  · exact Row314TwoFamilyLower.menu (fun _ h => Row314CarrySixShield.direct h)
      (fun _ h => Or.inr (Or.inr h))
  · intro b _ off
    exact (Row314FloorPrimePromotion.weight_eq (fun h => off h.1) L).le
  · intro b _ _ covered
    apply (Row314FloorPrimePromotion.weight_eq ?_ L).le
    rcases covered with a|m
    · exact fun h => h.2.2.2.1 (Or.inl a)
    · exact keep _ m
  · intro b _ _
    exact Row314FloorPrimePromotion.weight_le E L b

end DirectReplay

namespace OwnReplay
open Row314MiddleOwnOne (FiveDonor)

theorem paid {E : ℕ → Prop} (guard : ∀ b, FiveDonor b → ¬Row314FloorPrime226.Promoted' E b)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (outside : ¬Shield (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (Row314FloorPrimePromotion.weight' E L) P (82+288*h)) : Q P (82+288*h) := by
  apply Row314MiddleOwnOne.paid_of_fee (fee:=Row314FloorPrimePromotion.price' E) _ inv family _ live below
  · have old := Row314IndependentOwnOne.flexible (S:=Shield) (A:=LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
        (fun _ h => h.2.elim) (fun _ h => Or.inr (Or.inl h))
    constructor
    · intro b one
      rw [Row314FloorPrimePromotion.non_five (by omega),Row314FloorPrimePromotion.old,Row314TwoFamilyPrice.off_six grade (by omega)]
      exact old.own b one
    · intro b nr sup active
      have five := active.1
      rw [Row314FloorPrimePromotion.off (guard _ active),Row314FloorPrimePromotion.old,Row314TwoFamilyPrice.off_six grade (by omega)]
      exact old.five b nr sup
    · intro b nr one five used
      rw [Row314FloorPrimePromotion.non_five five,Row314FloorPrimePromotion.old]
      by_cases isSix : b%4608=946
      · rw [Row314TwoFamilyPrice.low_six grade isSix (show CheapSix b from Or.inl (used isSix))]
        decide
      rw [Row314TwoFamilyPrice.off_six grade isSix]
      exact old.other b nr one five
  · change _ ≤ Row314FloorPrimePromotion.price' E (82+288*h)
    rw [Row314FloorPrimePromotion.non_five (by omega),Row314FloorPrimePromotion.old,Row314TwoFamilyPrice.off_six grade (by omega)]
    exact (Row314FlexiblePrice.at_grade grade (by omega) outside).ge

end OwnReplay

open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

abbrev PromotedForRoute := Row314FloorPrime226.Promoted' Allowed
def Kept' (b : ℕ) : Prop := Row314StratifiedPrice.Keep LowDonors Donors b ∧ ¬PromotedForRoute b
noncomputable abbrev rank (L : ℕ) := Row314FloorPrimePromotion.weight' Allowed L
abbrev Remaining (L : ℕ) (P : ℕ → Prop) := Row314TariffBottom.Sparse (rank L) Shield Kept' Checked P

private theorem six {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (family : h%16=3) (live : Live (parent h)) (below : TriplingAgreementBelowWith (rank L) P (parent h)) : Q P (parent h) := by
  apply Row314ChooseSix.paid (R:=CheapSix) (X:=Donors) (L:=L) _ (Menus.no_five Allowed)
    (fun _ row high => Menus.expensive row high) inv family live below
  intro b c edge alive earliest less
  have old := Row314CarrySixShield.order (R:=CheapSix) (X:=Donors) (L:=L)
    (fun a _ e res => Or.inr (Or.inl ⟨res,a,e⟩)) b c edge alive less
  have same : ¬PromotedForRoute c := fun t => t.2.2.2.2 (Or.inl ⟨b,earliest,edge⟩)
  change Row314FloorPrimePromotion.weight' Allowed L c < Row314FloorPrimePromotion.weight' Allowed L b
  rw [Row314FloorPrimePromotion.weight_eq (b:=c) same L]
  exact old.trans_le (Row314FloorPrimePromotion.weight_le Allowed L b)

private theorem own {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (family : h%2=0) (off : ¬Shield (parent h)) (live : Live (parent h))
    (below : TriplingAgreementBelowWith (rank L) P (parent h)) : Q P (parent h) :=
  OwnReplay.paid (E:=Allowed) (fun _ h t => t.2.2.2.2 (Or.inr (Or.inl h))) inv family off live below

private theorem purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases (rank L) Shield Kept' Checked P := by
  constructor
  · exact six inv
  · exact own inv
  · intro h family _ outside live below
    exact Row314FloorPrimePromotion.comp_five (E:=Allowed) inv family outside live below
  · intro h tight named _
    apply LegacyReplay.paid (E:=Allowed) inv (fun _ h t => t.2.2.2.2 (Or.inr (Or.inr (Or.inr h)))) _ named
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
    exact Row314RaisedFiveDirectPlus.covered inv (DirectReplay.menu (E:=Allowed) (fun _ h t => t.2.2.2.2 (Or.inr (Or.inr (Or.inl h)))))
      (fun _ h => Or.inr (Or.inr (Or.inl h))) direct live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    exact Menus.virtual inv virtual live below

/-- The new protected Floor condition is contained in the original one. -/
theorem floor'_subset {b : ℕ} (floor : Floor' b) : Floor LowDonors b := by
  rcases floor with low|⟨t,eq,shell⟩|image
  · exact Or.inl low
  · exact Or.inr (Or.inl ⟨t,eq,Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shell)⟩)
  · exact Or.inr (Or.inr image)

/-- Every previous promotion is retained. -/
theorem promoted'_of_old {E : ℕ → Prop} {b : ℕ} (oldHit : Row314MiddleRaise.Promoted E b) :
    Promoted' E b := by
  rcases oldHit with ⟨five,ordinary,middle,notFloor,marked⟩
  exact ⟨five,ordinary,(Row314TwoFamilyIndependentFootprints.protected_five_iff b).2 (Or.inr middle),
    fun floor => notFloor (floor'_subset floor),marked⟩

theorem kept'_subset {b : ℕ} (kept : Kept' b) : Row314MiddleFootprints.Kept b :=
  ⟨kept.1,fun hit => kept.2 (promoted'_of_old hit)⟩

theorem price_old_le (E : ℕ → Prop) (b : ℕ) : Row314MiddleRaise.price E b ≤ price' E b := by
  by_cases oldHit : Row314MiddleRaise.Promoted E b
  · rw [Row314MiddleRaise.on oldHit,on (promoted'_of_old oldHit)]
  rw [Row314MiddleRaise.off oldHit]
  exact old_le E b

theorem rank_old_le (L b : ℕ) : Row314MiddleFootprints.weight L b ≤ rank L b := by
  by_cases active : Live b ∧ b%288=82
  · change ThreeRow314Price.weight L (Row314MiddleRaise.price Allowed) _ b ≤
      ThreeRow314Price.weight L (price' Allowed) _ b
    rw [ThreeRow314Price.at_open314 active.1 active.2,ThreeRow314Price.at_open314 active.1 active.2]
    exact Nat.mul_le_mul_right _ (price_old_le Allowed b)
  change ThreeRow314Price.weight L (Row314MiddleRaise.price Allowed) _ b ≤
    ThreeRow314Price.weight L (price' Allowed) _ b
  rw [ThreeRow314Price.at_protected active,ThreeRow314Price.at_protected active]

/-- A non-retained legacy caller is assigned the high fee and leaves Kept. -/
theorem clause2_removed {t : ℕ} (foot : Row314FootRank.Foot (parent (226+512*t)))
    (outside : ¬Row314Floor127PromotionAudit.Retained t) :
    price' Allowed (parent (127+288*t)) = highCharge ∧ ¬Kept' (parent (127+288*t)) := by
  have promoted : PromotedForRoute (parent (127+288*t)) :=
    (Row314Floor127PromotionAudit.promoted_iff foot).mpr outside
  exact ⟨on promoted,fun kept => kept.2 promoted⟩

/-- The earlier guarded source226 purchase uses the same strict comparison. -/
theorem source226_preserved {L : ℕ} (t : ℕ) (shell : Shield (parent (226+512*t))) :
    Row314CommonRank.Paid (rank L) (226+512*t) := LegacyReplay.source226 (E:=Allowed) t shell

theorem clause2_paid {P : ℕ → Prop} {L t : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (foot : Row314FootRank.Foot (parent (226+512*t))) (outside : ¬Row314Floor127PromotionAudit.Retained t)
    (live : Live (parent (127+288*t)))
    (below : TriplingAgreementBelowWith (rank L) P (parent (127+288*t))) :
    Q P (parent (127+288*t)) :=
  comp_five (E:=Allowed) (h:=127+288*t) inv (by omega) (clause2_removed foot outside).2 live below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (protected_tariff Allowed) (purchases invariant)

#print axioms protected_tariff
#print axioms five_tariff
#print axioms comp_five
#print axioms kept'_subset
#print axioms rank_old_le
#print axioms clause2_removed
#print axioms source226_preserved
#print axioms clause2_paid
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314FloorPrimePromotion
