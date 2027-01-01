import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.Row314Floor127PromotionAudit
open Row314MiddleFootprints (Allowed SixDonor)
open Row314MiddleOwnOne (FiveDonor)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314OwnOneFullGradeTable (grade)
open Row314TariffBottom (parent)
open Row314StratifiedPrice (Keep Floor Image)

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3500000

abbrev caller (t : ℕ) := parent (127+288*t)
abbrev buyer (t : ℕ) := parent (226+512*t)

def FloorPrime (b : ℕ) : Prop := LowDonors b ∨
  (∃ t, b=caller t ∧ Shield (buyer t)) ∨ Image LowDonors b

def PromotedPrime (b : ℕ) : Prop := b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b ∧
  Keep LowDonors Donors b ∧ ¬FloorPrime b ∧ Allowed b

def Retained (t : ℕ) : Prop := Shield (buyer t) ∨ LowDonors (caller t) ∨ SixDonor (caller t) ∨ FiveDonor (caller t)

theorem caller_chart (t : ℕ) : caller t=36658+82944*t := by
  change 82+288*(127+288*t)=36658+82944*t
  ring

theorem buyer_chart (t : ℕ) : buyer t=65170+147456*t := by
  change 82+288*(226+512*t)=65170+147456*t
  ring

theorem caller_residues (t : ℕ) : caller t%288=82 ∧ caller t%576=370 ∧
    caller t%2304=2098 ∧ caller t%4608=4402 ∧ caller t%9216=9010 := by
  rw [caller_chart]
  omega

theorem ordinary (t : ℕ) : ¬Row314OwnThreeFourFive.Raised (caller t) := by
  obtain ⟨_,_,p,q,r⟩:=caller_residues t
  rintro (own3|own4|own5|special)
  · omega
  · omega
  · omega
  have cut:=congrArg (fun n : ℕ => n%9216) special
  rw [Nat.mod_mod_of_dvd _ (by decide : 9216∣9437184)] at cut
  omega

private theorem not_alt (t u : ℕ) : caller t≠parent (1007+1728*u) := by
  rw [caller_chart]
  change 36658+82944*t ≠ 82+288*(1007+1728*u)
  omega

theorem misses_image (t : ℕ) : ¬Image LowDonors (caller t) := by
  rintro ⟨u,eq,_⟩
  exact not_alt t u eq

theorem misses_legacy (t : ℕ) : ¬Row314MiddleLegacy.Legacy (caller t) := by
  rintro ⟨u,eq,_⟩
  exact not_alt t u eq

private theorem middle_residue {b : ℕ} (image : Row314RaisedFiveLower.MiddleImages b) : b%9216≠9010 := by
  cases image <;> omega

theorem misses_middle (t : ℕ) : ¬Row314RaisedFiveLower.MiddleImages (caller t) :=
  fun h => middle_residue h (caller_residues t).2.2.2.2

theorem allowed_iff (t : ℕ) : Allowed (caller t) ↔ ¬SixDonor (caller t) ∧ ¬FiveDonor (caller t) := by
  delta Row314MiddleFootprints.Allowed
  simp only [misses_middle t,misses_legacy t,or_false,not_or]

theorem previous_floor {t : ℕ} (foot : Row314FootRank.Foot (buyer t)) : Floor LowDonors (caller t) :=
  Or.inr (Or.inl ⟨t,rfl,foot⟩)

theorem previous_keep {t : ℕ} (foot : Row314FootRank.Foot (buyer t)) : Keep LowDonors Donors (caller t) :=
  (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl (previous_floor foot))

theorem floor_prime_iff (t : ℕ) : FloorPrime (caller t) ↔ LowDonors (caller t) ∨ Shield (buyer t) := by
  constructor
  · rintro (low|⟨u,eq,shell⟩|image)
    · exact Or.inl low
    · have same : t=u := by rw [caller_chart,caller_chart] at eq; omega
      subst u
      exact Or.inr shell
    · exact (misses_image t image).elim
  · rintro (low|shell)
    · exact Or.inl low
    · exact Or.inr (Or.inl ⟨t,rfl,shell⟩)

theorem promoted_iff {t : ℕ} (foot : Row314FootRank.Foot (buyer t)) :
    PromotedPrime (caller t) ↔ ¬Retained t := by
  have five := (caller_residues t).2.2.1
  have notRaised := ordinary t
  have keep := previous_keep foot
  delta PromotedPrime Retained
  rw [floor_prime_iff,allowed_iff]
  tauto

private theorem live (t : ℕ) : ThreeRow224Price.Live (caller t) := by
  let chart : ThreeHeightSixGateCertificates.Form := ⟨36658,82944⟩
  have eq : caller t=ThreeHeightSixGateCertificates.value chart t := caller_chart t
  have safe : ThreeHeightSixGateCertificates.Safe chart := by decide +kernel
  rw [eq]
  exact ThreeRow224Price.live_of_cheap (ThreeHeightSixGateCertificates.safe_at safe t).1
    (Or.inr (by rw [←eq]; exact (caller_residues t).1))

theorem old_weight {t : ℕ} (foot : Row314FootRank.Foot (buyer t)) (L : ℕ) :
    Row314MiddleFootprints.weight L (caller t)=caller t := by
  have floor := previous_floor foot
  have off : ¬Row314MiddleFootprints.Promoted (caller t) := fun hit => hit.2.2.2.1 floor
  change Row314MiddleRaise.weight Allowed L (caller t)=caller t
  rw [Row314MiddleRaise.weight_eq off]
  have r := caller_residues t
  change ThreeRow314Price.weight L (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade)
    (Row314TariffBottom.ceiling Row314FootRank.high) (caller t)=caller t
  rw [ThreeRow314Price.at_open314 (live t) r.1,
    Row314TwoFamilyPrice.off_six grade (by omega : caller t%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : caller t%576≠82),
    Row314StratifiedPrice.at_floor grade r.2.2.1 (ordinary t) (previous_keep foot) floor,
    Nat.one_mul]

#print axioms promoted_iff
#print axioms old_weight
end CollatzConjecture.Row314Floor127PromotionAudit
