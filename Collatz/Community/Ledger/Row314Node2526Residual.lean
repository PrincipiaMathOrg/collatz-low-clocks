import Collatz.Community.Ledger.Row314BoardM331NoBatchExtra
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.Row314Node2526Residual
open Row314CommonRank (Guard parent Paid)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (price)
open private cheapEven spliceEven interiorEven callers from Collatz.Community.Ledger.Row314BoardM331NoBatchExtra
open private H Extra stock Residual from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev height (v : ℕ) := 12783+31104*v
abbrev owner (v : ℕ) := 3681586+8957952*v

theorem address (v : ℕ) : parent (height v)=owner v := by unfold height parent owner; omega

theorem fee_small {v : ℕ} (kept : Keep (owner v)) :
    price LowDonors Donors grade (owner v) ≤ 2^65 := by
  have five : owner v%2304=2098 := by unfold owner; omega
  have good : ¬ Row314OwnThreeFourFive.Raised (owner v) := by
    unfold Row314OwnThreeFourFive.Raised owner
    omega
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff (owner v)).mp kept with floor | middle
  · rw [Row314StratifiedPrice.at_floor grade five good kept floor]
    decide
  · exact Row314StratifiedPrice.at_middle grade five good kept middle

theorem no_checked {s : ℕ} (keep : Keep (owner s)) :
    ¬Row314GradedCriterion.Checked Donors (height s) := by
  have bound := fee_small keep
  rintro (h | h | h | ⟨v, eq, hit⟩)
  · have := cheapEven h
    unfold height at *; omega
  · have := spliceEven h
    unfold height at *; omega
  · have := interiorEven h
    unfold height at *; omega
  · rcases hit with (h | h) | h
    · cases h <;> try (unfold height at eq; omega)
      rename_i z grow
      have id : 2098+2304*(8367245+8388608*z)=owner s := by unfold height at eq; unfold owner; omega
      rw [id] at grow
      omega
    · cases h <;> unfold height at eq <;> omega
    · cases h <;> unfold height at eq <;> omega

theorem no_centre (s : ℕ) :
    ¬ Row314CentreZeroConcrete.Covered (12783 + 31104*s) := by
  intro hit
  unfold Row314CentreZeroConcrete.Covered at hit
  rcases hit with ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩
  all_goals dsimp only [Row314CentreZeroChains.Single.hh, Row314CentreZeroChains.Centre.hh, Row314CentreZeroChains.Sub1.hh, Row314CentreZeroChains.Sub2.hh, Row314CentreZeroChains.Sub3.hh, Row314CentreZeroChains.Sub4.hh, Row314CentreZeroChains.Sub5.hh, Row314CentreZeroChains.Sub6.hh, Row314CentreZeroChains.Sub7.hh, Row314CentreZeroChains.Sub8.hh, Row314CentreZeroChains.Sub9.hh, Row314CentreZeroChains.Sub10.hh, Row314CentreZeroChains.Sub11.hh, Row314CentreZeroChains.Sub12.hh, Row314CentreZeroChains.Sub13.hh] at he
  all_goals omega

theorem no_batch (s : ℕ) :
    ¬ Row314BatchPointed.BatchCovered (height s) := by
  rintro ⟨C,hC,z,eq⟩
  have valid := List.all_eq_true.mp callers C hC
  simp only [decide_eq_true_eq] at valid
  have hr : Row314CommonRank.parent (height s) % 2187 = 865 := by
    unfold Row314CommonRank.parent height
    omega
  have hl : ThreeHeightSixGateCertificates.value C.caller z % 2187 = C.caller.constant % 2187 := by
    unfold ThreeHeightSixGateCertificates.value
    rw [Nat.add_mod, Nat.mul_mod, valid.2]
    simp
  exact valid.1 (hl.symm.trans ((congrArg (fun x : ℕ => x%2187) eq.symm).trans hr))

theorem no_extra {s : ℕ} (keep : Keep (owner s)) :
    ¬Row314BatchPointed.Extra (height s) := by
  rintro (h | h | h)
  · exact no_checked keep h
  · exact no_centre s h
  · exact no_batch s h

theorem guarded (s : ℕ) : Guard (height s) := by
  rintro (h | h | ⟨g,w,cell,_⟩)
  · unfold height at h; omega
  · unfold height at h; omega
  · have hit : 4^11 ∣ 3*owner s-278 := by
      change 3*parent (height s)=_ at cell
      rw [address, Nat.pow_add] at cell
      refine ⟨4^g*w, ?_⟩
      rw [cell, Nat.add_sub_cancel_left]
      ac_rfl
    unfold owner at hit
    omega

theorem residual_iff (s : ℕ) :
    Residual (height s) ↔ Keep (owner s) ∧ ¬Row314PaidCrossed.PaidCrossed stock (height s) := by
  constructor
  · rintro ⟨tight,_,_,unpaid,outside⟩
    have kept : Keep (owner s) := by
      rcases tight with ⟨even,_⟩ | ⟨_,k⟩
      · unfold height at even; omega
      · exact (address s) ▸ k
    refine ⟨kept, ?_⟩
    rintro (h | h)
    · exact unpaid h
    · exact outside (Or.inr (Or.inr h))
  · rintro ⟨kept,no⟩
    refine ⟨Or.inr ⟨by unfold height; omega, ?_⟩, by unfold height; omega, ?_, fun h => no (Or.inl h), ?_⟩
    · change Keep (parent (height s))
      rw [address]
      exact kept
    · rintro ⟨t,h | h | h | h | h | h⟩ <;> unfold height at h <;> omega
    · rintro (h | ⟨j,h⟩ | h)
      · exact no_extra kept h
      · unfold parent height at h; omega
      · exact no (Or.inr h)

#print axioms fee_small
#print axioms no_extra
#print axioms guarded
#print axioms residual_iff
end CollatzConjecture.Row314Node2526Residual
