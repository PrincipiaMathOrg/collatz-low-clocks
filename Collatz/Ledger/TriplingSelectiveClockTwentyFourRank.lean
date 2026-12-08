import Collatz.Ledger.TriplingClockTwentyFourPhaseTwoProtected
import Collatz.Ledger.TriplingG2G4DepthZero

namespace CollatzConjecture

noncomputable def triplingSelectiveClockTwentyFourWeight : ℕ → ℕ :=
  triplingClockTwentyFourPhaseTwoRaisedWeight triplingSelectiveRaisedWeight

theorem triplingSelectiveClockTwentyFourWeight_compatible :
    TriplingRaisedWeightCompatible triplingSelectiveClockTwentyFourWeight :=
  triplingClockTwentyFourPhaseTwoRaisedWeight_compatible triplingSelectiveRaisedWeight_compatible

theorem triplingSelectiveRaisedWeight_le_clockTwentyFour (b : ℕ) :
    triplingSelectiveRaisedWeight b ≤ triplingSelectiveClockTwentyFourWeight b :=
  triplingClockTwentyFourPhaseTwoRaisedWeight_ge triplingSelectiveRaisedWeight_compatible b

theorem deepAdaptiveTriplingWeight_le_clockTwentyFour (b : ℕ) :
    deepAdaptiveTriplingWeight b ≤ triplingSelectiveClockTwentyFourWeight b :=
  (deepAdaptiveTriplingWeight_le_selective b).trans (triplingSelectiveRaisedWeight_le_clockTwentyFour b)

theorem triplingSelectiveClockTwentyFourWeight_full_of_full {b : ℕ}
    (h : 1048576 * b ≤ triplingSelectiveRaisedWeight b) :
    triplingSelectiveClockTwentyFourWeight b = 1048576 * b :=
  le_antisymm (triplingSelectiveClockTwentyFourWeight_compatible.2.1 b)
    (h.trans (triplingSelectiveRaisedWeight_le_clockTwentyFour b))

theorem triplingSelectiveClockTwentyFourWeight_clockTen {b : ℕ} (hb : b % 18432 = 5221) :
    triplingSelectiveClockTwentyFourWeight b = 1048576 * b := by
  apply triplingSelectiveClockTwentyFourWeight_full_of_full
  have h512 : b % 512 = 101 := by rw [← Nat.mod_mod_of_dvd b (by decide : 512 ∣ 18432), hb]
  have h4 : b % 4 = 1 := by rw [← Nat.mod_mod_of_dvd b (by decide : 4 ∣ 512), h512]
  have hshift : (3 * b + 1) % 512 = 304 := by rw [Nat.add_mod, Nat.mul_mod, h512]
  simp [triplingSelectiveRaisedWeight, h512, triplingMaximalRaisedWeight, h4, hshift]

theorem triplingAgreement_of_selectiveClockTwentyFourPhaseTwo {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v : ℕ}
    (hshape : 3 ^ 2 * b = 1 + 2 ^ 24 * v) (hv : Odd v) (hadm : b % 9 = 1)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveClockTwentyFourWeight P b) :
    P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_clockTwentyFourPhaseTwoRaised hp triplingSelectiveRaisedWeight_compatible
    hshape hv hadm hbelow

theorem triplingAgreement_of_selectiveClockTwentyFourNineCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (h : TriplingSelectiveSecondaryNineCovered b)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveClockTwentyFourWeight P b) : P b ↔ P (9 * b - 1) := by
  refine triplingAgreement_of_selectiveSecondaryNineWith hp triplingSelectiveClockTwentyFourWeight_compatible ?_ h hbelow
  intro c h512 h243
  have hres : TriplingClockTwentyFourProtectedHelperResidue c := Or.inr (Or.inr h243)
  unfold triplingSelectiveClockTwentyFourWeight
  rw [triplingClockTwentyFourPhaseTwoRaisedWeight_of_protectedResidue hres,
    triplingSelectiveRaisedWeight_of_helperCylinder h512 h243]

theorem triplingAgreement_of_selectiveClockTwentyFourThreeCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb9 : b % 9 = 1)
    (h : TriplingSelectiveSecondaryThreeCovered b)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveClockTwentyFourWeight P b) : P b ↔ P (9 * b - 1) := by
  refine triplingAgreement_of_selectiveSecondaryThreeWith hp triplingSelectiveClockTwentyFourWeight_compatible ?_ hb9 h hbelow
  intro c h512 h81
  have hres : TriplingClockTwentyFourProtectedHelperResidue c := by
    rcases h81 with h46 | h37
    · exact Or.inr (Or.inl h46)
    · exact Or.inl h37
  unfold triplingSelectiveClockTwentyFourWeight
  rw [triplingClockTwentyFourPhaseTwoRaisedWeight_of_protectedResidue hres,
    triplingSelectiveRaisedWeight_of_secondaryThreeHelperCylinder h512 h81]

theorem triplingAgreement_of_chargedMinusOneBandClockTwentyFour {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb : b % 262144 = 203877)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveClockTwentyFourWeight P b) :
    P b ↔ P (9 * b - 1) := by
  have h512 : b % 512 = 101 := by rw [← Nat.mod_mod_of_dvd b (by decide : 512 ∣ 262144), hb]
  have hs : triplingSelectiveRaisedWeight b = triplingMaximalRaisedWeight b := by
    simp [triplingSelectiveRaisedWeight, h512]
  have hle := triplingMaximalRaisedWeight_ge triplingSelectiveClockTwentyFourWeight_compatible
  have hmax : triplingSelectiveClockTwentyFourWeight b = triplingMaximalRaisedWeight b :=
    le_antisymm (hle b) (hs ▸ triplingSelectiveRaisedWeight_le_clockTwentyFour b)
  apply triplingAgreement_of_chargedMinusOneBand hp hb
  intro c hc hc9 hprice
  exact hbelow c hc hc9 ((hle c).trans_lt (hmax ▸ hprice))

theorem triplingAgreement_of_g2G4DepthZeroClockTwentyFourCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingG2G4DepthZeroCovered b)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveClockTwentyFourWeight P b) :
    P b ↔ P (9 * b - 1) := by
  rcases h with ⟨hb, e, he⟩
  let y := 128 * e
  have hy : 32 * y = 3 * b + 1 := by dsimp [y]; omega
  have hb512 : b % 512 ≠ 57 := by
    intro heq
    have hm := Nat.mod_mod_of_dvd b (by decide : 32 ∣ 512)
    rw [heq, hb] at hm
    contradiction
  have hb4 : b % 4 = 1 := by rw [← Nat.mod_mod_of_dvd b (by decide : 4 ∣ 32), hb]
  have hshift : (3 * b + 1) % 512 = 0 :=
    Nat.mod_eq_zero_of_dvd ((by decide : 512 ∣ 4096).trans ⟨e, he⟩)
  have hrank : triplingSelectiveClockTwentyFourWeight b = 1048576 * b := by
    apply triplingSelectiveClockTwentyFourWeight_full_of_full
    simp [triplingSelectiveRaisedWeight, hb512, triplingMaximalRaisedWeight, hb4, hshift]
  let hw := triplingSelectiveClockTwentyFourWeight_compatible
  have hprice : triplingSelectiveClockTwentyFourWeight (8 * y) < triplingSelectiveClockTwentyFourWeight b :=
    (hw.2.1 _).trans_lt (by rw [hrank]; omega)
  apply triplingAgreement_of_depthZeroClockFourAdjacent hp hb hb9 hy hprice hbelow
  have hx : (54 * y - 1) + 1 = 2304 * (3 * e) := by dsimp [y]; omega
  have hpay : 1492992 * (3 * e) < triplingSelectiveClockTwentyFourWeight b := by
    rw [hrank]
    dsimp [y] at hy
    omega
  have hr := triplingAgreement_of_chargedMinusOnePair hp hw (by omega : 0 < 3 * e) hx hpay hbelow
  rwa [show 1 + 2 * (54 * y - 1) = 108 * y - 1 by omega] at hr

#print axioms triplingSelectiveClockTwentyFourWeight_compatible
#print axioms triplingAgreement_of_selectiveClockTwentyFourPhaseTwo
#print axioms triplingAgreement_of_selectiveClockTwentyFourNineCovered
#print axioms triplingAgreement_of_selectiveClockTwentyFourThreeCovered
#print axioms triplingAgreement_of_chargedMinusOneBandClockTwentyFour
#print axioms triplingAgreement_of_g2G4DepthZeroClockTwentyFourCovered

end CollatzConjecture