import Collatz.Community.Ledger.TriplingClockThirteenSignedSites
import Collatz.Community.Ledger.TriplingClockThirteenSplitSites
import Collatz.Community.Ledger.TriplingClockThirteenLowRows
import Collatz.Community.Ledger.TriplingClockThirteenForkRows
import Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseTwo
import Collatz.Community.Ledger.TriplingClockThirteenDepthOnePhaseThree
import Collatz.Community.Ledger.TriplingClockThirteenOrdinaryDonors
import Collatz.Community.Ledger.TriplingThirtyEightClockBands

/-! The original compatible rank funds seventy of the eighty clock-thirteen
physical rows. The ten entries below are the complement of this certificate. -/
namespace CollatzConjecture.TriplingClockThirteenOriginalSeventy
open TriplingClockThirteenSignedSites TriplingClockThirteenSplitSites
  TriplingClockThirteenLowRows TriplingClockThirteenForkRows
  TriplingClockThirteenDepthZeroPhaseTwo TriplingClockThirteenDepthOnePhaseThree
  TriplingClockThirteenOrdinaryDonors TriplingThirtyEightClockBands

def holdouts : List (ℕ × ℕ) :=
  [(0,3),(21,24),(24,26),(30,33),(33,35),(35,38),(36,39),(38,40),(39,41),(39,42)]

theorem covered_count : ((List.range 80).filter fun i =>
    decide ((i/2,i/2+2+i%2)∉holdouts)).length=70 := by decide +kernel

private abbrev ordinary (d D : ℕ) :=
  (d=1 ∧ D=4) ∨ (d=2 ∧ D=5) ∨ (d=3 ∧ D=5) ∨ (d=3 ∧ D=6) ∨ (d=6 ∧ D=9) ∨ (d=8 ∧ D=10)
private abbrev covered (d D : ℕ) :=
  (d,D) ∈ clockThirteenSignedSiteProfiles ∨ (d,D) ∈ clockThirteenSplitSiteProfiles ∨
  (d,D) ∈ clockThirteenLowRowProfiles ∨ (d,D) ∈ clockThirteenForkRowProfiles ∨
  (d,D) ∈ clockThirteenDepthZeroPhaseTwoProfiles ∨ ordinary d D ∨
  (d=1 ∧ D=3) ∨ (d=4 ∧ D=6)

set_option synthInstance.maxSize 8192 in
private instance (d D : ℕ) : Decidable (covered d D) := by unfold covered ordinary; infer_instance

private theorem cover : ∀ i : Fin 80, let d:=i.val/2; let D:=d+2+i.val%2;
    ((d,D)∈holdouts ↔ ¬covered d D) := by decide +kernel

theorem outsideTen {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {d D u v : ℕ} (hd : d≤39)
    (phase : D=d+2 ∨ D=d+3) (outside : (d,D)∉holdouts)
    (admitted : (2^d*u)%9=1) (odd : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u)↔P (9*(2^d*u)-1) := by
  let i : Fin 80 := ⟨2*d+(D-(d+2)),by omega⟩
  have di : i.val/2=d := by dsimp [i]; omega
  have Di : d+2+i.val%2=D := by dsimp [i]; omega
  have h := cover i
  dsimp only at h
  rw [di,Di] at h
  have rhs : covered d D := by by_contra bad; exact outside (h.mpr bad)
  rcases rhs with r|r|r|r|r|r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact triplingClockThirteenFundedSignedSiteProfiles hp hw r admitted odd physical below
  · exact triplingClockThirteenFundedSplitSiteProfiles hp hw r admitted odd physical below
  · exact triplingClockThirteenLowRowAgreement hp hw r admitted odd physical below
  · exact triplingClockThirteenForkRowAgreement hp hw r admitted odd physical below
  · exact triplingClockThirteenDepthZeroPhaseTwoAgreement hp hw r admitted odd physical below
  · exact triplingClockThirteenSixOrdinaryDonorProfiles hp hw r admitted odd physical below
  · exact triplingClockThirteenEntireDepthOnePhaseThree hp hw admitted odd physical below
  · exact triplingThirtyEightIntervalAgreementAcrossUpperClockBands hp hw (by decide) (by decide)
      (Or.inl rfl) (Or.inr (Or.inl (by decide))) (by decide) odd physical below

#print axioms outsideTen
end CollatzConjecture.TriplingClockThirteenOriginalSeventy
