import Collatz.Community.Ledger.TriplingLowerFirstThreeOddGaps
import Collatz.Community.Ledger.TriplingLowerFirstTwoQuarterReturns
import Collatz.Community.Ledger.TriplingLowerFirstShortDepth
import Collatz.Community.Ledger.TriplingLowerFirstShortQuarter

/-! An exact comparison at the undivided short cofactor. The two remaining
labels come from the signed doubling pair and the deep height-one gap. -/

namespace CollatzConjecture.TriplingLowerFirstShortFrontier

private theorem coordinates {k v c : ℕ} (physical : v=935833603+1549681956*k)
    (cv : 512*c=3^31*v+35) : ∃ m w r : ℕ,
    3^29*v=1+4*m ∧ 9*m=1+4*w ∧ w+1=6*(1+4*r) ∧ 4*c=3*r+1 ∧ w+3=32*c := by
  let m:=16056653331157025890862+26588814358957503287787*k
  let w:=32*c-3
  let r:=(4*c-1)/3
  have cp : 0<c := by linarith only [cv,Nat.zero_le v]
  have tr : c ≡ 1 [MOD 3] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 3 512)
    rw [cv,Nat.mul_one]
    change (3^31*v+35)%3=512%3
    rw [Nat.add_mod,Nat.mul_mod];norm_num
  change c%3=1 at tr
  have parent : w+3=32*c := by dsimp only [w];clear * -cp;omega
  have rr : 4*c=3*r+1 := by dsimp only [r];clear * -tr cp;omega
  have inner : 3^29*v=1+4*m := by dsimp only [m];rw [physical];ring
  exact ⟨m,w,r,inner,by linarith only [inner,cv,parent],
    by linarith only [rr,parent],rr,parent⟩

private theorem at_two {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {k v B m w r c b : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (cv : 512*c=3^31*v+35)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r))
    (last : r%4=1) (cofactor : 4*c=3*r+1) (cc : c=4*b) (phase : b%4=1)
    (signed : ∀ d, 32*d=27*c+4 → (P B↔P (9*B-1)))
    (heightOne : ∀ q Y J u : ℕ, 81*c=32*q+4 → Odd q → 3*q+1=4*Y →
      Y=2^J*u → Odd u → 2^40∣Y → (3^J*u)%4=3 → (P (27*Y-1)↔P 1))
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) : P B↔P (9*B-1) := by
  let Z:=(81*b-1)/4
  have z : 81*b=4*Z+1 := by dsimp only [Z];clear * -phase;omega
  have gap : 81*c=16*Z+4 := by linarith only [cc,z]
  by_cases eight : 8∣Z
  · exact TriplingLowerFirstShortTwo.paid_of_eight hp physical parent inner second hard last
      cofactor gap eight below
  by_cases four : 4∣Z
  · let q:=Z/4
    have link : Z=4*q := (Nat.mul_div_cancel' four).symm
    have odd : Odd q := by rw [Nat.odd_iff];clear * -link eight;omega
    exact TriplingLowerFirstTwoQuarterReturns.paid hp shallowAdaptiveTriplingWeight_compatible
      physical parent cv (by linarith only [link,gap]) odd below
  by_cases even : 2∣Z
  · let q:=Z/2
    have link : Z=2*q := (Nat.mul_div_cancel' even).symm
    have odd : Odd q := by rw [Nat.odd_iff];clear * -link four;omega
    have atq : 81*c=32*q+4 := by linarith only [link,gap]
    exact (TriplingLowerFirstTwoHeightOne.reduced hp shallowAdaptiveTriplingWeight_compatible
      physical parent cv atq odd below).mpr (fun Y J u=>heightOne q Y J u atq odd)
  · apply signed ((27*b+1)/8)
    clear * -cc z even
    omega

/-- The original short-cofactor comparison holds precisely when its signed
odd-gap label and its deep height-one label each agree with the label at one
whenever their physical coordinates apply. -/
theorem reduced {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {k v B c : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (cv : 512*c=3^31*v+35)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) :
    (P B↔P (9*B-1)) ↔
      (∀ d : ℕ, (8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4) → (P (32*d-5)↔P 1)) ∧
      (∀ q Y J u : ℕ, 81*c=32*q+4 → Odd q → 3*q+1=4*Y → Y=2^J*u → Odd u →
        2^40∣Y → (3^J*u)%4=3 → (P (27*Y-1)↔P 1)) := by
  have hw:=shallowAdaptiveTriplingWeight_compatible
  have signed {d : ℕ} (coord : 8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4) :
      (P B↔P (9*B-1)) ↔ (P (32*d-5)↔P 1) := by
    obtain ⟨paid,iff⟩:=TriplingLowerFirstThreeOddGaps.transfer hp hw physical parent cv coord below
    exact iff.trans ⟨fun p=>p.symm.trans paid,fun p=>paid.trans p.symm⟩
  constructor
  · intro answer
    refine ⟨fun _ pos=>(signed pos).mp answer,?_⟩
    intro q Y J u fit odd
    exact (TriplingLowerFirstTwoHeightOne.reduced hp hw physical parent cv fit odd below).mp
      answer Y J u
  · rintro ⟨sites,one⟩
    obtain ⟨m,w,r,inner,second,hard,cofactor,ww⟩:=coordinates physical cv
    have par:=TriplingLowerFirstPhysicalAgreement.parent_iff hp hw physical parent inner second below
    by_cases deep : 8∣c
    · exact par.mpr (TriplingLowerFirstShortDepth.paid_of_eight hp hw physical parent cv ww deep below)
    have dispatch {d : ℕ} (coord : 8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4) :=
      (signed coord).mpr (sites d coord)
    have stage := (TriplingLowerFirstShortCofactor.residual hp hw physical parent inner second hard below).1
    have co : (3*r+1)/4=c := by rw [←cofactor];exact Nat.mul_div_cancel_left _ (by decide)
    rw [co] at stage
    apply par.mpr
    apply stage.mpr
    intro h b last fac odd phase
    have lt : h<3 := by
      by_contra! ge
      exact deep (fac ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ge) b)
    have use_parent (paid : P B↔P (9*B-1)) := (stage.mp (par.mp paid)) h b last fac odd phase
    apply use_parent
    have cut : h=0 ∨ h=1 ∨ h=2 := by omega
    rcases cut with rfl|rfl|rfl
    · norm_num at fac phase
      by_cases b8 : b%8=5
      · exact dispatch (d:=(3*c+1)/8) (Or.inl (by clear * -fac b8;omega))
      · let Z:=(9*c-1)/4
        have fit : 9*c=4*Z+1 := by dsimp only [Z];clear * -fac phase;omega
        have even : Even Z := by rw [Nat.even_iff];clear * -fac phase fit b8;omega
        exact TriplingLowerFirstShortQuarter.paid_of_even hp hw physical parent inner second hard
          cofactor fit even below
    · norm_num at fac phase
      by_cases b8 : b%8=7
      · exact dispatch (d:=(9*b+1)/8) (Or.inr (Or.inl (by clear * -fac b8;omega)))
      · let Y:=(243*b-1)/4
        have fit : 4*Y+1=243*b := by dsimp only [Y];clear * -phase;omega
        have even : Even Y := by rw [Nat.even_iff];clear * -phase fit b8;omega
        exact par.mpr (TriplingLowerFirstShortCrest.paid hp hw physical parent inner second cv
          (Or.inl ⟨fac,fit,Or.inl even⟩) below)
    · norm_num at fac phase
      have bt : b%4=1 := by clear * -phase;omega
      exact at_two hp physical parent cv inner second hard last cofactor fac bt
        (fun d z=>dispatch (d:=d) (Or.inr (Or.inr z))) one below

#print axioms reduced
end CollatzConjecture.TriplingLowerFirstShortFrontier
