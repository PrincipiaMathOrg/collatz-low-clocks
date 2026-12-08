import Collatz.Community.Ledger.TriplingLowerFirstSignedGaps
import Collatz.Community.Ledger.TriplingLowerFirstWidthFourResidual

namespace CollatzConjecture.TriplingLowerFirstCommonGap
open Function
set_option maxHeartbeats 1500000
open private stable signedArm from Collatz.Community.Ledger.TriplingLowerFirstSignedGaps
open private reduce_exception trit from Collatz.Community.Ledger.TriplingLowerFirstWidthFourResidual

/-- Each admissible number of periods gives the same original comparison as a
gap of four at its new centre. The upper member has a paid donor at this parent. -/
theorem transfer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B i a : ℕ} (ternary : C%729=1) (parent : 2048*C=81*B+509)
    (shape : C=8^(i+1)*a) (ii : 3 ≤ i) (ap : 0<a)
    (below : TriplingAgreementBelowWith W P B) :
    let Z:=3^(2*i+5)*a
    (P (Z-1) ↔ P 1) ∧ ((P (9*C-1) ↔ P 1) ↔ (P (Z-5) ↔ P (Z-1))) := by
  dsimp only
  let Z:=3^(2*i+5)*a
  have cp : C=2^(3*(i+1))*a := by rw [shape,pow_mul];rfl
  have dv : 16∣C := cp ▸ (Nat.pow_dvd_pow 2 (by omega : 4≤3*(i+1))).trans (dvd_mul_right _ _)
  have upper := signedArm hp hw ternary dv parent below
  let M:=8^i*a
  have c8 : C=8*M := by dsimp [M];rw [shape,pow_succ];ring
  have mp : 0<M := by dsimp [M];positivity
  have first : shortcutStep^[4] (108*C-19)=486*M-10 := by
    rw [show 108*C-19=845+2^4*(54*(M-1)) by clear * -c8 mp;omega,
      shortcutIterate_add_pow,show shortcutStep^[4] 845=476 by decide,
      show shortcutSlope 4 845=9 by decide]
    clear * -mp;omega
  have lap:=ClockTwo4510LastExit.lowLadderThreeStepIterate i (486*a) (by clear * -ap;omega)
  have a₀ : 8^i*(486*a)=486*M := by dsimp [M];ring
  have a₁ : 9^i*(486*a)=2*Z := by dsimp [Z];rw [pow_add,pow_mul];ring
  rw [a₀,a₁] at lap
  have zp : 5≤Z := by
    dsimp [Z];rw [pow_add]
    have p : 0<3^(2*i)*a := Nat.mul_pos (pow_pos (by decide) _) ap
    nlinarith only [p]
  have last : shortcutStep (2*Z-10)=Z-5 := by
    rw [show 2*Z-10=2*(Z-5) by clear * -zp;omega,shortcutStep,
      ite_eq_left (show Even (2*(Z-5)) from ⟨Z-5,by omega⟩)];omega
  have lo := stable hp 4 (108*C-19)
  have mid := stable hp (3*i) (486*M-10)
  have endp := hp (2*Z-10)
  rw [first] at lo
  rw [lap] at mid
  rw [last] at endp
  let n:=2*i+5
  have bounded : 2*(2^n*a)≤C := by
    have h:=Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2)
      (by dsimp [n];omega : n+1≤3*(i+1)))
    rw [pow_succ] at h
    rw [cp];nlinarith only [h]
  have xp : 2≤2^n*a := (Nat.pow_le_pow_right (by decide) (by dsimp [n];omega : 1≤n) : 2^1≤2^n).trans
    (Nat.le_mul_of_pos_right _ ap)
  have fee : 38*(2^n*a-1)<B := by clear * -bounded parent xp;omega
  have paid := TriplingInitialInterval38.initial_interval hp hw below (show 0<2^n*a-1 by clear * -xp;omega)
    (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have mate := stable hp n (2^n*a-1)
  rw [adaptive_odd_shift n a ap] at mate
  have pz := mate.symm.trans paid
  exact ⟨pz,iff_congr (upper.trans (lo.trans (mid.trans endp))) pz.symm⟩

private abbrev cofactor (t : ℕ) := 160992625+387420489*t
private abbrev physical (t : ℕ) := 2^40*cofactor t
private abbrev original (t : ℕ) := (2048*physical t-509)/81
private abbrev parameter (t : ℕ) := 242816547563348631+584325558976905216*t

private theorem parameter_eq (t : ℕ) : 1+729*parameter t=physical t ∧ 19+18432*parameter t=original t := by
  unfold parameter original physical cofactor; omega

private theorem parameter_all {C : ℕ} (deep : 1099511627776∣C) (ternary : C%387420489=309860722) :
    ∃ t, C=physical t := by
  have h₂ : C ≡ 177013263173681152000 [MOD 1099511627776] := deep.modEq_zero_nat.trans (by decide)
  have h₃ : C ≡ 177013263173681152000 [MOD 387420489] := ternary.trans (by decide)
  have h:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 1099511627776 387420489)).mp ⟨h₂,h₃⟩
  change C%425973332494163902464=177013263173681152000 at h
  obtain ⟨t,ht⟩ : ∃ t, C=177013263173681152000+425973332494163902464*t :=
    ⟨C/425973332494163902464, by
      have eqn:=Nat.mod_add_div C 425973332494163902464
      rw [h] at eqn
      exact eqn.symm⟩
  exact ⟨t,ht.trans (by unfold physical cofactor;ring)⟩

private theorem at_parameter {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (original t)) :
    let Z:=3^11*(2^28*cofactor t)
    (P (9*physical t-1) ↔ P 1) ↔ (P (Z-5) ↔ P (Z-1)) := by
  exact (transfer hp shallowAdaptiveTriplingWeight_compatible
    (show physical t%729=1 by unfold physical cofactor;omega)
    (show 2048*physical t=81*original t+509 by unfold original physical cofactor;omega)
    (i:=3) (a:=2^28*cofactor t) (by unfold physical;ring) (by decide)
    (by unfold cofactor;positivity) below).2

/-- The whole 32-divisible portion of the original branch is equivalent to
one fixed translation on one arithmetic progression, with no height, sign or
survivor restriction on the progression parameter. -/
theorem width_iff_fixed_gap {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ t, let B:=19+9216*t
      shallowAdaptiveTriplingWeight B=B → ¬TriplingShallowAdaptiveCovered B →
      TriplingJointReturnRemaining B → TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B →
      (P B ↔ P (9*B-1))) ↔
    (∀ t, let v:=160992625+387420489*t
      let C:=2^40*v
      let B:=(2048*C-509)/81
      let Z:=3^11*(2^28*v)
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B → (P (Z-5) ↔ P (Z-1))) := by
  constructor
  · intro all t
    dsimp only
    intro below
    have deep : 1099511627776∣physical t := ⟨cofactor t,rfl⟩
    have ternary : physical t%387420489=309860722 := by unfold physical cofactor;omega
    obtain ⟨live,uncovered,light⟩:=E4HardRemaining.actual _ deep ternary
    obtain ⟨cv,bv⟩:=parameter_eq t
    have atB := all (2*parameter t)
    dsimp only at atB
    rw [show 19+9216*(2*parameter t)=19+18432*parameter t by ring,bv] at atB
    have eq:=reduce_exception hp (parameter t) (cv ▸ deep)
    rw [cv,bv] at eq
    exact (at_parameter hp t below).mp ((eq below).mp (atB light uncovered live below))
  · intro all
    apply (E4HardRemaining.width_iff_one_endpoint hp).mpr
    intro s
    dsimp only
    intro hd ch _ below
    obtain ⟨t,eqn⟩:=parameter_all hd (trit ch)
    obtain ⟨cv,bv⟩:=parameter_eq t
    have eqs : s=parameter t := by clear * -eqn cv;omega
    subst s
    rw [bv] at below
    rw [cv]
    exact (at_parameter hp t below).mpr (all t below)

#print axioms transfer
#print axioms width_iff_fixed_gap
end CollatzConjecture.TriplingLowerFirstCommonGap
