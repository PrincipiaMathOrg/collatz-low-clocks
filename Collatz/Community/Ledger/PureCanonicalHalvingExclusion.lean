import Mathlib.NumberTheory.Multiplicity
import Collatz.Community.Ledger.MixedBundleTrajectory
import Collatz.Community.Ledger.PureSynchronizedHalvingExclusion

namespace CollatzConjecture.PureCanonicalHalvingExclusion
open Function

private theorem linearLePower (j : ℕ) : 8*(7+j)+50 ≤ (2:ℕ)^(7+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 7+j.succ=(7+j)+1 by omega, pow_succ]
    omega

/-- At the even pure-lower exponent, divisibility by the clock power of two
implies the preparation-length estimate needed by the signed exclusion. -/
theorem sizeOfHalving (e r : ℕ) (large : 808 ≤ e) (even : Even e)
    (halves : 2^r ∣ ((3:ℕ)^e-1)) : 8*r+38 ≤ e+4 := by
  have epos : 0 < e := by omega
  have power : 1 < (3:ℕ)^e := by
    exact (show 1 < (3:ℕ)^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) epos)
  have fin : FiniteMultiplicity (2:ℕ) (3^e-1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, by omega⟩
  have h := fin.le_multiplicity_of_pow_dvd halves
  have mult2 : multiplicity (2:ℕ) 2 = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (k:=1) (by decide) (by decide)
  have mult4 : multiplicity (2:ℕ) 4 = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (k:=2) (by decide) (by decide)
  have lte := Nat.multiplicity_pow_two_sub_one (x:=3) (n:=e)
    (by decide) (by decide) (by omega) even
  norm_num [mult2,mult4] at lte
  let j := multiplicity (2:ℕ) e
  have hr : r≤j+2 := by unfold j; omega
  have d : 2^j ∣ e := pow_multiplicity_dvd 2 e
  have bound := Nat.le_of_dvd epos d
  by_cases small : j<7
  · omega
  · have expBound := linearLePower (j-7)
    rw [show 7+(j-7)=j by omega] at expBound
    omega

private theorem donorCoordinates (a C : ℕ) (positive : 0<C) (quarter : 4*C<2^a-12)
    (row : C%576=244) :
    let A := C.log2+1
    let d := 2^A-C
    let δ := a-A
    A+δ=a ∧ 2≤δ ∧ 12≤d ∧ d<2^A ∧ 2*d≤2^A ∧ 2^A-d=C := by
  let A := C.log2+1
  let d := (2:ℕ)^A-C
  let δ := a-A
  have upper : C < 2^A := (Nat.log2_lt (by omega)).mp (by unfold A; omega)
  have lower : (2:ℕ)^C.log2 ≤ C := (Nat.le_log2 (by omega)).mp le_rfl
  have width : (2:ℕ)^A≤2*C := by unfold A; rw [pow_succ]; omega
  have aBound : A+2≤a := by
    by_contra h
    have p : (2:ℕ)^a ≤ 2^(A+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at p
    omega
  have row64 : C%64=52 := by
    have h := Nat.mod_mod_of_dvd C (show 64∣576 by decide)
    rw [row] at h
    simpa using h.symm
  have Awide : 6≤A := by
    by_contra small
    have p : (2:ℕ)^A≤64 := Nat.pow_le_pow_right (by decide) (show A≤6 by omega)
    have cWide : 244≤C := by have h := Nat.mod_le C 576; omega
    omega
  have z : (2:ℕ)^A%64=0 := Nat.mod_eq_zero_of_dvd
    (Nat.pow_dvd_pow 2 Awide : (2:ℕ)^6 ∣ 2^A)
  have sum : C+d=2^A := by unfold d; omega
  have rem : (52+d%64)%64=0 := by
    rw [←row64, ←Nat.add_mod, sum, z]
  have normal : 12≤d := by omega
  change A+δ=a ∧ 2≤δ ∧ 12≤d ∧ d<2^A ∧ 2*d≤2^A ∧ 2^A-d=C
  have δeq : δ=a-A := rfl
  have deq : d=2^A-C := rfl
  omega

/-- No positive same-row donor below one quarter has a synchronized lower
contact during the pure lower exit's initial halving run, in either orientation. -/
theorem noContact (t C r : ℕ) (positive : 0<C)
    (quarter : 4*C<2^(812+66*t)-12) (row : C%576=244)
    (halves : 2^r ∣ ((3:ℕ)^(808+66*t)-1)) :
    let a := 812+66*t
    let A := C.log2+1
    let B := 2^a-12
    shortcutStep^[r] (shortcutStep^[a] B) ≠ shortcutStep^[r] (shortcutStep^[A] C) ∧
      shortcutStep^[r] (shortcutStep^[a] B) ≠ shortcutStep^[r] (shortcutStep^[A] (9*C-1)) := by
  let a := 812+66*t
  let A := C.log2+1
  let d := (2:ℕ)^A-C
  let δ := a-A
  let B := (2:ℕ)^a-12
  obtain ⟨eqA, delta, normal, fit, half, eqC⟩ := donorCoordinates a C positive quarter row
  have size' := sizeOfHalving (808+66*t) r (by omega)
    (⟨404+33*t, by omega⟩ : Even (808+66*t)) halves
  have size : 8*r+38≤A+δ := by change A+δ=a at eqA; unfold a at eqA; omega
  have exponents : A+δ-4=808+66*t := by change A+δ=a at eqA; unfold a at eqA; omega
  have halves' : 2^r ∣ ((3:ℕ)^(A+δ-4)-1) := by rw [exponents]; exact halves
  have direct := PureSynchronizedHalvingExclusion.direct A d δ r delta normal fit half size halves'
  have crossed := PureSynchronizedHalvingExclusion.crossed A d δ r delta normal fit half size halves'
  have source := (MixedBundleTrajectory.endpoints (73+6*t) 1 (by decide)).1
  have exponentEq : MixedBundleTrajectory.a (73+6*t) = a := by
    change 11*(73+6*t)+9 = 812+66*t
    omega
  have baseEq : MixedBundleTrajectory.B (73+6*t) 1 = B := by
    change 2^(MixedBundleTrajectory.a (73+6*t))*1-12 = B
    rw [exponentEq,Nat.mul_one]
  have parent : shortcutStep^[a] B = 3^(808+66*t)-1 := by
    simpa only [exponentEq, baseEq, mul_one,
      show 11*(73+6*t)+5=808+66*t by omega] using source
  change 2^A-d=C at eqC
  rw [exponents, eqC] at direct crossed
  dsimp only
  change shortcutStep^[r] (shortcutStep^[a] B) ≠ shortcutStep^[r] (shortcutStep^[A] C) ∧
    shortcutStep^[r] (shortcutStep^[a] B) ≠ shortcutStep^[r] (shortcutStep^[A] (9*C-1))
  rw [parent]
  exact ⟨direct,crossed⟩

#print axioms noContact
end CollatzConjecture.PureCanonicalHalvingExclusion
