import Collatz.Community.Ledger.TriplingClockTwentyOneShallowDonors
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# One light gate on the phase-three clock-13 band
For B ≡ 10 modulo 81, the signed site B/2−1 doubles to 9C−1 where C=(B−1)/9.
If 2^18 divides B, the two coefficients of the eighteenth ordinary iterate of
C give a positive donor strictly inside the initial interval. The gate is light
outside two explicit ternary classes.
-/
namespace CollatzConjecture.TriplingClockThirteenPhaseThreeBand
open Function
set_option maxHeartbeats 2000000
private theorem deepIntervalLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

set_option maxHeartbeats 2000000 in
/-- The clock-13 signed site meets the odd cofactor after fourteen fixed shortcuts. -/
theorem triplingClockThirteenFourDonorLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h u v : ℕ} (hu : 0 < u) (hv : Odd v)
    (hshape : 3 ^ (h + 4) * u = 1 + 2 ^ 13 * v) :
    P (2 ^ h * u - 1) ↔ P v := by
  let A := 3 ^ h * u
  let Y := A - 1
  let X := shortcutStep v
  have hA : 0 < A := Nat.mul_pos (by positivity) hu
  have hscale : 81 * A = 1 + 8192 * v := by
    rw [show 81 * A = 3 ^ (h + 4) * u by dsimp only [A]; rw [pow_add]; norm_num; ring]
    exact hshape
  have hv2 := Nat.odd_iff.mp hv
  have hX : 2 * X = 3 * v + 1 := by
    change 2 * shortcutStep v = 3 * v + 1
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    clear * - hv2
    omega
  have hYX : 16384 * X = 243 * Y + 8432 := by
    dsimp only [Y]
    clear * - hA hX hscale
    omega
  have hm : Nat.ModEq 16384 (243 * Y) (243 * 10416) := by
    change (243 * Y) % 16384 = (243 * 10416) % 16384
    clear * - hYX
    omega
  have hmod : Y % 16384 = 10416 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 243) hm
  let j := Y / 16384
  have hy : Y = 10416 + 2 ^ 14 * j := by dsimp only [j]; clear * - hmod; omega
  have hx : X = 155 + 243 * j := by clear * - hYX hy; omega
  have hstep : shortcutStep^[14] Y = X := by
    rw [hy, shortcutIterate_add_pow, show shortcutStep^[14] 10416 = 155 by decide,
      show shortcutSlope 14 10416 = 243 by decide, hx]
  have hfirst : shortcutStep^[h] (2 ^ h * u - 1) = Y := adaptive_odd_shift h u hu
  exact (deepIntervalLabel hp hfirst).trans ((deepIntervalLabel hp hstep).trans (hp v).symm)



private def upperSeed : EarlySignedAffine := ⟨29127,262144⟩
private def parentRay : EarlySignedAffine := ⟨262144,2359296⟩
private def donor : TriplingClockTwentyOneShallowDonors.DonorRoute := ⟨⟨6562,59049⟩,[],(18,0)⟩
private theorem funded : TriplingClockTwentyOneShallowDonors.checkDonorRoute
    parentRay upperSeed 0 donor=true := by decide +kernel

private def firstUpper : EarlySignedAffine := ⟨262142,2359296⟩
private def secondUpper : EarlySignedAffine := ⟨524285,4718592⟩
private theorem upperJoin : earlySignedCheck parentRay secondUpper 0 (2,3) firstUpper []=true := by decide +kernel

private theorem gateLight {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {x : ℕ}
    (binary : x%16=7 ∨ x%16=14) (p : x%4782969≠1) (m : x%4782969≠4782952) : W x≤x := by
  have h : x%4≠1 := by clear * - binary;rcases binary with h|h <;> omega
  have d : x%262144≠194543 := by clear * - binary;rcases binary with h|h <;> omega
  apply hw.2.2 x _ (.inl h) d
  have h1 : x%8192≠2031 := by clear * - binary;rcases binary with h|h <;> omega
  have h2 : x%16≠1 := by clear * - binary;rcases binary with h|h <;> omega
  have h5 : x%1099511627776≠1099511627759 := by clear * - binary;rcases binary with h|h <;> omega
  have h6 : x%1099511627776≠1099511627768 := by clear * - binary;rcases binary with h|h <;> omega
  have h7 : x%1099511627776≠1099511627775 := by clear * - binary;rcases binary with h|h <;> omega
  have h8 : x%1099511627776≠0 := by clear * - binary;rcases binary with h|h <;> omega
  simp [extendedTriplingWeight,h1,h2,p,m,h5,h6,h7,h8]

/-- At depths from 18, either the direct gate at C or the gate at 2C pays the
same 18-step ordinary donor. -/
theorem triplingClockThirteenPhaseThreeTwoBandsModuloEightyOne {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b d u v : ℕ} (hd : 18≤d) (base : b=2^d*u)
    (guard : (b%81=10 ∧ b%43046721≠10 ∧ b%43046721≠43046569) ∨
      (b%81=46 ∧ b%43046721≠21523366 ∧ b%43046721≠21523285))
    (oddv : Odd v) (physical : 3^(d+3)*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have adm : b%9=1 := by clear * - guard;rcases guard with ⟨h,_,_⟩|⟨h,_,_⟩ <;> omega
  have hu : 0<u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at physical; omega
  have b18 : 262144 ∣ b := by
    rw [base]
    exact (Nat.pow_dvd_pow 2 hd).trans (dvd_mul_right _ _)
  have mod18 := Nat.mod_eq_zero_of_dvd b18
  let C := (b-1)/9
  have repC : b=9*C+1 := by dsimp [C];clear * - adm;omega
  have c18 : C%262144=29127 := by clear * - repC mod18;omega
  let j := C/262144
  have affineC : C=29127+262144*j := by dsimp [j];clear * - c18;omega
  have affineB : b=262144+2359296*j := by clear * - repC affineC;omega
  have rank := (extendedTriplingWeight_ge b).trans (hw.1 b)
  have cmod : C%16=7 := by clear * - c18;omega
  have gate : P C ↔ P (9*C-1) := by
    rcases guard with ⟨band,one,minus⟩ | ⟨band,one,minus⟩
    · have cost := gateLight hw (Or.inl cmod)
        (by clear * - repC one;omega) (by clear * - repC minus;omega)
      exact below C (by clear * - c18;omega) (by clear * - repC band;omega)
        (cost.trans_lt ((by clear * - repC;omega : C<b).trans_le rank))
    · have bit : (2*C)%16=14 := by clear * - cmod;omega
      have hc1 : (2*C)%4782969≠1 := by
        intro h
        have hm : 2*C ≡ 1 [MOD 4782969] := h
        have lifted := (hm.mul_left' 9).add_right 2
        rw [←show 2*b=9*(2*C)+2 by clear * - repC;omega] at lifted
        have cert : 9*1+2 ≡ 2*21523366 [MOD 43046721] := by decide
        exact one (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 43046721 2) (lifted.trans cert))
      have hc2 : (2*C)%4782969≠4782952 := by
        intro h
        have hm : 2*C ≡ 4782952 [MOD 4782969] := h
        have lifted := (hm.mul_left' 9).add_right 2
        rw [←show 2*b=9*(2*C)+2 by clear * - repC;omega] at lifted
        have cert : 9*4782952+2 ≡ 2*21523285 [MOD 43046721] := by decide
        exact minus (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 43046721 2) (lifted.trans cert))
      have cost := gateLight hw (Or.inr bit) hc1 hc2
      have at2 := below (2*C) (by clear * - c18;omega) (by clear * - repC band;omega)
        (cost.trans_lt ((by clear * - repC;omega : 2*C<b).trans_le rank))
      have d2 := deepIntervalLabel hp (shortcutFork_halvings 1 C)
      change P (2*C) ↔ P C at d2
      have joined := earlySignedCheck_sound hp hw upperJoin j (show parentRay.value j≤b from affineB.symm.le) below
      have eq1 : firstUpper.value j=9*C-1 := by change 262142+2359296*j=9*C-1;clear * - affineC;omega
      have eq2 : secondUpper.value j=9*(2*C)-1 := by change 524285+4718592*j=9*(2*C)-1;clear * - affineC;omega
      rw [eq1,eq2] at joined
      exact d2.symm.trans (at2.trans joined.symm)
  have cOne : P C ↔ P 1 := by
    have bEq : parentRay.value j=b := affineB.symm
    have cEq : upperSeed.value j=C := affineC.symm
    exact cEq ▸ TriplingClockTwentyOneShallowDonors.triplingAffineIntervalDonor38RouteToOne
      hp hw funded j bEq.le below
  let h := d-1
  have signed := triplingClockThirteenFourDonorLabel hp hu oddv
    (show 3^(h+4)*u=1+2^13*v by rwa [show h+4=d+3 by dsimp [h];omega])
  have two : b=2*(2^h*u) := by
    rw [base,show d=1+h by dsimp [h];omega,pow_add]
    ring
  have site : 2*(2^h*u-1)=9*C-1 := by clear * - repC two;omega
  have step := deepIntervalLabel hp (shortcutFork_halvings 1 (2^h*u-1))
  change P (2*(2^h*u-1)) ↔ P (2^h*u-1) at step
  rw [site] at step
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) (Or.inr rfl) physical
  rw [←base] at upper
  have hl := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 38<2^18)
    (Nat.pow_le_pow_right (by decide) hd)) hu
  rw [←base] at hl
  have lower := TriplingInitialInterval38.initial_interval hp hw below hu (hl.trans_le rank)
  have start := deepIntervalLabel hp (shortcutFork_halvings d u)
  rw [←base] at start
  exact start.trans (lower.trans (cOne.symm.trans (gate.trans (step.trans (signed.trans upper.symm)))))

/-- On phase D=d+3, all depths from 18 upwards use the same positive ordinary
donor when B=10 modulo 81, outside the two possible gate surcharges. -/
theorem triplingClockThirteenPhaseThreeTenModEightyOne {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b d u v : ℕ} (hd : 18≤d) (base : b=2^d*u) (band : b%81=10)
    (one : b%43046721≠10) (minus : b%43046721≠43046569)
    (oddv : Odd v) (physical : 3^(d+3)*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  exact triplingClockThirteenPhaseThreeTwoBandsModuloEightyOne hp hw hd base
    (.inl ⟨band,one,minus⟩) oddv physical below

#print axioms triplingClockThirteenFourDonorLabel
#print axioms triplingClockThirteenPhaseThreeTenModEightyOne
#print axioms triplingClockThirteenPhaseThreeTwoBandsModuloEightyOne
end CollatzConjecture.TriplingClockThirteenPhaseThreeBand
