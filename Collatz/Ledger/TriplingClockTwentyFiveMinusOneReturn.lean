import Collatz.Ledger.TriplingClockTwentyFiveFundedDeep
import Collatz.Ledger.TriplingClockTwentySevenLightOdd

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem clock25MinusOneLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingClockTwentyFiveMinusOneProfile : TriplingRationalPositiveExitProfile :=
  ⟨17, 27, 502322218, 40, 6, 27, 0⟩

private theorem clock25MinusOneProfileChecked : triplingClockTwentyFiveMinusOneProfile.Certified := by
  unfold TriplingRationalPositiveExitProfile.Certified
  decide

private def clock25MinusOneHelper : EarlySignedAffine := ⟨1010387314, 2717908992⟩

private def clock25MinusOnePrice : EarlySignedAffine := ⟨1296218067, 3486784401⟩

private theorem clock25MinusOneHelperChecked :
    triplingFundedAffineCheck clock25MinusOnePrice ⟨9093485825, 24461180928⟩ (0, 0)
      clock25MinusOneHelper [⟨clock25MinusOneHelper, false, false, 0, 0⟩] = true := by decide

private theorem clock25MinusOneNineteenLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {m e z : ℕ} (hm : 3 ≤ m) : W (triplingPositiveNineteenBase m e z) ≤ triplingPositiveNineteenBase m e z := by
  let c := triplingPositiveNineteenBase m e z
  have h16 : c % 16 = 3 := by
    obtain ⟨j, hj⟩ := (show 16 ∣ (2 : ℕ) ^ (14 + e) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ 14 + e))
    dsimp only [c, triplingPositiveNineteenBase]
    rw [hj, mul_assoc, Nat.add_mul_mod_self_left]
  have h27 : c % 27 = 19 := by
    obtain ⟨j, hj⟩ := (show 27 ∣ (3 : ℕ) ^ m from Nat.pow_dvd_pow 3 hm)
    dsimp only [c, triplingPositiveNineteenBase]
    rw [hj, show 19 + 2 ^ (14 + e) * (27 * j * z) = 19 + 27 * (2 ^ (14 + e) * (j * z)) by ring,
      Nat.add_mul_mod_self_left]
  have avoid {d n r : ℕ} (hd : d ∣ n) (hr : c % d ≠ r % d) : c % n ≠ r := by
    intro he
    apply hr
    rw [← Nat.mod_mod_of_dvd c hd, he]
  have a16 (n r : ℕ) (hn : 16 ∣ n) (hr : r % 16 ≠ 3) : c % n ≠ r :=
    avoid hn (by rw [h16]; exact hr.symm)
  have h1 := avoid (n := 4782969) (r := 1) (show 27 ∣ 4782969 by decide) (by rw [h27]; decide)
  have h17 := avoid (n := 4782969) (r := 4782952) (show 27 ∣ 4782969 by decide) (by rw [h27]; decide)
  have hlight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, a16 8192 2031 (by decide) (by decide),
      a16 16 1 (by decide) (by decide), h1, h17,
      a16 1099511627776 1099511627759 (by decide) (by decide),
      a16 1099511627776 1099511627768 (by decide) (by decide),
      a16 1099511627776 1099511627775 (by decide) (by decide),
      a16 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]; decide
  exact hW.2.2 c hlight (Or.inl h4) (a16 262144 194543 (by decide) (by decide))

private def clock25MinusOneWindowPrice (h : ℕ) : ℕ := 19 + 2 ^ 15 * 3 ^ ((h - 3) / 2 - 5)

private theorem clock25MinusOneWindowCoefficient (n : ℕ) :
    3 * clock25MinusOneWindowPrice (20 + n) + 2 < 4 * 2 ^ (20 + n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    unfold clock25MinusOneWindowPrice at ih ⊢
    rw [show (20 + (n + 2) - 3) / 2 - 5 = (20 + n - 3) / 2 - 5 + 1 by omega,
      pow_succ, show (2 : ℕ) ^ (20 + (n + 2)) = 4 * 2 ^ (20 + n) by
        rw [show 20 + (n + 2) = (20 + n) + 2 by omega, pow_add]; ring]
    norm_num at ih ⊢
    omega

private theorem clock25MinusOneWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h z v : ℕ} (hh : 20 ≤ h) (hz : Odd z) (hshape : v + 3 = 2 ^ (h + 3) * z)
    (hraw : v ≤ 6 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel z ((h - 5) / 2) ((h - 5) % 2)) ↔
      P (triplingMixedPhaseLabel z ((h - 3) / 2) ((h - 3) % 2)) := by
  have hcoef := clock25MinusOneWindowCoefficient (h - 20)
  rw [Nat.add_sub_of_le hh] at hcoef
  have hbound : 4 * (2 ^ h * z) ≤ 3 * b + 1 := by
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide,
      show (2 : ℕ) ^ h * 8 * z = 8 * (2 ^ h * z) by ring] at hshape
    omega
  have hbudget : clock25MinusOneWindowPrice h * z < b := by
    have hzpos := hz.pos
    have hh' := Nat.mul_lt_mul_of_pos_right hcoef hzpos
    rw [add_mul, mul_assoc, mul_assoc] at hh'
    omega
  apply triplingPositive_nineteenFlatWindow hp hz (by omega) (by omega) _ hbelow
  intro k hk1 hk2
  have hlight := clock25MinusOneNineteenLight hW (m := k / 2 - 5) (e := k % 2) (z := z) (by omega)
  have hsize : triplingPositiveNineteenFlatBase z k ≤ clock25MinusOneWindowPrice h * z := by
    unfold triplingPositiveNineteenFlatBase triplingPositiveNineteenBase clock25MinusOneWindowPrice
    simp only [add_mul, ← mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hz.pos)
      (Nat.mul_le_mul_right z (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))))
  exact hlight.trans_lt (hsize.trans_lt (hbudget.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))))

private theorem clock25MinusOneUpper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {v h z : ℕ} (hv : Odd v) (hz : 0 < z) (hshape : v + 3 = 2 ^ (h + 3) * z) :
    P v ↔ P (3 ^ (h + 1) * z - 1) := by
  let t := 2 ^ h * (3 * z) - 1
  have hpos : 0 < 2 ^ h * (3 * z) := by positivity
  have hfirst : shortcutStep v = 2 ^ 2 * t := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    have he : 8 * (2 ^ h * (3 * z)) = 3 * (v + 3) := by
      rw [hshape, pow_add]
      ring
    dsimp only [t]
    omega
  have hl := clock25MinusOneLabel hp (shortcutFork_halvings 2 t)
  rw [← hfirst] at hl
  have hu := adaptive_odd_shift h (3 * z) (by positivity)
  rw [show 3 ^ h * (3 * z) = 3 ^ (h + 1) * z by rw [pow_succ]; ring] at hu
  exact (hp v).trans (hl.trans (clock25MinusOneLabel hp hu))

private theorem clock25MinusOneLower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {v h z : ℕ} (hh : 20 ≤ h) (hz : Odd z) (hres : v % 20920706406 = 7777308397)
    (hshape : v + 3 = 2 ^ (h + 3) * z) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P (triplingMixedPhaseLabel z ((h - 5) / 2) ((h - 5) % 2)) := by
  let j := v / 20920706406
  let f := (104444 + 2 ^ 10 * v) / 3 ^ 10
  let l := (374 + v) / 27
  have hv : v = 7777308397 + 20920706406 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hf : f = 134870428 + 362797056 * j := by dsimp only [f]; rw [hv]; omega
  have hL : 27 * l = 374 + v := by dsimp only [l]; rw [hv]; omega
  have hl : l = 288048473 + 774840978 * j := by dsimp only [l]; rw [hv]; omega
  have hland : shortcutStep^[10] f = l := by
    rw [hf, hl, show 134870428 + 362797056 * j = 134870428 + 2 ^ 10 * (354294 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[10] 134870428 = 288048473 by decide,
      show shortcutSlope 10 134870428 = 2187 by decide]
    ring
  have hs : (3 : ℤ) ^ 3 * (l : ℤ) = 371 + 2 ^ (20 + 0 : ℕ) * ((2 ^ (h - 17) * z : ℕ) : ℤ) := by
    have hL' : 27 * l = 371 + 2 ^ (h + 3) * z := by omega
    rw [show h + 3 = (20 + 0) + (h - 17) by omega, pow_add, mul_assoc] at hL'
    exact_mod_cast hL'
  have hr := triplingRationalReplay_scaled (m := 3) (g := 20) (k := 0) (E := 7) (A := 1)
    (by decide) hs (by decide) (by decide)
  have hpL : shortcutStep^[20] l = 1 + 2 ^ (h - 17) * (3 ^ 7 * z) := by
    rw [pow_zero, one_mul] at hr
    rw [hr]
    ring
  have hphase := triplingRationalBridgePhase hp (n := h - 17) (E := 7) (i := (h - 5) / 2) hz (by omega)
  rw [show (h - 17) % 2 = (h - 5) % 2 by omega] at hphase
  exact (clock25MinusOneLabel hp hland).trans ((clock25MinusOneLabel hp hpL).trans hphase)

/-- A protected rational helper moves the upper reference to the adjacent
minus-one phase. The two positive indices are then joined at light prices. -/
theorem triplingAgreement_of_clockTwentyFiveMinusOneCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v h z : ℕ} (hres : v % 20920706406 = 7777308397) (hv : Odd v) (hraw : v ≤ 6 * b)
    (hh : 20 ≤ h) (hz : Odd z) (hshape : v + 3 = 2 ^ (h + 3) * z)
    (hfree : (3 ^ h * z) % 4 = 3) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 20920706406
  let c := clock25MinusOneHelper.value j
  have hvj : v = 7777308397 + 20920706406 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hbudget : clock25MinusOnePrice.value j ≤ b := by
    change 1296218067 + 3486784401 * j ≤ b
    omega
  have hc : 0 < c := by change 0 < 1010387314 + 2717908992 * j; omega
  have hpaid : P c ↔ P (9 * c - 1) := by
    have hp0 := triplingAgreement_of_fundedAffineCheck hp hW clock25MinusOneHelperChecked hbudget hbelow
    convert hp0 using 2
    change 9 * (1010387314 + 2717908992 * j) - 1 = 9093485825 + 24461180928 * j
    omega
  have hcshape : 3 ^ 17 * c + 502322218 = 2 ^ (h + 27) * z := by
    rw [show h + 27 = 24 + (h + 3) by omega, pow_add, mul_assoc, ← hshape, hvj]
    change 3 ^ 17 * (1010387314 + 2717908992 * j) + 502322218 = 2 ^ 24 * (7777308397 + 20920706406 * j + 3)
    ring
  have hbridge := triplingAgreement_of_rationalPositiveExitHelper hp hz.pos triplingClockTwentyFiveMinusOneProfile
    clock25MinusOneProfileChecked hc (by change 40 ≤ h + 27; omega) (by change 27 ≤ h + 27; omega) hcshape hpaid
  change P (1 + 2 ^ (h + 27 - 40) * (3 ^ 6 * z)) ↔ P (3 ^ (h + 27 - 27 + 0) * z - 1) at hbridge
  rw [show h + 27 - 40 = h - 13 by omega, show h + 27 - 27 + 0 = h by omega] at hbridge
  have hrPhase := triplingRationalBridgePhase hp (n := h - 13) (E := 6) (i := (h - 3) / 2) hz (by omega)
  rw [show (h - 13) % 2 = (h - 3) % 2 by omega] at hrPhase
  have hnext := adaptive_free_phase hp hfree
  rw [show 3 * (3 ^ h * z) = 3 ^ (h + 1) * z by rw [pow_succ]; ring] at hnext
  exact (clock25MinusOneLower hp hh hz hres hshape).trans
    ((clock25MinusOneWindow hp hW hh hz hshape hraw hbelow).trans
      (hrPhase.symm.trans (hbridge.trans (hnext.trans (clock25MinusOneUpper hp hv hz.pos hshape).symm))))

/-- Clock 25 at the free adjacent phase of the depth-three negative center. -/
theorem triplingAgreement_of_clockTwentyFiveMinusOneReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h z : ℕ} (hd : 19 ≤ d) (hDmin : 21 ≤ D) (hDmax : D ≤ 42)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hraw : v ≤ 6 * (2 ^ d * u))
    (hh : 20 ≤ h) (hz : Odd z) (hzshape : v + 3 = 2 ^ (h + 3) * z)
    (hfree : (3 ^ h * z) % 4 = 3) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 20920706406 = 7777308397 :=
    triplingUpperCofactorResidue (m := 21) (r := 7777308397) hDmin (by decide) hshape hv (by decide)
  have hconnect := triplingAgreement_of_clockTwentyFiveMinusOneCofactor hp hW hres hv hraw hh hz hzshape hfree hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hDmax hphase (by decide) hshape hadm hconnect hbelow

#print axioms triplingAgreement_of_clockTwentyFiveMinusOneCofactor
#print axioms triplingAgreement_of_clockTwentyFiveMinusOneReturn

end CollatzConjecture
