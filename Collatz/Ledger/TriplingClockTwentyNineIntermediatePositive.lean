import Collatz.Ledger.TriplingClockTwentyNinePositiveTail
import Collatz.Ledger.TriplingClockFortyTwoShallow
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149ProtectedTwo

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

private theorem clock29IntermediateLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def clock29IntermediateResidue (h : ℕ) : ℕ :=
  match h with
  | 28 => 359
  | 29 => 1273
  | 30 => 1001
  | 31 => 865
  | _ => 797

private def clock29IntermediateNineParameters (h : ℕ) : ℕ × ℕ × ℕ :=
  match h with
  | 28 => (1458, 359, 2 ^ 27)
  | 29 => (1458, 1273, 2 ^ 28)
  | 30 => (1458, 1001, 2 ^ 29)
  | 31 => (486, 379, 2 ^ 30)
  | _ => (486, 311, 2 ^ 29)

private def clock29IntermediateNineFamily (h : ℕ) : TriplingAffineCofactorFamily :=
  let p := clock29IntermediateNineParameters h
  ⟨p.1, p.2.1, p.2.2, 1, 0, 9, 0⟩

-- These are the forced rows of OddNineBudget, with their own raw prices.
private def clock29IntermediateNineChart (h : ℕ) : TriplingAffineCofactorChart :=
  match h with
  | 28 => ⟨0, 0, [⟨2940867, 14, 0, 4, true, 0, 13, true⟩,
      ⟨12925, 3, 2, 0, true, 13, 2, true⟩], (3, 1)⟩
  | 29 => ⟨0, 0, [⟨20856771, 15, 0, 4, true, 0, 14, true⟩,
      ⟨91657, 4, 2, 0, true, 15, 4, true⟩, ⟨45829, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩
  | 30 => ⟨0, 0, [⟨32800707, 16, 0, 4, true, 0, 15, true⟩,
      ⟨144145, 5, 2, 0, true, 14, 3, true⟩, ⟨72073, 4, 2, 0, true, 5, 4, true⟩,
      ⟨36037, 3, 2, 0, true, 3, 2, true⟩], (3, 1)⟩
  | 31 => ⟨0, 0, [⟨1164294, 11, 0, 4, true, 0, 10, true⟩,
      ⟨1164483, 11, 0, 3, true, 6, 6, true⟩, ⟨582258, 10, 0, 1, false, 6, 5, true⟩,
      ⟨4657608, 13, 0, 3, false, 9, 12, true⟩], (13, 1)⟩
  | _ => ⟨0, 0, [⟨1910790, 12, 0, 4, true, 0, 11, true⟩,
      ⟨955485, 11, 0, 2, false, 6, 5, true⟩, ⟨8398, 1, 2, 0, true, 10, 0, true⟩], (1, 1)⟩

private def clock29IntermediateStop (h : ℕ) : ℕ :=
  match h with
  | 28 => 8
  | 29 | 30 => 10
  | 31 => 13
  | _ => 14

private def clock29IntermediatePrice (h : ℕ) : ℕ := 3 * 2 ^ (h - 1)

private theorem clock29IntermediateSmallPrice {h : ℕ} (hlo : 28 ≤ h) :
    (2 : ℕ) ^ 25 ≤ clock29IntermediatePrice h := by
  unfold clock29IntermediatePrice
  exact (Nat.pow_le_pow_right (by decide) (show 25 ≤ h - 1 by omega)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < (3 : ℕ)))

private theorem clock29IntermediateResidueOfShape {v h t : ℕ} (hlo : 28 ≤ h) (hhi : h ≤ 32)
    (hv : v % 486 = 385) (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t) (ht : Odd t) :
    t % 1458 = clock29IntermediateResidue h := by
  have hv' : v % 243 = 142 := by rw [← Nat.mod_mod_of_dvd v (by decide : 243 ∣ 486), hv]
  have hs : (3 * v + 1) % 729 = 427 := by omega
  have hknown : 2 ^ (h + 1) * clock29IntermediateResidue h % 729 = 427 := by
    interval_cases h <;> decide
  have hmod : Nat.ModEq 729 (2 ^ (h + 1) * t) (2 ^ (h + 1) * clock29IntermediateResidue h) := by
    change (2 ^ (h + 1) * t) % 729 = _
    rw [← hsecondary, hs, hknown]
  have hternary := hmod.cancel_left_of_coprime ((by decide : Nat.Coprime 729 2).pow_right _)
  have hodd : Odd (clock29IntermediateResidue h) := by interval_cases h <;> decide
  have hparity : Nat.ModEq 2 t (clock29IntermediateResidue h) :=
    (Nat.odd_iff.mp ht).trans (Nat.odd_iff.mp hodd).symm
  have hfinal := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 729)).mp ⟨hparity, hternary⟩
  change t % 1458 = clock29IntermediateResidue h % 1458 at hfinal
  have hsmall : clock29IntermediateResidue h < 1458 := by interval_cases h <;> decide
  rwa [Nat.mod_eq_of_lt hsmall] at hfinal

private theorem clock29IntermediateNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b h t : ℕ} (hlo : 28 ≤ h) (hhi : h ≤ 32) (hr : t % 1458 = clock29IntermediateResidue h)
    (hprice : clock29IntermediatePrice h * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P t ↔ P (9 * t) := by
  have hc : (clock29IntermediateNineChart h).checked (clock29IntermediateNineFamily h) = true := by
    interval_cases h <;> decide
  have hm : (clock29IntermediateNineFamily h).modulus ∣ 1458 := by interval_cases h <;> decide
  have he : t % (clock29IntermediateNineFamily h).modulus = (clock29IntermediateNineFamily h).residue := by
    rw [← Nat.mod_mod_of_dvd t hm, hr]
    interval_cases h <;> decide
  have hi : (clock29IntermediateNineChart h).index =
      (t / (clock29IntermediateNineFamily h).modulus) % 2 ^ (clock29IntermediateNineChart h).precision := by
    interval_cases h <;> simp [clock29IntermediateNineChart, Nat.mod_one]
  have hf : (clock29IntermediateNineFamily h).price ≤ clock29IntermediatePrice h := by
    interval_cases h <;> decide
  have hp' := triplingAgreement_of_affineCofactorChart hp hW hc he hi
    ((Nat.mul_le_mul_right t hf).trans hprice) hbelow
  simpa only [clock29IntermediateNineFamily, one_mul, add_zero] using hp'

private theorem clock29IntermediateFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b a t : ℕ} (ht : Odd t) (hr : (a = 4 ∧ t % 243 = 116) ∨ (a = 5 ∧ t % 243 = 29))
    (hprice : 2 ^ 25 * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ a * t) ↔ P (3 ^ 7 * t) := by
  have hf : triplingPositiveFourWindowPrice 7 ≤ 2 ^ 25 := by decide
  apply triplingPositive_pureWindowFromFour hp hW (by omega) (by omega) ht _ _
    ((Nat.mul_le_mul_right t hf).trans hprice) hbelow
  · rcases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;>
      rw [← Nat.mod_mod_of_dvd t (by decide : 3 ∣ 243), hr]
  intro i hai hiz
  rcases hr with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · have hr' : Nat.ModEq 243 t 116 := hr
    have he : triplingPositiveFourBase i t % 243 = triplingPositiveFourBase i 116 % 243 :=
      ((hr'.mul_left 3).mul_left (2 ^ (2 * i + 2))).add_left 4
    rw [he]
    interval_cases i <;> decide
  · have hr' : Nat.ModEq 243 t 29 := hr
    have he : triplingPositiveFourBase i t % 243 = triplingPositiveFourBase i 29 % 243 :=
      ((hr'.mul_left 3).mul_left (2 ^ (2 * i + 2))).add_left 4
    rw [he]
    interval_cases i <;> decide

-- The protected phase-six to phase-seven row of ClockThirtyOneEarlyShallow.
private def clock29IntermediateSixFamily : TriplingAffineCofactorFamily :=
  ⟨18, 13, 2 ^ 18, 3 ^ 6, 0, 3 ^ 7, 0⟩

private theorem clock29IntermediateSixChecked :
    (⟨0, 0, [⟨8626347, 14, 0, 2, true, 1, 14, false⟩,
      ⟨34504812, 16, 0, 3, false, 13, 15, false⟩, ⟨8626233, 14, 0, 1, false, 15, 13, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock29IntermediateSixFamily = true := by decide

private theorem clock29IntermediateFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (ht : Odd t) (hr : t % 1458 = 1273)
    (hprice : 2 ^ 25 * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 5 * t) ↔ P (3 ^ 7 * t) := by
  let c := 2 + 8192 * t
  have hr' : Nat.ModEq 243 t 58 := by rw [Nat.ModEq, ← Nat.mod_mod_of_dvd t (by decide : 243 ∣ 1458), hr]
  have hc : c % 243 = 73 := by
    have h := (hr'.mul_left 8192).add_left 2
    exact h
  have hc9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), hc]
  have h16 : c % 16 = 2 := by dsimp [c]; omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hlight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (by rw [hc]; decide) (by rw [hc]; decide)
  have hcost : c < b := by dsimp [c]; have := ht.pos; omega
  have hfirst := triplingPositive_nextPure_fromTwo hp (i := 5) (by decide) ht hc9
    (hlight.le.trans_lt (hcost.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))) hbelow
  have h18 : t % 18 = 13 := by rw [← Nat.mod_mod_of_dvd t (by decide : 18 ∣ 1458), hr]
  have hsmall : 2 ^ 18 * t ≤ b := (Nat.mul_le_mul_right t (by decide : (2 : ℕ) ^ 18 ≤ 2 ^ 25)).trans hprice
  have hnext := triplingAgreement_of_affineCofactorChart hp hW clock29IntermediateSixChecked h18
    (Nat.mod_one _).symm hsmall hbelow
  exact hfirst.trans (by simpa only [clock29IntermediateSixFamily, add_zero] using hnext)

private def clock29IntermediateMixedFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 865, 2 ^ 18, 3 ^ 8, 2, 3 ^ 7, 0⟩

private theorem clock29IntermediateMixedChecked :
    (⟨0, 0, [⟨127549459, 15, 2, 0, true, 0, 14, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock29IntermediateMixedFamily = true := by decide

private theorem clock29IntermediateSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b h t : ℕ} (hlo : 28 ≤ h) (hhi : h ≤ 32) (ht : Odd t) (hr : t % 1458 = clock29IntermediateResidue h)
    (hprice : clock29IntermediatePrice h * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P t ↔ P (3 ^ 7 * t) := by
  have hcap : 1048576 * triplingPositiveSmallPhaseBase t (clock29IntermediateStop h - 1) < W b := by
    have htpos := ht.pos
    have hraw : 1048576 * triplingPositiveSmallPhaseBase t (clock29IntermediateStop h - 1) <
        clock29IntermediatePrice h * t := by
      interval_cases h <;>
        norm_num [clock29IntermediateStop, clock29IntermediatePrice, triplingPositiveSmallPhaseBase,
          Nat.mul_add, Nat.mul_assoc] <;> omega
    exact hraw.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hstop : 4 < clock29IntermediateStop h := by interval_cases h <;> decide
  have hentry := triplingPositive_smallPhaseCapWindow hp hW.2.1 ht (by decide : 4 ≤ 4) hstop hcap hbelow
  have hnine := clock29IntermediateNine hp hW hlo hhi hr hprice hbelow
  have hc : P (9 * t) ↔ P (triplingPositiveFlatPhase t (clock29IntermediateStop h)) := by
    simpa only [triplingPositiveFlatPhase, triplingMixedPhaseLabel, show (4 : ℕ) / 2 = 2 by decide,
      show (4 : ℕ) % 2 = 0 by decide, ite_true, show (3 : ℕ) ^ 2 = 9 by decide] using hentry
  refine hnine.trans (hc.trans ?_)
  have hsmall : 2 ^ 25 * t ≤ b :=
    (Nat.mul_le_mul_right t (clock29IntermediateSmallPrice hlo)).trans hprice
  interval_cases h
  · change P (3 ^ 4 * t) ↔ P (3 ^ 7 * t)
    have he : t % 243 = 116 := by rw [← Nat.mod_mod_of_dvd t (by decide : 243 ∣ 1458), hr]; decide
    exact clock29IntermediateFour hp hW ht (Or.inl ⟨rfl, he⟩) hsmall hbelow
  · exact clock29IntermediateFive hp hW ht hr hsmall hbelow
  · change P (3 ^ 5 * t) ↔ P (3 ^ 7 * t)
    have he : t % 243 = 29 := by rw [← Nat.mod_mod_of_dvd t (by decide : 243 ∣ 1458), hr]; decide
    exact clock29IntermediateFour hp hW ht (Or.inr ⟨rfl, he⟩) hsmall hbelow
  · have h19 := triplingAgreement_of_affineCofactorChart hp hW clock29IntermediateMixedChecked hr
      (Nat.mod_one _).symm
      ((Nat.mul_le_mul_right t (by decide : (2 : ℕ) ^ 18 ≤ 2 ^ 25)).trans hsmall) hbelow
    change P (2 + 3 ^ 8 * t) ↔ P (3 ^ 7 * t)
    simpa only [clock29IntermediateMixedFamily, add_zero, add_comm 2] using h19
  · rfl

/-- A funded path to pure phase seven can enter the protected flat window
without paying for the preceding capped phases again. -/
theorem triplingPositive_tailFromPhaseSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t n : ℕ} (hn : 18 ≤ n) (ht : Odd t)
    (hseven : P t ↔ P (3 ^ 7 * t)) (height : triplingPositiveNineteenWindowPrice 8 * t ≤ b)
    (hwindow : triplingPositiveProtectedPhasePrice (n - 2) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P (1 + 2 ^ n * t) := by
  have hpure := triplingPositive_pureWindowFromSeven hp hW ht (by decide : 7 ≤ 8) height hbelow
  have hflat := triplingPositive_lightFlatWindow hp hW ht (by decide : 16 ≤ 16)
    (by omega : 16 ≤ n - 2) hwindow hbelow
  change P (3 ^ 8 * t) ↔ P (triplingPositiveFlatPhase t (n - 2)) at hflat
  have hlabel := triplingRationalBridgePhase hp (n := n) (E := 0) (i := n / 2 - 1) ht (by omega)
  simp only [pow_zero, one_mul] at hlabel
  have hh : triplingPositiveFlatPhase t (n - 2) = triplingMixedPhaseLabel t (n / 2 - 1) (n % 2) := by
    unfold triplingPositiveFlatPhase
    rw [show (n - 2) / 2 = n / 2 - 1 by omega, show (n - 2) % 2 = n % 2 by omega]
  rw [hh] at hflat
  exact hseven.trans (hpure.trans (hflat.trans hlabel.symm))

private theorem clock29IntermediateDyadicBudget {b v x : ℕ} (hbig : 3 ≤ v)
    (hprice : 5 * v ≤ 2 * b) (hdyadic : 3 * v + 1 = 4 * x) : 3 * x ≤ b := by omega

private theorem clock29IntermediatePriceOfShape {b v h t : ℕ} (hpos : 1 ≤ h)
    (hbig : 3 ≤ v) (hprice : 5 * v ≤ 2 * b) (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t) :
    clock29IntermediatePrice h * t ≤ b := by
  have hdyadic : 3 * v + 1 = 4 * (2 ^ (h - 1) * t) := by
    rw [hsecondary, show h + 1 = 2 + (h - 1) by omega, pow_add, mul_assoc] <;> rfl
  rw [clock29IntermediatePrice, mul_assoc]
  exact clock29IntermediateDyadicBudget hbig hprice hdyadic

private theorem clock29IntermediateTailBudgets {b h t : ℕ} (hlo : 28 ≤ h) (hhi : h ≤ 32)
    (hbudget : clock29IntermediatePrice h * t ≤ b) :
    triplingPositiveNineteenWindowPrice 8 * t ≤ b ∧
      triplingPositiveProtectedPhasePrice (h - 9 - 2) * t ≤ b := by
  have hsmall : 2 ^ 25 * t ≤ b :=
    (Nat.mul_le_mul_right t (clock29IntermediateSmallPrice hlo)).trans hbudget
  have hcoef : triplingPositiveProtectedPhasePrice (h - 9 - 2) ≤ 2 ^ 25 := by
    unfold triplingPositiveProtectedPhasePrice
    have he : (h - 9 - 2 - 1) / 2 - 4 ≤ 6 := by omega
    calc
      _ ≤ 20 + 2 ^ 15 * 3 ^ 6 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)) _
      _ ≤ 2 ^ 25 := by decide
  exact ⟨(Nat.mul_le_mul_right t (by decide : triplingPositiveNineteenWindowPrice 8 ≤ 2 ^ 25)).trans hsmall,
    (Nat.mul_le_mul_right t hcoef).trans hsmall⟩

private theorem clock29IntermediateCofactorLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {h v t : ℕ} (hv : Odd v) (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t) : P v ↔ P t := by
  have hstep : shortcutStep v = 2 ^ h * t := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hsecondary, pow_succ,
      show 2 ^ h * 2 * t = 2 * (2 ^ h * t) by ring]
    omega
  have hfirst := hp v
  rw [hstep] at hfirst
  exact hfirst.trans (clock29IntermediateLabel hp (shortcutFork_halvings h t))

set_option maxHeartbeats 12000000 in
private theorem clock29IntermediateCofactorWithBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v h t : ℕ} (hres : v % 86093442 = 63685825) (hv : Odd v)
    (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t) (hlo : 28 ≤ h) (hhi : h ≤ 32) (ht : Odd t)
    (hprice : 5 * v ≤ 2 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 14 * v) / 3 ^ 10) ↔ P v := by
  have hv' : v % 486 = 385 := by rw [← Nat.mod_mod_of_dvd v (by decide : 486 ∣ 86093442), hres]
  have htr := clock29IntermediateResidueOfShape hlo hhi hv' hsecondary ht
  have hbig : 63685825 ≤ v := by rw [← hres]; exact Nat.mod_le _ _
  have hbudget := clock29IntermediatePriceOfShape ((by decide : 1 ≤ 28).trans hlo)
    ((by decide : 3 ≤ 63685825).trans hbig) hprice hsecondary
  have hseven := clock29IntermediateSeven hp hW hlo hhi ht htr hbudget hbelow
  have ⟨height, hwindow⟩ := clock29IntermediateTailBudgets (b := b) (h := h) (t := t) hlo hhi hbudget
  have hn : 18 ≤ h - 9 := Nat.le_sub_of_add_le ((by decide : 18 + 9 ≤ 28).trans hlo)
  have hright := triplingPositive_tailFromPhaseSeven hp hW (n := h - 9) hn ht hseven height hwindow hbelow
  have hvprice : v ≤ b := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right v (by decide : 2 ≤ 5)).trans hprice) (by decide)
  have hleft := triplingClock29_positiveAttachment hp hW (h := h) (t := t) hres
    ((by decide : 9 ≤ 28).trans hlo) hsecondary hvprice hbelow
  have htarget := clock29IntermediateCofactorLabel hp (h := h) (t := t) hv hsecondary
  exact hleft.trans (hright.symm.trans htarget.symm)

/-- The five intermediate secondary depths use the forced odd-nine row
and enter the protected window at the earliest of four paid stops. -/
theorem triplingAgreement_of_clockTwentyNineIntermediatePositive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t)
    (hlo : 28 ≤ h) (hhi : h ≤ 32) (ht : Odd t) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 63685825 :=
    triplingUpperCofactorResidue (m := 16) (r := 63685825) (by omega) (by decide) hshape hv (by decide)
  have hprice := triplingUpperCofactor_budget_of_topProfile (A := 5) (B := 2) hmax hD hshape (by decide)
  have hconnect := clock29IntermediateCofactorWithBudget hp hW hres hv hsecondary hlo hhi ht hprice hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hmax hD (by decide) hshape hadm hconnect hbelow

def TriplingClockTwentyNineIntermediatePositiveCovered (b : ℕ) : Prop :=
  b % 9 = 1 ∧ ∃ d D u v h t : ℕ, b = 2 ^ d * u ∧ 19 ≤ d ∧ D ≤ 42 ∧
    (D = d + 2 ∨ D = d + 3) ∧ 3 ^ D * u = 1 + 2 ^ 29 * v ∧ Odd v ∧
    3 * v + 1 = 2 ^ (h + 1) * t ∧ 28 ≤ h ∧ h ≤ 32 ∧ Odd t

theorem triplingAgreement_of_clockTwentyNineIntermediatePositiveCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwentyNineIntermediatePositiveCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hadm, d, D, u, v, h, t, rfl, hd, hmax, hD, hshape, hv, hsecondary, hlo, hhi, ht⟩ := h
  exact triplingAgreement_of_clockTwentyNineIntermediatePositive hp hW hd hmax hD hshape hv
    hsecondary hlo hhi ht hadm hbelow

#print axioms triplingPositive_tailFromPhaseSeven
#print axioms triplingAgreement_of_clockTwentyNineIntermediatePositive
#print axioms triplingAgreement_of_clockTwentyNineIntermediatePositiveCovered

end CollatzConjecture
