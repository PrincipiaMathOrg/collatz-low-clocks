import Collatz.Ledger.TriplingClockTwentyNinePositiveTail

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 700

private def clock29RationalModulus : ℕ := 258280326

private structure Clock29RationalChart where
  seed : ℕ
  path : List EarlySignedStep
  finish : ℕ × ℕ

private def clock29RationalChart : ℕ → Clock29RationalChart
  | 1 => ⟨47764369, [⟨134185771, 12, 5, 0, true, 1, 12, false⟩,
      ⟨67092886, 11, 5, 0, true, 12, 11, false⟩,
      ⟨29819062, 13, 3, 0, true, 11, 13, false⟩,
      ⟨35341111, 18, 0, 0, false, 13, 18, false⟩], (18, 5)⟩
  | 2 => ⟨217592429, [⟨1222576939, 13, 5, 0, true, 1, 13, false⟩,
      ⟨611288470, 12, 5, 0, true, 13, 12, false⟩,
      ⟨543367531, 15, 3, 0, false, 12, 15, false⟩,
      ⟨28654147, 6, 6, 0, true, 15, 6, false⟩], (6, 6)⟩
  | 3 => ⟨44226133, [⟨248491414, 13, 5, 0, true, 1, 13, false⟩,
      ⟨110440630, 15, 3, 0, true, 13, 15, false⟩,
      ⟨130892599, 20, 0, 0, false, 15, 20, false⟩], (20, 7)⟩
  | 4 => ⟨215823311, [⟨538949719, 15, 3, 0, true, 1, 15, false⟩], (15, 8)⟩
  | 5 => ⟨172481737, [⟨51105700, 4, 8, 0, true, 1, 4, false⟩], (4, 9)⟩
  | 6 => ⟨21670787, [⟨216463447, 17, 3, 0, true, 1, 17, false⟩], (17, 10)⟩
  | 7 => ⟨75405475, [⟨158879026, 10, 6, 0, true, 1, 10, false⟩], (10, 11)⟩
  | 8 => ⟨102272819, [⟨4086298711, 19, 3, 0, true, 1, 19, false⟩], (19, 12)⟩
  | 9 => ⟨115706491, [⟨3082026358, 20, 2, 0, true, 1, 20, false⟩], (20, 13)⟩
  | 10 => ⟨122423327, [⟨19565639767, 21, 3, 0, true, 1, 21, false⟩], (21, 14)⟩
  | 11 => ⟨125781745, [], (1, 15)⟩
  | 12 => ⟨256601117, [⟨164039489623, 23, 3, 0, true, 1, 23, false⟩], (23, 16)⟩
  | 13 => ⟨63730477, [⟨81483003991, 24, 3, 0, true, 1, 24, false⟩], (24, 17)⟩
  | 14 => ⟨225575483, [⟨16022831050, 23, 1, 0, false, 1, 23, false⟩], (23, 18)⟩
  | 15 => ⟨177357823, [⟨11958150502, 15, 6, 0, false, 1, 15, false⟩], (15, 19)⟩
  | 16 => ⟨153248993, [⟨1763437213540, 24, 5, 0, true, 1, 24, false⟩], (24, 20)⟩
  | 17 => ⟨12054415, [⟨15412248460, 24, 3, 0, false, 1, 24, false⟩,
      ⟨37031162896, 11, 12, 0, true, 24, 11, false⟩], (11, 21)⟩
  | 18 => ⟨70597289, [⟨2259113248, 6, 11, 0, false, 1, 6, false⟩,
      ⟨3903747692518, 12, 14, 0, true, 6, 12, false⟩,
      ⟨64259221276, 14, 9, 0, true, 12, 14, false⟩], (14, 22)⟩
  | 19 => ⟨229008889, [⟨14656568896, 7, 11, 0, false, 1, 7, false⟩,
      ⟨25326551052262, 13, 14, 0, true, 7, 13, false⟩,
      ⟨416897959708, 15, 9, 0, true, 13, 15, false⟩], (15, 23)⟩
  | 20 => ⟨49934363, [⟨6391598464, 8, 11, 0, false, 1, 8, false⟩,
      ⟨11044682145766, 14, 14, 0, true, 8, 14, false⟩,
      ⟨181805467420, 16, 9, 0, true, 14, 16, false⟩], (16, 24)⟩
  | 21 => ⟨89537263, [⟨22921539328, 9, 11, 0, false, 1, 9, false⟩,
      ⟨39608419958758, 15, 14, 0, true, 9, 15, false⟩,
      ⟨651990451996, 17, 9, 0, true, 15, 17, false⟩], (17, 25)⟩
  | 22 => ⟨109338713, [⟨55981421056, 10, 11, 0, false, 1, 10, false⟩,
      ⟨96735895584742, 16, 14, 0, true, 10, 16, false⟩,
      ⟨1592360421148, 18, 9, 0, true, 16, 18, false⟩], (18, 26)⟩
  | 23 => ⟨248379601, [⟨254340711424, 11, 11, 0, false, 1, 11, false⟩,
      ⟨439500749340646, 17, 14, 0, true, 11, 17, false⟩,
      ⟨7234580236060, 19, 9, 0, true, 17, 19, false⟩], (19, 27)⟩
  | 24 => ⟨59619719, [⟨122101184512, 12, 11, 0, false, 1, 12, false⟩,
      ⟨210990846836710, 18, 14, 0, true, 12, 18, false⟩,
      ⟨3473100359452, 20, 9, 0, true, 18, 20, false⟩], (20, 28)⟩
  | 25 => ⟨94379941, [⟨386580238336, 13, 11, 0, false, 1, 13, false⟩,
      ⟨668010651844582, 19, 14, 0, true, 13, 19, false⟩,
      ⟨10996060112668, 21, 9, 0, true, 19, 21, false⟩], (21, 29)⟩
  | 26 => ⟨240900215, [⟨1973454561280, 14, 11, 0, false, 1, 14, false⟩,
      ⟨3410129481891814, 20, 14, 0, true, 14, 20, false⟩,
      ⟨56133818631964, 22, 9, 0, true, 20, 22, false⟩], (22, 30)⟩
  | 27 => ⟨185020189, [⟨3031370776576, 15, 11, 0, false, 1, 15, false⟩,
      ⟨5238208701923302, 21, 14, 0, true, 15, 21, false⟩,
      ⟨86225657644828, 23, 9, 0, true, 21, 23, false⟩], (23, 31)⟩
  | _ => ⟨0, [], (0, 0)⟩

private def clock29RationalPrice (h : ℕ) : ℕ := 3 * 2 ^ (h - 1)

private def clock29RationalTarget (h : ℕ) : EarlySignedAffine :=
  ⟨(2 ^ (h + 3) * (clock29RationalChart h).seed - 7) / 243,
    2 ^ (h + 3) * clock29RationalModulus / 243⟩

private def clock29RationalBudget (h : ℕ) : EarlySignedAffine :=
  ⟨clock29RationalPrice h * (clock29RationalChart h).seed,
    clock29RationalPrice h * clock29RationalModulus⟩

private def clock29RationalStart (h : ℕ) : EarlySignedAffine :=
  ⟨(clock29RationalChart h).seed, clock29RationalModulus⟩

private def clock29RationalChecked (h : ℕ) : Bool :=
  earlySignedCheck (clock29RationalBudget h) (clock29RationalTarget h) 0
    (clock29RationalChart h).finish (clock29RationalStart h) (clock29RationalChart h).path

private theorem clock29Rational_checked {h : ℕ} (hlo : 1 ≤ h) (hhi : h ≤ 27) :
    clock29RationalChecked h = true := by
  interval_cases h <;> decide

private theorem clock29Rational_target_exact {h : ℕ} (hlo : 1 ≤ h) (hhi : h ≤ 27) :
    243 * (clock29RationalTarget h).seed + 7 = 2 ^ (h + 3) * (clock29RationalStart h).seed ∧
    243 * (clock29RationalTarget h).stride = 2 ^ (h + 3) * clock29RationalModulus := by
  interval_cases h <;> decide

private theorem clock29Rational_seed {D u v t h : ℕ} (hD : 17 ≤ D + 1) (hlo : 1 ≤ h) (hhi : h ≤ 27)
    (hu : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : 3 * v + 1 = 2 ^ (h + 1) * t) (ht : Odd t) :
    t % clock29RationalModulus = (clock29RationalChart h).seed := by
  have heq : 3 ^ (D + 1) * u + 2 ^ 29 = 2 ^ (h + 30) * t + 3 := calc
    _ = 3 * (3 ^ D * u) + 2 ^ 29 := by rw [pow_succ]; ring
    _ = 2 ^ 29 * (3 * v + 1) + 3 := by rw [hu]; ring
    _ = _ := by rw [hv, ← mul_assoc, ← pow_add, show 29 + (h + 1) = h + 30 by omega]
  have hz : (3 ^ (D + 1) * u) % 129140163 = 0 :=
    Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _))
  have hm := congrArg (fun x : ℕ => x % 129140163) heq
  change (3 ^ (D + 1) * u + 2 ^ 29) % 129140163 = (2 ^ (h + 30) * t + 3) % 129140163 at hm
  rw [Nat.add_mod (3 ^ (D + 1) * u), hz, zero_add, Nat.mod_mod] at hm
  have hknown : (2 ^ (h + 30) * (clock29RationalChart h).seed + 3) % 129140163 =
      2 ^ 29 % 129140163 := by interval_cases h <;> decide
  have hm' : Nat.ModEq 129140163 (2 ^ (h + 30) * t + 3)
      (2 ^ (h + 30) * (clock29RationalChart h).seed + 3) := hm.symm.trans hknown.symm
  have hternary := (Nat.ModEq.add_right_cancel' 3 hm').cancel_left_of_coprime
    ((by decide : Nat.Coprime 129140163 2).pow_right _)
  have hodd : Odd (clock29RationalChart h).seed := by interval_cases h <;> decide
  have hparity : Nat.ModEq 2 t (clock29RationalChart h).seed :=
    (Nat.odd_iff.mp ht).trans (Nat.odd_iff.mp hodd).symm
  have hres := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 129140163)).mp
    ⟨hparity, hternary⟩
  change t % clock29RationalModulus = (clock29RationalChart h).seed % clock29RationalModulus at hres
  have hlt : (clock29RationalChart h).seed < clock29RationalModulus := by interval_cases h <;> decide
  rwa [Nat.mod_eq_of_lt hlt] at hres

/-- The exact rational comparison uses the forced ternary progression
and an explicit strict allowance at the original target. -/
theorem triplingClock29_rationalChartPath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b h t F : ℕ} (hlo : 1 ≤ h) (hhi : h ≤ 27)
    (hres : t % clock29RationalModulus = (clock29RationalChart h).seed)
    (hF : 243 * F + 7 = 2 ^ (h + 3) * t)
    (hbudget : clock29RationalPrice h * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P F := by
  let j := t / clock29RationalModulus
  have ht : t = (clock29RationalStart h).value j := by
    change t = (clock29RationalChart h).seed + clock29RationalModulus * (t / clock29RationalModulus)
    rw [← hres, Nat.mod_add_div]
  have hprice : (clock29RationalBudget h).value j ≤ b := by
    rw [ht] at hbudget
    simpa only [clock29RationalBudget, clock29RationalStart, EarlySignedAffine.value,
      Nat.mul_add, Nat.mul_assoc] using hbudget
  obtain ⟨hs, hv⟩ := clock29Rational_target_exact hlo hhi
  have he : F = (clock29RationalTarget h).value j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 243 by decide)
    apply Nat.add_right_cancel (m := 7)
    calc
      243 * F + 7 = 2 ^ (h + 3) * t := hF
      _ = 2 ^ (h + 3) * (clock29RationalStart h).seed +
          (2 ^ (h + 3) * clock29RationalModulus) * j := by
        rw [ht]
        simp only [EarlySignedAffine.value, clock29RationalStart, Nat.mul_add, Nat.mul_assoc]
      _ = 243 * (clock29RationalTarget h).value j + 7 := by
        rw [← hs, ← hv, EarlySignedAffine.value, Nat.mul_add, ← Nat.mul_assoc]
        omega
  rw [ht, he]
  have hc := clock29Rational_checked hlo hhi
  change earlySignedCheck (clock29RationalBudget h) (clock29RationalTarget h) 0
    (clock29RationalChart h).finish (clock29RationalStart h) (clock29RationalChart h).path = true at hc
  exact earlySignedCheck_sound hp hW hc j hprice hbelow

private theorem clock29RationalEntryChecked :
    earlySignedCheck ⟨63685825, 86093442⟩ ⟨3144979, 4251528⟩ 0 (13, 1)
      ⟨17670556, 23887872⟩ [⟨17670556, 15, 0, 0, false, 0, 0, false⟩] = true := by decide

private theorem clock29Rational_iterateLabel {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock29Rational_price_of_shape {b v h t : ℕ}
    (hh : 1 ≤ h) (hbig : 3 ≤ v) (hprice : 5 * v ≤ 2 * b)
    (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t) : clock29RationalPrice h * t ≤ b := by
  let x := 2 ^ (h - 1) * t
  have heq : 3 * v + 1 = 4 * x := by
    rw [hsecondary, show h + 1 = 2 + (h - 1) by omega, pow_add, mul_assoc]
    rfl
  rw [clock29RationalPrice, mul_assoc]
  change 3 * x ≤ b
  omega

set_option maxHeartbeats 12000000 in
theorem triplingAgreement_of_clockTwentyNineRational {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hu : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hsecondary : 3 * v + 1 = 2 ^ (h + 1) * t)
    (hlo : 1 ≤ h) (hhi : h ≤ 27) (ht : Odd t) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let b := 2 ^ d * u
  have hres : v % 86093442 = 63685825 :=
    triplingUpperCofactorResidue (m := 16) (r := 63685825) (by omega) (by decide) hu hv (by decide)
  have hprice : 5 * v ≤ 2 * b :=
    triplingUpperCofactor_budget_of_topProfile (A := 5) (B := 2) hmax hD hu (by decide)
  have hbig : 63685825 ≤ v := by rw [← hres]; exact Nat.mod_le _ _
  have hraw := clock29Rational_price_of_shape hlo ((by decide : 3 ≤ 63685825).trans hbig)
    hprice hsecondary
  have hphase : 17 ≤ D + 1 := by rcases hD with hd' | hd' <;> omega
  let j := v / 86093442
  let F := 3144979 + 4251528 * j
  have hvj : v = 63685825 + 86093442 * j := by
    rw [← hres]
    exact (Nat.mod_add_div v 86093442).symm
  have hentry : (104444 + 2 ^ 14 * v) / 3 ^ 10 = 17670556 + 23887872 * j := by
    rw [hvj]; norm_num; omega
  have hF : 243 * F + 7 = 2 ^ (h + 3) * t := calc
    _ = 4 * (3 * v + 1) := by rw [hvj]; dsimp [F]; omega
    _ = _ := by rw [hsecondary, ← mul_assoc, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add,
        show 2 + (h + 1) = h + 3 by omega]
  have hfit : (⟨63685825, 86093442⟩ : EarlySignedAffine).value j ≤ b := by
    change 63685825 + 86093442 * j ≤ b
    rw [← hvj]; omega
  have hattach := earlySignedCheck_sound hp hW clock29RationalEntryChecked j hfit hbelow
  change P (17670556 + 23887872 * j) ↔ P F at hattach
  have hpath := triplingClock29_rationalChartPath hp hW hlo hhi
    (clock29Rational_seed hphase hlo hhi hu hsecondary ht) hF hraw hbelow
  have hstep : shortcutStep v = 2 ^ h * t := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hsecondary, pow_succ,
      show 2 ^ h * 2 * t = 2 * (2 ^ h * t) by ring]
    omega
  have hlabel : P v ↔ P t := by
    have hfirst := hp v
    rw [hstep] at hfirst
    have hlast := clock29Rational_iterateLabel hp h (2 ^ h * t)
    rw [shortcutFork_halvings] at hlast
    exact hfirst.trans hlast
  rw [← hentry] at hattach
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hmax hD (by decide) hu hadm
    (hattach.trans (hpath.symm.trans hlabel.symm)) hbelow

def TriplingClockTwentyNineRationalCovered (b : ℕ) : Prop :=
  b % 9 = 1 ∧ ∃ d D u v h t : ℕ, b = 2 ^ d * u ∧ 19 ≤ d ∧ D ≤ 42 ∧
    (D = d + 2 ∨ D = d + 3) ∧ 3 ^ D * u = 1 + 2 ^ 29 * v ∧ Odd v ∧
    3 * v + 1 = 2 ^ (h + 1) * t ∧ 1 ≤ h ∧ h ≤ 27 ∧ Odd t

theorem triplingAgreement_of_clockTwentyNineRationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwentyNineRationalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨ha, d, D, u, v, h, t, rfl, hd, hmax, hD, hu, hv, hs, hlo, hhi, ht⟩ := h
  exact triplingAgreement_of_clockTwentyNineRational hp hW hd hmax hD hu hv hs hlo hhi ht ha hbelow

#print axioms triplingClock29_rationalChartPath
#print axioms triplingAgreement_of_clockTwentyNineRational
#print axioms triplingAgreement_of_clockTwentyNineRationalCovered

end CollatzConjecture
