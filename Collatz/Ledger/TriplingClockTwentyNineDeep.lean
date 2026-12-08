import Collatz.Ledger.TriplingClockThirtyFiveDeep

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private theorem clock29Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (he : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock29Avoid {n m r g : ℕ} (h : g ∣ m) (hne : n % g ≠ r % g) :
    n % m ≠ r := by
  intro he
  exact hne ((Nat.mod_mod_of_dvd n h).symm.trans (congrArg (· % g) he))

private theorem clock29PowThreeEight (n : ℕ) : (3 : ℕ) ^ n % 8 = 1 ∨ (3 : ℕ) ^ n % 8 = 3 := by
  induction n with
  | zero => exact Or.inl (by decide)
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

private theorem clock29MinusEight {e t : ℕ} (ht : Odd t) (hguard : e = 3 → t % 8 ≠ 7) :
    (2 ^ e * t) % 1099511627776 ≠ 1099511627768 := by
  by_cases he : e = 3
  · apply clock29Avoid (by decide : 64 ∣ 1099511627776)
    intro hr
    rw [he, show (2 : ℕ) ^ 3 = 8 by decide, show (64 : ℕ) = 8 * 8 by decide,
      Nat.mul_mod_mul_left, show (1099511627768 : ℕ) % (8 * 8) = 8 * 7 by decide] at hr
    exact hguard he (Nat.eq_of_mul_eq_mul_left (by decide) hr)
  · by_cases hfour : 4 ≤ e
    · have h16 : 16 ∣ 2 ^ e * t := (pow_dvd_pow 2 hfour).trans (dvd_mul_right _ _)
      exact clock29Avoid (by decide : 16 ∣ 1099511627776) (by rw [Nat.mod_eq_zero_of_dvd h16]; decide)
    · intro hr
      have hmod := Nat.mod_mod_of_dvd (2 ^ e * t) (by decide : 8 ∣ 1099511627776)
      rw [hr, show (1099511627768 : ℕ) % 8 = 0 by decide] at hmod
      exact adaptive_not_dvd_of_short (show e < 3 by omega) ht (Nat.dvd_iff_mod_eq_zero.mpr hmod.symm)

private theorem clock29EvenUnit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h2 : c % 2 = 0) (h0 : c % 1099511627776 ≠ 0)
    (h8 : c % 1099511627776 ≠ 1099511627768)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : W c = c := by
  have avoid {m r : ℕ} (hm : 2 ∣ m) (hr : r % 2 = 1) : c % m ≠ r :=
    clock29Avoid hm (by omega)
  have hb1 : c % 1099511627776 ≠ 1099511627775 := avoid (by decide) (by decide)
  have hb17 : c % 1099511627776 ≠ 1099511627759 := avoid (by decide) (by decide)
  have h16 : c % 16 ≠ 1 := avoid (by decide) (by decide)
  have h13 : c % 8192 ≠ 2031 := avoid (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := avoid (by decide) (by decide)
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h0, h8, hb1, hb17, h16, h13, h1, h17, ite_false, one_mul]
  exact (hW.2.2 c he (Or.inl (by omega)) h18).antisymm ((extendedTriplingWeight_ge c).trans (hW.1 c))

private theorem clock29FundedEvenBase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hc : 1 < c) (h2 : c % 2 = 0) (hc9 : c % 9 = 1)
    (h0 : c % 1099511627776 ≠ 0) (h8 : c % 1099511627776 ≠ 1099511627768)
    (hraw : 512 * c ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P c ↔ P (9 * c - 1) := by
  by_cases h1 : c % 4782969 = 1
  · exact triplingTernaryOneReturn_of_parentBudget hp hW hc h1 (by omega) hbelow
  by_cases h17 : c % 4782969 = 4782952
  · exact triplingTernaryMinusSeventeenEvenReturn_of_parentBudget hp hW h2 h17 hraw hbelow
  exact hbelow c (by omega) hc9 ((clock29EvenUnit hW h2 h0 h8 h1 h17).trans_lt
    ((show c < b by omega).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))))

/-- A twelve-bit drop can fund either ternary branch at positive remaining
depth. The upper shape rules out the narrow depth-three binary charge. -/
theorem triplingAgreement_of_twelveBitScaledClockReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v g k E A : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hg : 3 ≤ g) (hk : k ≤ 12) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (htwo : TriplingScaledClockReplay 12 g k E A (1 - 3 ^ 12))
    (hthree : TriplingScaledClockReplay 13 g k E A (1 - 3 ^ 13))
    (hconnect : P ((A + 3 ^ E * v) / 3 ^ k) ↔ P v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let e := d - 12
  let C := 2 ^ e * u
  let b := 2 ^ d * u
  have he : e + 12 = d := by dsimp only [e]; omega
  have he40 : e < 40 := by dsimp only [e]; omega
  have he1 : 1 ≤ e := by dsimp only [e]; omega
  have hB : 2 ^ 12 * C = b := by
    dsimp only [C, b]
    rw [← mul_assoc, ← pow_add, Nat.add_comm 12 e, he]
  have hgm : (2 ^ g * v) % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hg).trans (dvd_mul_right _ _))
  have huprod : ((3 : ℕ) ^ D * u) % 8 = 1 := by rw [hshape, Nat.add_mod, hgm]
  have hu8 : u % 8 ≠ 7 := by
    intro hu7
    rw [Nat.mul_mod, hu7] at huprod
    rcases clock29PowThreeEight D with h | h <;> rw [h] at huprod <;> norm_num at huprod
  have hodd : Odd u := by
    have ht : ((3 : ℕ) ^ D * u) % 2 = 1 := by
      rw [← Nat.mod_mod_of_dvd ((3 : ℕ) ^ D * u) (by decide : 2 ∣ 8), huprod]
    have h3 : ((3 : ℕ) ^ D) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
    rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod] at ht
    exact Nat.odd_iff.mpr ht
  have hCpos : 0 < C := Nat.mul_pos (by positivity) hodd.pos
  have hd2 : 2 ∣ C := (pow_dvd_pow 2 he1).trans (dvd_mul_right _ _)
  have hCbig : 1 < C := Nat.le_of_dvd hCpos hd2
  have hC2 : C % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
  have hC9 : C % 9 = 1 := by
    have hm := (show Nat.ModEq 9 (2 ^ 12) 1 by decide).mul_right C
    rw [hB, one_mul] at hm
    change b % 9 = C % 9 at hm
    exact hm.symm.trans hadm
  have hraw : 512 * C ≤ b := by rw [← hB]; exact Nat.mul_le_mul_right C (by decide)
  have h0 : C % 1099511627776 ≠ 0 := by
    intro hz
    exact adaptive_not_dvd_of_short he40 hodd (Nat.dvd_iff_mod_eq_zero.mpr hz)
  have h8 : C % 1099511627776 ≠ 1099511627768 := clock29MinusEight hodd (fun _ => hu8)
  have hbase := clock29FundedEvenBase hp hW hCbig hC2 hC9 h0 h8 hraw hbelow
  have hnorm := (triplingCofactor_normalized hp (d := e) rfl hodd.pos).mp hbase
  have hland : 3 ^ k * shortcutStep^[g] (3 ^ (e + 2) * u - 1) = A + 3 ^ E * v := by
    rcases hphase with h | h
    · exact triplingDepthDrop_scaledLanding (m := 12) (e := e) hk (by omega) hshape htwo.1 htwo.2
    · exact triplingDepthDrop_scaledLanding (m := 13) (e := e) (by omega) (by omega) hshape hthree.1 hthree.2
  have hentry : shortcutStep^[g] (3 ^ (e + 2) * u - 1) = (A + 3 ^ E * v) / 3 ^ k := by
    rw [← hland, Nat.mul_div_cancel_left _ (by positivity : 0 < (3 : ℕ) ^ k)]
  exact (clock29Label hp (shortcutFork_halvings d u)).trans (hnorm.trans ((clock29Label hp hentry).trans
    (hconnect.trans (triplingUpperHalving_upperLabel hp hodd.pos (by omega) hphase hshape).symm)))

/-- The odd gap pair reaches an ordinary comparison at twice the helper.
Its normalized upper phase is a free neighbor of the helper's phase. -/
theorem triplingGapTwo_of_halvedBasePhase {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {v h t : ℕ} (hv : Odd v) (hh : 1 ≤ h) (ht : 0 < t)
    (hshape : 3 * v + 1 = 2 ^ (h + 1) * t) (hphase : (3 ^ (h + 1) * t) % 4 = 3)
    (hpaid : P (2 ^ (h - 1) * t) ↔ P (9 * (2 ^ (h - 1) * t) - 1)) : P v ↔ P (9 * v + 2) := by
  let S := 2 ^ h * t
  have hS : 3 * v + 1 = 2 * S := by rw [hshape, pow_succ]; dsimp only [S]; ring
  have hL : shortcutStep v = S := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    omega
  have hv2 := Nat.odd_iff.mp hv
  have hRodd : Odd (9 * v + 2) := Nat.odd_iff.mpr (by omega)
  have hR : shortcutStep (9 * v + 2) = 9 * S - 1 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hRodd)]
    omega
  have hc := (triplingCofactor_normalized hp (d := h - 1) rfl ht).mp hpaid
  rw [show h - 1 + 2 = h + 1 by omega] at hc
  have hf := adaptive_free_phase hp hphase
  rw [show 3 * (3 ^ (h + 1) * t) = 3 ^ (h + 2) * t by rw [pow_succ]; ring] at hf
  have hs := (triplingCofactor_normalized hp (d := h) rfl ht).mpr (hc.trans hf)
  have hl := hp v
  have hr := hp (9 * v + 2)
  rw [hL] at hl
  rw [hR] at hr
  exact hl.trans (hs.trans hr.symm)

private theorem clock29GapUnit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {v h t : ℕ} (hv : v % 81 = 61) (hh : 2 ≤ h) (hm : h ≤ 40) (ht : Odd t)
    (hshape : 3 * v + 1 = 2 ^ (h + 1) * t) (hphase : (3 ^ (h + 1) * t) % 4 = 3) :
    W (2 ^ (h - 1) * t) = 2 ^ (h - 1) * t := by
  let C := 2 ^ (h - 1) * t
  have hC : 4 * C = 3 * v + 1 := by
    dsimp only [C]
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← mul_assoc, ← pow_add,
      show 2 + (h - 1) = h + 1 by omega, hshape]
  have hC81 : C % 81 = 46 := by
    have hc : Nat.ModEq 81 (4 * C) (4 * 46) := by
      change (4 * C) % 81 = 22
      rw [hC, Nat.add_mod, Nat.mul_mod, hv]
    exact hc.cancel_left_of_coprime (by decide : Nat.Coprime 81 4)
  have ht2 : C % 2 = 0 := Nat.mod_eq_zero_of_dvd
    ((pow_dvd_pow 2 (show 1 ≤ h - 1 by omega)).trans (dvd_mul_right _ _))
  have h0 : C % 1099511627776 ≠ 0 := by
    intro hz
    exact adaptive_not_dvd_of_short (show h - 1 < 40 by omega) ht (Nat.dvd_iff_mod_eq_zero.mpr hz)
  have h8 : C % 1099511627776 ≠ 1099511627768 := by
    apply clock29MinusEight ht
    intro he ht8
    have hfour : h = 4 := by omega
    have ht4 : t % 4 = 1 := by
      rw [hfour, Nat.mul_mod, show (3 : ℕ) ^ (4 + 1) % 4 = 3 by decide] at hphase
      omega
    have hmod := Nat.mod_mod_of_dvd t (by decide : 4 ∣ 8)
    rw [ht4, ht8] at hmod
    norm_num at hmod
  exact clock29EvenUnit hW ht2 h0 h8
    (clock29Avoid (by decide : 81 ∣ 4782969) (by rw [hC81]; decide))
    (clock29Avoid (by decide : 81 ∣ 4782969) (by rw [hC81]; decide))

/-- The exact follow-up comparison can be priced independently of the
twelve-bit drop, including favorable cases in which its price is not a unit. -/
theorem triplingAgreement_of_clockTwentyNineDeepPriced {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hh : 1 ≤ h) (ht : 0 < t) (hgap : 3 * v + 1 = 2 ^ (h + 1) * t)
    (hphase : (3 ^ (h + 1) * t) % 4 = 3) (hprice : W (2 ^ (h - 1) * t) < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let C := 2 ^ (h - 1) * t
  have hC : 4 * C = 3 * v + 1 := by
    dsimp only [C]
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← mul_assoc, ← pow_add,
      show 2 + (h - 1) = h + 1 by omega, hgap]
  have hv9 : v % 9 = 7 :=
    (triplingUpperCofactorResidue (m := 2) (r := 7) (by omega) (by decide) hshape hv
      (by decide)).of_dvd (by decide : 9 ∣ 2 * 3 ^ 2)
  have hc9 : C % 9 = 1 := by
    have hc : Nat.ModEq 9 (4 * C) (4 * 1) := by
      change (4 * C) % 9 = 4
      rw [hC, Nat.add_mod, Nat.mul_mod, hv9]
    exact hc.cancel_left_of_coprime (by decide : Nat.Coprime 9 4)
  have hpaid := hbelow C (by dsimp only [C]; positivity) hc9 hprice
  have hgapPaid := triplingGapTwo_of_halvedBasePhase hp hv hh ht hgap hphase hpaid
  apply triplingAgreement_of_twelveBitScaledClockReturn hp hW hd hmax hD
    (by decide) (k := 0) (E := 2) (A := 2) (by decide) hshape (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, Nat.div_one, show (3 : ℕ) ^ 2 = 9 by decide, Nat.add_comm 2] using hgapPaid.symm

/-- Every odd cofactor in a favorable secondary phase with depth two
through forty has a unit-priced helper strictly below the raw base. -/
theorem triplingAgreement_of_clockTwentyNineDeepReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hh : 2 ≤ h) (hm : h ≤ 40) (ht : Odd t) (hgap : 3 * v + 1 = 2 ^ (h + 1) * t)
    (hphase : (3 ^ (h + 1) * t) % 4 = 3)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hv81 : v % 81 = 61 :=
    (triplingUpperCofactorResidue (m := 4) (r := 61) (by omega) (by decide) hshape hv
      (by decide)).of_dvd (by decide : 81 ∣ 2 * 3 ^ 4)
  have hunit := clock29GapUnit hW hv81 hh hm ht hgap hphase
  have hC : 4 * (2 ^ (h - 1) * t) = 3 * v + 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← mul_assoc, ← pow_add,
      show 2 + (h - 1) = h + 1 by omega, hgap]
  have hvbig : 61 ≤ v := by rw [← hv81]; exact Nat.mod_le _ _
  have hb := triplingUpperClockCofactorPrice (by decide : 1 + 28 ≤ 29) hmax hD hshape
  have hprice : W (2 ^ (h - 1) * t) < W (2 ^ d * u) := by
    rw [hunit]
    exact (show 2 ^ (h - 1) * t < 2 ^ d * u by omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hW.1 _))
  exact triplingAgreement_of_clockTwentyNineDeepPriced hp hW hd hmax hD hshape hv hadm
    (by omega) ht.pos hgap hphase hprice hbelow

/-- Both depth references reach the common first shortcut of an odd
cofactor and its unaccelerated odd successor. -/
theorem triplingAgreement_of_clockTwentyEightDeepReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hv2 := Nat.odd_iff.mp hv
  have heven : Even (3 * v + 1) := Nat.even_iff.mpr (by omega)
  have hs : shortcutStep (3 * v + 1) = shortcutStep v := by
    rw [shortcutStep, ite_eq_left heven, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
  have hr := hp (3 * v + 1)
  rw [hs] at hr
  apply triplingAgreement_of_twelveBitScaledClockReturn hp hW hd hmax hD
    (by decide) (k := 0) (E := 1) (A := 1) (by decide) hshape (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, Nat.div_one, pow_one, Nat.add_comm 1] using hr.trans (hp v).symm

/-- The affine pair keeps its form during a common odd run. A terminal
cofactor congruent to three modulo four merges the two phases. -/
theorem triplingThreePlusTwo_of_oddRunExit {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x j t : ℕ} (ht : 0 < t)
    (hshape : x + 1 = 2 ^ j * t) (hphase : (3 ^ j * t) % 4 = 3) : P x ↔ P (3 * x + 2) := by
  have hl : x = 2 ^ j * t - 1 := by omega
  have hr : 3 * x + 2 = 2 ^ j * (3 * t) - 1 := by
    rw [← mul_left_comm 3, ← hshape]
    omega
  have hleft : P x ↔ P (3 ^ j * t - 1) := by
    rw [hl]
    exact clock29Label hp (adaptive_odd_shift j t ht)
  have hright : P (3 * x + 2) ↔ P (3 * (3 ^ j * t) - 1) := by
    rw [hr, mul_left_comm 3]
    exact clock29Label hp (adaptive_odd_shift j (3 * t) (by positivity))
  exact hleft.trans ((adaptive_free_phase hp hphase).trans hright.symm)

/-- At clock 27 a favorable cofactor phase gives a variable-length free
return after the same paid twelve-bit drop. -/
theorem triplingAgreement_of_clockTwentySevenDeepOddExit {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v j t : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (ht : 0 < t) (hcut : v + 1 = 2 ^ (j + 1) * t) (hphase : (3 ^ (j + 1) * t) % 4 = 3)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let S := (3 * v + 1) / 2
  have hv2 := Nat.odd_iff.mp hv
  have h2 : 2 * S = 3 * v + 1 := by dsimp only [S]; omega
  have hL : shortcutStep v = S := by rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
  have hRodd : Odd (3 * v + 2) := Nat.odd_iff.mpr (by omega)
  have hR : shortcutStep (3 * v + 2) = 3 * S + 2 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hRodd)]
    omega
  have hS : S + 1 = 2 ^ j * (3 * t) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = 3 * (v + 1) := by omega
      _ = _ := by rw [hcut, pow_succ]; ring
  have hphase' : (3 ^ j * (3 * t)) % 4 = 3 := by rwa [← mul_assoc, ← pow_succ]
  have hc := triplingThreePlusTwo_of_oddRunExit hp (by positivity) hS hphase'
  have hl := hp v
  have hr := hp (3 * v + 2)
  rw [hL] at hl
  rw [hR] at hr
  apply triplingAgreement_of_twelveBitScaledClockReturn hp hW hd hmax hD
    (by decide) (k := 0) (E := 1) (A := 2) (by decide) hshape (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, Nat.div_one, pow_one, Nat.add_comm 2] using (hl.trans (hc.trans hr.symm)).symm

#print axioms triplingAgreement_of_twelveBitScaledClockReturn
#print axioms triplingGapTwo_of_halvedBasePhase
#print axioms triplingAgreement_of_clockTwentyNineDeepPriced
#print axioms triplingAgreement_of_clockTwentyNineDeepReturn
#print axioms triplingAgreement_of_clockTwentyEightDeepReturn
#print axioms triplingThreePlusTwo_of_oddRunExit
#print axioms triplingAgreement_of_clockTwentySevenDeepOddExit

end CollatzConjecture
