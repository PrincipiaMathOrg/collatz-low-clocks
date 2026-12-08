import Collatz.Ledger.TriplingResonantPhaseThree
import Collatz.Ledger.TriplingG2G4OddRun
import Collatz.Ledger.TriplingPositiveTailPaid
import Collatz.Ledger.TriplingRationalSignedReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

private theorem minusEightZeroLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x z n : ℕ} (h : shortcutStep^[n] x = z) : P x ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem minusEightZeroLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {a : ℕ}
    (hdyad : a % 4096 = 4064 ∨ a % 4096 = 1354 ∨ a % 4096 = 2708 ∨ a % 4096 = 2040)
    (h1 : a % 4782969 ≠ 1) (h17 : a % 4782969 ≠ 4782952) : W a = a := by
  have hav (m r : ℕ) (hm : 4096 ∣ m)
      (hr : r % 4096 ≠ 4064 ∧ r % 4096 ≠ 1354 ∧ r % 4096 ≠ 2708 ∧ r % 4096 ≠ 2040) : a % m ≠ r := by
    intro he
    rw [← Nat.mod_mod_of_dvd a hm, he] at hdyad
    exact hdyad.elim hr.1 (fun h => h.elim hr.2.1 (fun h => h.elim hr.2.2.1 hr.2.2.2))
  have h4 : a % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 4 ∣ 4096)]
    rcases hdyad with h | h | h | h <;> rw [h] <;> decide
  have h16 : a % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 16 ∣ 4096)]
    rcases hdyad with h | h | h | h <;> rw [h] <;> decide
  have hlight : extendedTriplingWeight a = a := by
    simp only [extendedTriplingWeight, h16, h1, h17, ite_false, one_mul,
      hav 8192 2031 (by decide) (by decide),
      hav 1099511627776 1099511627775 (by decide) (by decide),
      hav 1099511627776 1099511627768 (by decide) (by decide),
      hav 1099511627776 1099511627759 (by decide) (by decide),
      hav 1099511627776 0 (by decide) (by decide)]
  exact le_antisymm (hW.2.2 a hlight (Or.inl h4) (hav 262144 194543 (by decide) (by decide)))
    ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem minusEightZeroAway {m n r x : ℕ} (hD : m ∣ n) (h : x % m ≠ r % m) : x % n ≠ r := by
  intro he
  apply h
  rw [← Nat.mod_mod_of_dvd x hD, he]

private theorem minusEightZeroCost {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {a b : ℕ}
    (hdyad : a % 4096 = 4064 ∨ a % 4096 = 1354 ∨ a % 4096 = 2708 ∨ a % 4096 = 2040)
    (h1 : a % 4782969 ≠ 1) (h17 : a % 4782969 ≠ 4782952) (hs : a < b) : W a < W b := by
  rw [minusEightZeroLight hW hdyad h1 h17]
  exact hs.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

private def minusEightOrdinaryL : TriplingRationalPhaseLanding 0 32 :=
  ⟨5, 0, 0, 1, by decide, by decide, by decide, by decide⟩

private def minusEightOrdinaryR : TriplingRationalPhaseLanding 0 289 :=
  ⟨24, 10, 16776927, 1, by decide, by decide, by decide, by decide⟩

private def minusEightRationalSmallL : TriplingRationalPhaseLanding 1 34 :=
  ⟨5, 0, 10, 2, by decide, by decide, by decide, by decide⟩

private def minusEightRationalSmallR : TriplingRationalPhaseLanding 1 309 :=
  ⟨13, 3, 8089, 3, by decide, by decide, by decide, by decide⟩

private def minusEightRationalLargeL : TriplingRationalPhaseLanding 1 68 :=
  ⟨6, 0, 20, 2, by decide, by decide, by decide, by decide⟩

private def minusEightRationalLargeR : TriplingRationalPhaseLanding 1 615 :=
  ⟨14, 3, 16179, 3, by decide, by decide, by decide, by decide⟩

private theorem minusEightZeroOrdinaryCosts {E : ℕ} (he : 2 ^ 40 ≤ E) (hd : E % 4096 = 0) (hm : E % 3 = 2) :
    let a := 48 * E - 32
    0 < a ∧ a % 9 = 1 ∧ a % 4096 = 4064 ∧ a < 96 * E - 29 := by
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem minusEightZeroRationalSmallCosts {E : ℕ} (he : 2 ^ 40 ≤ E) (hd : E % 4096 = 0)
    (hr : (48 * E - 32) % 4782969 = 4782952) :
    let a := (32 * E - 34) / 3
    3 * a + 34 = 32 * E ∧ 0 < a ∧ a % 4096 = 1354 ∧ a % 81 = 73 ∧ a < 96 * E - 29 := by
  have hE : E % 243 = 137 := by omega
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem minusEightZeroRationalLargeCosts {E : ℕ} (he : 2 ^ 40 ≤ E) (hd : E % 4096 = 0)
    (hr : (48 * E - 32) % 4782969 = 1) :
    let a := (64 * E - 68) / 3
    3 * a + 68 = 64 * E ∧ 0 < a ∧ a % 4096 = 2708 ∧ a % 81 = 73 ∧ a < 96 * E - 29 := by
  have hE : E % 243 = 107 := by omega
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem minusEightZeroWindowCost {H t : ℕ} (hH : 40 ≤ H) (ht : 0 < t) :
    1458 * 2 ^ (H - 4) * t < 96 * (2 ^ H * t) - 29 := by
  have hf : (2 : ℕ) ^ H * t = 16 * (2 ^ (H - 4) * t) := by
    change (2 : ℕ) ^ H * t = 2 ^ 4 * (2 ^ (H - 4) * t)
    rw [← mul_assoc, ← pow_add (2 : ℕ) 4 (H - 4), show 4 + (H - 4) = H by omega]
  have hh : 0 < (2 : ℕ) ^ (H - 4) * t := by positivity
  rw [hf, mul_assoc 1458]
  omega

/-- The depth-zero lower arm always reaches the common affordable phase.
Two rational substitutes handle the exact old ternary charges on the integer helper. -/
theorem triplingResonantPhaseThreeMinusEightZero_lowerPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {H t : ℕ} (hH : 40 ≤ H) (ht : 0 < t) (hm : (2 ^ H * t) % 3 = 2)
    (hbelow : TriplingAgreementBelowWith W P (96 * (2 ^ H * t) - 29)) :
    P (27 * (2 ^ H * t) - 8) ↔ P (3 ^ (H - 3) * t - 1) := by
  let E := (2 : ℕ) ^ H * t
  let b := 96 * E - 29
  let C : TriplingSignedLift := ⟨8, H, 3⟩
  have he : (2 : ℕ) ^ 40 ≤ E :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hH).trans (Nat.le_mul_of_pos_right _ ht)
  have hd : E % 4096 = 0 := Nat.mod_eq_zero_of_dvd
    ((show (4096 : ℕ) ∣ 2 ^ H from Nat.pow_dvd_pow 2 (by omega : 12 ≤ H)).trans (dvd_mul_right _ _))
  have hC : C.value t = 27 * E - 8 := by
    change 2 ^ H * 3 ^ 3 * t - 8 = 27 * (2 ^ H * t) - 8
    ring_nf
  have hland : TriplingSignedLanding C ⟨1, H - 3, 3⟩ 3 0 := by
    refine ⟨?_, ?_, rfl, ?_⟩
    · change 8 < 2 ^ H * 3 ^ 3
      have htwo : (2 : ℕ) ^ 4 ≤ 2 ^ H := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
      exact (by decide : 8 < 2 ^ 4).trans_le (htwo.trans (Nat.le_mul_of_pos_right _ (by decide)))
    · change H = 3 + (H - 3)
      omega
    · change TriplingSignedClock 8 1 3 0
      decide
  have hshift := adaptive_odd_shift (H - 3) (3 ^ 3 * t) (by positivity)
  have hPH : P (27 * E - 8) ↔ P (3 ^ H * t - 1) := by
    rw [← hC]
    refine (minusEightZeroLabel hp (triplingSignedLanding_replay hland ht)).trans ?_
    have h := minusEightZeroLabel hp hshift
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, mul_assoc,
      ← mul_assoc (3 ^ (H - 3)), ← pow_add, show H - 3 + 3 = H by omega] using h
  refine hPH.trans ?_
  let a := 48 * E - 32
  by_cases h1 : a % 4782969 = 1
  · let z := (64 * E - 68) / 3
    obtain ⟨hz, hpz, zd, zt, zs⟩ := minusEightZeroRationalLargeCosts he hd h1
    have hmod : z % 9 = 1 := by rw [← Nat.mod_mod_of_dvd z (by decide : 9 ∣ 81), zt]
    have hprice := minusEightZeroCost hW (Or.inr (Or.inr (Or.inl zd)))
      (minusEightZeroAway (by decide : 81 ∣ 4782969) (by rw [zt]; decide))
      (minusEightZeroAway (by decide : 81 ∣ 4782969) (by rw [zt]; decide)) zs
    have hz' : (3 : ℤ) ^ 1 * z + 68 = 2 ^ (H + 6) * t := by
      have hn : (3 : ℕ) ^ 1 * z + 68 = 2 ^ (H + 6) * t := by
        rw [show (3 : ℕ) ^ 1 = 3 by decide, hz, pow_add]
        dsimp [E]
        ring
      exact_mod_cast hn
    have h := triplingAgreement_of_rationalPhaseBridge hp minusEightRationalLargeL minusEightRationalLargeR
      (h := H + 6) (by change 6 ≤ H + 6; omega) (by change 14 ≤ H + 6; omega) ht hz'
      hpz hmod hprice hbelow
    change (P (3 ^ (H + 6 - 6 + 0) * t - 1) ↔ P (3 ^ (H + 6 - 14 + 3 + 2) * t - 1)) at h
    rwa [show H + 6 - 6 + 0 = H by omega, show H + 6 - 14 + 3 + 2 = H - 3 by omega] at h
  · by_cases h17 : a % 4782969 = 4782952
    · let z := (32 * E - 34) / 3
      obtain ⟨hz, hpz, zd, zt, zs⟩ := minusEightZeroRationalSmallCosts he hd h17
      have hmod : z % 9 = 1 := by rw [← Nat.mod_mod_of_dvd z (by decide : 9 ∣ 81), zt]
      have hprice := minusEightZeroCost hW (Or.inr (Or.inl zd))
        (minusEightZeroAway (by decide : 81 ∣ 4782969) (by rw [zt]; decide))
        (minusEightZeroAway (by decide : 81 ∣ 4782969) (by rw [zt]; decide)) zs
      have hz' : (3 : ℤ) ^ 1 * z + 34 = 2 ^ (H + 5) * t := by
        have hn : (3 : ℕ) ^ 1 * z + 34 = 2 ^ (H + 5) * t := by
          rw [show (3 : ℕ) ^ 1 = 3 by decide, hz, pow_add]
          dsimp [E]
          ring
        exact_mod_cast hn
      have h := triplingAgreement_of_rationalPhaseBridge hp minusEightRationalSmallL minusEightRationalSmallR
        (h := H + 5) (by change 5 ≤ H + 5; omega) (by change 13 ≤ H + 5; omega) ht hz'
        hpz hmod hprice hbelow
      change (P (3 ^ (H + 5 - 5 + 0) * t - 1) ↔ P (3 ^ (H + 5 - 13 + 3 + 2) * t - 1)) at h
      rwa [show H + 5 - 5 + 0 = H by omega, show H + 5 - 13 + 3 + 2 = H - 3 by omega] at h
    · obtain ⟨hpa, hmod, hda, hs⟩ := minusEightZeroOrdinaryCosts he hd hm
      have hprice := minusEightZeroCost hW (Or.inl hda) h1 h17 hs
      have hz' : (3 : ℤ) ^ 0 * a + 32 = 2 ^ (H + 4) * (3 * t) := by
        have hn : (3 : ℕ) ^ 0 * a + 32 = 2 ^ (H + 4) * (3 * t) := by
          rw [show (3 : ℕ) ^ 0 = 1 by decide, one_mul, show a + 32 = 48 * E by dsimp [a]; omega, pow_add]
          dsimp [E]
          ring
        exact_mod_cast hn
      have h := triplingAgreement_of_rationalPhaseBridge hp minusEightOrdinaryL minusEightOrdinaryR
        (h := H + 4) (by change 5 ≤ H + 4; omega) (by change 24 ≤ H + 4; omega)
        (by positivity : 0 < 3 * t) hz' hpa hmod hprice hbelow
      change (P (3 ^ (H + 4 - 5 + 0) * (3 * t) - 1) ↔
        P (3 ^ (H + 4 - 24 + 10 + 2) * (3 * t) - 1)) at h
      have hL : 3 ^ (H + 4 - 5 + 0) * (3 * t) = 3 ^ H * t := by
        rw [← mul_assoc, ← pow_succ, show H + 4 - 5 + 0 + 1 = H by omega]
      have hU : 3 ^ (H + 4 - 24 + 10 + 2) * (3 * t) = 3 ^ (H - 7) * t := by
        rw [← mul_assoc, ← pow_succ, show H + 4 - 24 + 10 + 2 + 1 = H - 7 by omega]
      rw [hL, hU] at h
      exact h.trans (triplingNegativePhase_lightWindow hp hW (by omega) ht
        (Or.inr ⟨by omega, by simpa [b, E, show H - 3 - 1 = H - 4 by omega] using minusEightZeroWindowCost hH ht⟩) hbelow)

private theorem minusEightZeroUpperShape {m A H p t a : ℕ}
    (ha : 0 < a) (hf : 3 ^ m * a + A = 2 ^ H * (3 ^ p * t)) :
    3 ^ m * (9 * a - 1) + (9 * A + 3 ^ m) = 2 ^ H * (3 ^ (p + 2) * t) := by
  calc
    _ = 3 ^ m * ((9 * a - 1) + 1) + 9 * A := by ring
    _ = 9 * (3 ^ m * a + A) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 9 * a)]; ring
    _ = _ := by rw [hf, pow_add]; ring

private theorem minusEightZeroHighCosts {E q : ℕ} (he : 2 ^ 40 ≤ E) (hm : E % 8 = 0)
    (hQ : 64 * E - 20 = 3 ^ 9 * q) :
    let a := 512 * (27 * q) - 8
    0 < a ∧ 3 ^ 6 * a + 16072 = 2 ^ 15 * E ∧ a % 4096 = 2040 ∧ a % 27 = 19 ∧ a < 96 * E - 29 := by
  have hq : 0 < q := by omega
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem minusEightZeroInitial {E : ℕ} (he : 2 ≤ E) :
    2 ^ 0 * (3 + 32 * (3 * E - 1)) = 96 * E - 29 ∧ 1 + 9 * (3 * E - 1) = 27 * E - 8 := by
  exact ⟨by omega, by omega⟩

/-- The high-ternary depth-zero sector uses a fixed rational attachment to
the minus-five basin followed by its light mixer. -/
theorem triplingAgreement_of_resonantPhaseThreeMinusEightZeroHigh {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {H t : ℕ} (hH : 40 ≤ H) (ht : 0 < t) (hm : (2 ^ H * t) % 3 = 2)
    (hhigh : 3 ^ 9 ∣ 64 * (2 ^ H * t) - 20)
    (hbelow : TriplingAgreementBelowWith W P (96 * (2 ^ H * t) - 29)) :
    P (96 * (2 ^ H * t) - 29) ↔ P (9 * (96 * (2 ^ H * t) - 29) - 1) := by
  let E := (2 : ℕ) ^ H * t
  let b := 96 * E - 29
  let s := 3 * E - 1
  let c := 27 * E - 8
  let C : TriplingSignedLift := ⟨8, H, 3⟩
  obtain ⟨q, hQ⟩ := hhigh
  let a := 512 * (27 * q) - 8
  have he : (2 : ℕ) ^ 40 ≤ E :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hH).trans (Nat.le_mul_of_pos_right _ ht)
  have hd : E % 8 = 0 := Nat.mod_eq_zero_of_dvd
    ((show (8 : ℕ) ∣ 2 ^ H from Nat.pow_dvd_pow 2 (by omega : 3 ≤ H)).trans (dvd_mul_right _ _))
  obtain ⟨hpA, hA, hdA, htA, hAs⟩ := minusEightZeroHighCosts he hd hQ
  have hmod : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 27), htA]
  have hprice := minusEightZeroCost hW (Or.inr (Or.inr (Or.inr hdA)))
    (minusEightZeroAway (by decide : 27 ∣ 4782969) (by rw [htA]; decide))
    (minusEightZeroAway (by decide : 27 ∣ 4782969) (by rw [htA]; decide)) hAs
  have hA' : 3 ^ 6 * a + 16072 = 2 ^ (H + 15) * (3 ^ 0 * t) := by
    rw [hA, pow_add (2 : ℕ) H 15]
    dsimp [E]
    ring
  have hQA' := minusEightZeroUpperShape hpA hA'
  have haForm : (3 : ℤ) ^ 6 * a + 16072 = 2 ^ (25 + (H - 10)) * (t : ℤ) := by
    rw [show 25 + (H - 10) = H + 15 by omega]
    have hn : (3 : ℕ) ^ 6 * a + 16072 = 2 ^ (H + 15) * t := by simpa using hA'
    exact_mod_cast hn
  have haUpperForm : (3 : ℤ) ^ 6 * ((9 * a - 1 : ℕ) : ℤ) + 145377 =
      2 ^ (21 + (H - 6)) * ((9 * t : ℕ) : ℤ) := by
    rw [show 21 + (H - 6) = H + 15 by omega]
    have hn : (3 : ℕ) ^ 6 * (9 * a - 1) + 145377 = 2 ^ (H + 15) * (9 * t) := by
      simpa using hQA'
    exact_mod_cast hn
  have haL := shortcutRational_lift_to_signedBasin (M := 6) (k := 25) (e := 10) .minusSeventeen
    haForm (by decide) (by decide)
  have haU₀ := shortcutRational_lift_to_signedBasin (M := 6) (k := 21) (e := 4) .minusFive
    haUpperForm (by decide) (by decide)
  have haU : shortcutStep^[21] (9 * a - 1) = (TriplingSignedLift.mk 5 (H - 6) 6).value t := by
    rw [haU₀]
    simp only [TriplingSignedLift.value, TriplingSignedLift.stride, TriplingSignedBasin.offset]
    ring_nf
  have hC : C.value t = c := by
    change 2 ^ H * 3 ^ 3 * t - 8 = 27 * E - 8
    dsimp [E]
    ring_nf
  have hLand : TriplingSignedLanding C.upper ⟨17, H - 10, 10⟩ 10 5 := by
    refine ⟨?_, ?_, rfl, ?_⟩
    · change 73 < 2 ^ H * 3 ^ 5
      have h2 : (2 : ℕ) ^ 7 ≤ 2 ^ H := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
      exact (by decide : 73 < 2 ^ 7).trans_le (h2.trans (Nat.le_mul_of_pos_right _ (by decide)))
    · change H = 10 + (H - 10)
      omega
    · change TriplingSignedClock 73 17 10 5
      decide
  have hCUpper := triplingSignedLanding_replay hLand ht
  rw [C.upper_value, hC] at hCUpper
  have hUpper := (minusEightZeroLabel hp hCUpper).trans (minusEightZeroLabel hp haL).symm
  have hCycle : TriplingSignedLanding ⟨5, H - 6, 6⟩ ⟨5, H - 9, 8⟩ 3 2 := by
    refine ⟨?_, ?_, rfl, ?_⟩
    · change 5 < 2 ^ (H - 6) * 3 ^ 6
      have h2 : (2 : ℕ) ^ 3 ≤ 2 ^ (H - 6) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
      exact (by decide : 5 < 2 ^ 3).trans_le (h2.trans (Nat.le_mul_of_pos_right _ (by decide)))
    · change H - 6 = 3 + (H - 9)
      omega
    · change TriplingSignedClock 5 5 3 2
      decide
  have hAdj := (minusEightZeroLabel hp haU).trans
    (minusEightZeroLabel hp (triplingSignedLanding_replay hCycle ht))
  have hfour : E = 4 * (2 ^ (H - 2) * t) := by
    change (2 : ℕ) ^ H * t = 2 ^ 2 * (2 ^ (H - 2) * t)
    rw [← mul_assoc, ← pow_add (2 : ℕ) 2 (H - 2), show 2 + (H - 2) = H by omega]
  have hmixPrice : 2 ^ (H - 2) * 3 ^ 5 * t < b := by
    have hs : (2 : ℕ) ^ (H - 2) * 3 ^ 5 * t = 243 * (2 ^ (H - 2) * t) := by ring
    rw [hs]
    dsimp only [b]
    omega
  have hmixer := triplingOddRunMixer_link hp hW triplingOddRunMixerFive (b := b) (h := H - 2) (p := 5)
    (by omega) (by decide) ht (by change 7 ≤ H - 2; omega) (by change 11 ≤ H - 2; omega)
    hmixPrice hbelow
  change (P ((TriplingSignedLift.mk 5 (H - 2 - 7) 8).value t) ↔ P (3 ^ (H - 2 - 11 + 9) * t - 1)) at hmixer
  rw [show H - 2 - 7 = H - 9 by omega, show H - 2 - 11 + 9 = H - 4 by omega] at hmixer
  have hwin := triplingNegativePhase_lightWindow hp hW (b := b) (i := H - 4) (j := H - 3)
    (by omega) ht (Or.inr ⟨by omega,
      by simpa [b, E, show H - 3 - 1 = H - 4 by omega] using minusEightZeroWindowCost hH ht⟩) hbelow
  have hlo := triplingResonantPhaseThreeMinusEightZero_lowerPhase hp hW hH ht hm hbelow
  obtain ⟨hb', hc'⟩ := minusEightZeroInitial ((by decide : 2 ≤ 2 ^ 40).trans he)
  obtain ⟨hL, hR⟩ := triplingResonantPhaseThree_labels hp (d := 0) (Or.inl rfl) s
  rw [hb', hc'] at hL hR
  exact hL.trans (hlo.trans ((hR.trans (hUpper.trans ((hbelow a hpA hmod hprice).trans
    (hAdj.trans (hmixer.trans hwin))))).symm))

/-- A full dyadic center at depth zero with the high-ternary upper exit. -/
def TriplingResonantPhaseThreeMinusEightZeroHighCovered (b : ℕ) : Prop :=
  ∃ E : ℕ, E % 3 = 2 ∧ 2 ^ 40 ∣ E ∧ 3 ^ 9 ∣ (64 * E - 20) ∧ b = 96 * E - 29

theorem triplingAgreement_of_resonantPhaseThreeMinusEightZeroHighCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hc : TriplingResonantPhaseThreeMinusEightZeroHighCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨E, he, hd, hh, rfl⟩ := hc
  have hpE : 0 < E := Nat.pos_of_ne_zero (by
    intro h
    subst E
    contradiction)
  obtain ⟨H, t, rfl, ht⟩ := adaptive_exists_odd_part E hpE
  have hH : 40 ≤ H := by
    by_contra! h
    exact (adaptive_not_dvd_of_short h ht) hd
  exact triplingAgreement_of_resonantPhaseThreeMinusEightZeroHigh hp hW hH ht.pos he hh hbelow

#print axioms triplingResonantPhaseThreeMinusEightZero_lowerPhase
#print axioms triplingAgreement_of_resonantPhaseThreeMinusEightZeroHighCovered

end CollatzConjecture
