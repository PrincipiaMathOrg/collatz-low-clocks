import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow
import Collatz.Ledger.TriplingClockTwentyNineAffine
import Collatz.Ledger.TriplingClockTwentyFiveCenterOne

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private def clock25CenterGapSeed (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 1826408
  | 1 => 6609377
  | 2 => 11392346
  | 3 => 3420731
  | 4 => 8203700
  | 5 => 232085
  | 6 => 5015054
  | _ => 9798023

private def clock25CenterGapStart (i : Fin 8) : EarlySignedAffine :=
  ⟨clock25CenterGapSeed i, 12754584⟩

private def clock25CenterGapTarget (i : Fin 8) : EarlySignedAffine :=
  ⟨9 * clock25CenterGapSeed i + 2, 9 * 12754584⟩

private def clock25CenterGapBudget (i : Fin 8) : EarlySignedAffine :=
  ⟨200 * clock25CenterGapSeed i, 200 * 12754584⟩

private def clock25CenterGapFinish (i : Fin 8) : ℕ × ℕ :=
  match i.val with
  | 4 => (7, 0)
  | 5 => (6, 0)
  | 7 => (12, 3)
  | _ => (10, 0)

private def clock25CenterGapRows (i : Fin 8) : List TriplingFundedAffineStep :=
  match i.val with
  | 0 => [⟨⟨3848230, 26873856⟩, false, false, 0, 9⟩,
          ⟨⟨855163, 5971968⟩, false, false, 11, 12⟩]
  | 1 => [⟨⟨687700, 1327104⟩, true, false, 0, 11⟩,
          ⟨⟨128944, 248832⟩, false, false, 4, 0⟩,
          ⟨⟨1547326, 2985984⟩, false, false, 0, 2⟩,
          ⟨⟨3094651, 5971968⟩, false, false, 3, 4⟩]
  | 2 => [⟨⟨1185364, 1327104⟩, true, false, 0, 11⟩,
          ⟨⟨222256, 248832⟩, false, false, 4, 0⟩,
          ⟨⟨2667070, 2985984⟩, false, false, 0, 2⟩,
          ⟨⟨5334139, 5971968⟩, false, false, 3, 4⟩]
  | 3 => [⟨⟨7207462, 26873856⟩, false, false, 0, 9⟩,
          ⟨⟨1601659, 5971968⟩, false, false, 12, 13⟩]
  | 4 => [⟨⟨4101850, 6377292⟩, false, false, 1, 0⟩,
          ⟨⟨12963871, 20155392⟩, true, false, 0, 8⟩]
  | 5 => [⟨⟨163000, 8957952⟩, true, false, 3, 12⟩,
          ⟨⟨183376, 10077696⟩, false, false, 8, 5⟩]
  | 6 => [⟨⟨10566694, 26873856⟩, false, false, 0, 9⟩,
          ⟨⟨1174078, 2985984⟩, false, false, 12, 12⟩,
          ⟨⟨2348155, 5971968⟩, false, false, 3, 4⟩]
  | _ => [⟨⟨1672195978, 2176782336⟩, false, false, 1, 10⟩]

private theorem clock25CenterGapChecked (i : Fin 8) :
    triplingFundedAffineCheck (clock25CenterGapBudget i) (clock25CenterGapTarget i)
      (clock25CenterGapFinish i) (clock25CenterGapStart i) (clock25CenterGapRows i) = true := by
  fin_cases i <;> decide

private theorem clock25CenterGapSeedFacts : ∀ i : Fin 8,
    clock25CenterGapSeed i < 12754584 ∧ clock25CenterGapSeed i % 8 = i.val ∧
      clock25CenterGapSeed i % 1594323 = 232085 := by decide

/-- On this ternary class, the eight binary progressions exhaust the
gap-two comparison and their protected helpers all fit below `200 * z`. -/
theorem triplingAgreement_of_centerOneGapTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b z : ℕ} (hz : z % 1594323 = 232085) (hprice : 200 * z ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P z ↔ P (9 * z + 2) := by
  let i : Fin 8 := ⟨z % 8, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hs, h8, h3⟩ := clock25CenterGapSeedFacts i
  have hb : Nat.ModEq 8 z (clock25CenterGapSeed i) := h8.symm
  have ht : Nat.ModEq 1594323 z (clock25CenterGapSeed i) := hz.trans h3.symm
  have hc : Nat.ModEq 12754584 z (clock25CenterGapSeed i) :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 1594323)).mp ⟨hb, ht⟩
  have hres : z % 12754584 = clock25CenterGapSeed i := by
    change z % 12754584 = clock25CenterGapSeed i % 12754584 at hc
    rwa [Nat.mod_eq_of_lt hs] at hc
  let j := z / 12754584
  have hstart : (clock25CenterGapStart i).value j = z := by
    change clock25CenterGapSeed i + 12754584 * (z / 12754584) = z
    rw [← hres]
    exact Nat.mod_add_div z 12754584
  have hfund : (clock25CenterGapBudget i).value j ≤ b := by
    calc
      _ = 200 * (clock25CenterGapStart i).value j := by
        simp only [clock25CenterGapBudget, clock25CenterGapStart, EarlySignedAffine.value]
        ring
      _ ≤ b := by rwa [hstart]
  have htarget : (clock25CenterGapTarget i).value j = 9 * z + 2 := by
    rw [← hstart]
    simp only [clock25CenterGapTarget, clock25CenterGapStart, EarlySignedAffine.value]
    ring
  have h := triplingAgreement_of_fundedAffineCheck hp hW (clock25CenterGapChecked i) hfund hbelow
  rw [hstart, htarget] at h
  exact h

/-- The original clock-25 equation forces the gap-two ternary class on the
even exit of the center-one comparison. -/
theorem triplingCenterOneGapTwo_residue {D u v z : ℕ} (hD : 13 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hhalve : v + 1023 = 2048 * z) :
    z % 1594323 = 232085 := by
  have hp : (1594323 : ℕ) ∣ 3 ^ D * u := (pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hm : (3 ^ D * u) % 1594323 = 0 := Nat.mod_eq_zero_of_dvd hp
  have hscaled : 1 + 2 ^ 36 * z = 3 ^ D * u + 2 ^ 25 * 1023 := by
    calc
      1 + 2 ^ 36 * z = 1 + 2 ^ 25 * (2048 * z) := by ring
      _ = _ := by rw [← hhalve, mul_add, ← add_assoc, ← hshape]
  have hcoef : Nat.ModEq 1594323 (1 + 2 ^ 36 * z) (1 + 2 ^ 36 * 232085) := by
    change (1 + 2 ^ 36 * z) % 1594323 = _
    rw [hscaled, Nat.add_mod, hm, zero_add]
    decide
  have hcop : Nat.Coprime 1594323 (2 ^ 36) := by decide
  have hc := (Nat.ModEq.add_left_cancel' 1 hcoef).cancel_left_of_coprime hcop
  change z % 1594323 = 232085 % 1594323 at hc
  exact hc

/-- At exactly ten factors of two in `v - 1`, the remaining center-one
comparison is the funded gap-two return at `z = (v + 1023) / 2048`. -/
theorem triplingAgreement_of_centerOneEvenWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 13 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v)
    (hv : v % 2048 = 1025) (hprice : v ≤ 6 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((1023 + v) / 1024) ↔ P (3 * ((1023 + v) / 1024) + 1) := by
  let z := (v + 1023) / 2048
  have hzero : (v + 1023) % 2048 = 0 := by
    rw [Nat.add_mod, hv]
  have hhalve : v + 1023 = 2048 * z := by
    dsimp [z]
    have h := Nat.mod_add_div (v + 1023) 2048
    rw [hzero, zero_add] at h
    exact h.symm
  have hz := triplingCenterOneGapTwo_residue hD hshape hhalve
  have hz2 : 2 ≤ z := by have := Nat.mod_le z 1594323; omega
  have hbound : 200 * z ≤ b := by omega
  have ha : (1023 + v) / 1024 = 2 * z := by
    rw [add_comm, hhalve, show (2048 : ℕ) = 1024 * 2 by decide, mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < (1024 : ℕ))]
  have hleft : shortcutStep (2 * z) = z := by
    rw [shortcutStep, ite_eq_left (by simp), Nat.mul_div_cancel_left _ (by decide : 0 < (2 : ℕ))]
  have hright : shortcutStep (3 * (2 * z) + 1) = 9 * z + 2 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  rw [ha]
  exact ((hp _).trans (Iff.of_eq (congrArg P hleft))).trans
    ((triplingAgreement_of_centerOneGapTwo hp hW hz hbound hbelow).trans
      ((hp _).trans (Iff.of_eq (congrArg P hright))).symm)

/-- The free odd merge and the funded even comparison together cover the
whole clock-25 class `v % 1024 = 1` in the three top phases. -/
theorem triplingAgreement_of_clockTwentyFiveCenterOneUniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 40 ≤ D) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbinary : v % 1024 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hmod : (v % 2048) % 1024 = 1 :=
    (Nat.mod_mod_of_dvd v (by decide : 1024 ∣ 2048)).trans hbinary
  have hcases : v % 2048 = 1 ∨ v % 2048 = 1025 := by
    have := Nat.mod_lt v (by decide : 0 < (2048 : ℕ))
    omega
  rcases hcases with hodd | heven
  · exact triplingAgreement_of_clockTwentyFiveCenterOneReturn hp hW hD hmax hphase hshape hadm hodd hbelow
  · have hprice : v ≤ 6 * (2 ^ d * u) := by
      simpa using triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6)
        hmax hphase hshape (by decide)
    exact triplingAgreement_of_clockTwentyFiveCenterOneReturnWith hp hW hD hmax hphase hshape hadm hbinary
      (triplingAgreement_of_centerOneEvenWindow hp hW (by omega) hshape heven hprice hbelow) hbelow

#print axioms triplingAgreement_of_centerOneGapTwo
#print axioms triplingCenterOneGapTwo_residue
#print axioms triplingAgreement_of_centerOneEvenWindow
#print axioms triplingAgreement_of_clockTwentyFiveCenterOneUniform

end CollatzConjecture
