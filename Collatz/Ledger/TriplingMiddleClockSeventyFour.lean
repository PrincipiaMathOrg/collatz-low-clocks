import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/-- A positive affine reference records one exact landed seed and the slope
at its full binary precision. The integer landing offset may differ from one. -/
structure TriplingUpperAffineLanding (D g E A : ℕ) where
  seed : ℕ
  offset : ℕ
  offset_lt : offset < 3 ^ D
  residue : 3 ^ D * seed = 1 + 2 ^ g * offset
  destination : shortcutStep^[g] seed = A + 3 ^ E * offset
  slope : shortcutSlope g seed = 3 ^ (D + E)

/-- Lift an arbitrary positive affine reference with the exact residual slope. -/
theorem triplingUpperAffine_lift {D g E A h u v : ℕ} (p : TriplingUpperAffineLanding D g E A)
    (hshape : 3 ^ D * u = 1 + 2 ^ (g + h) * v) :
    shortcutStep^[g] u = A + 2 ^ h * (3 ^ E * v) := by
  let x := 2 ^ h * v
  have hu : 3 ^ D * u = 1 + 2 ^ g * x := by rw [hshape, pow_add, mul_assoc]
  have hmod : Nat.ModEq (3 ^ D) (1 + 2 ^ g * x) (1 + 2 ^ g * p.offset) := by
    rw [← hu, ← p.residue]
    change (3 ^ D * u) % 3 ^ D = (3 ^ D * p.seed) % 3 ^ D
    simp
  have hcop : Nat.Coprime (3 ^ D) (2 ^ g) := ((by decide : Nat.Coprime 3 2).pow_left D).pow_right g
  have hxmod := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime hcop
  change x % 3 ^ D = p.offset % 3 ^ D at hxmod
  rw [Nat.mod_eq_of_lt p.offset_lt] at hxmod
  let k := x / 3 ^ D
  have hx : x = p.offset + 3 ^ D * k := by rw [← hxmod]; exact (Nat.mod_add_div _ _).symm
  have hseed : u = p.seed + 2 ^ g * k := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 : ℕ) ^ D)
    rw [mul_add, p.residue, hu, hx]
    ring
  rw [hseed, shortcutIterate_add_pow, p.destination, p.slope, pow_add]
  rw [show 2 ^ h * (3 ^ E * v) = 3 ^ E * x by dsimp [x]; ring, hx]
  ring

/-- When the lifted reference has a certified even suffix, replay the suffix
without changing the ternary scale. -/
theorem triplingUpperAffine_lift_then_halve {D g E A h u v a : ℕ} (p : TriplingUpperAffineLanding D g E A)
    (hA : A = 2 ^ h * a) (hshape : 3 ^ D * u = 1 + 2 ^ (g + h) * v) :
    shortcutStep^[g + h] u = a + 3 ^ E * v := by
  have hland : shortcutStep^[g] u = 2 ^ h * (a + 3 ^ E * v) := by
    rw [triplingUpperAffine_lift p hshape, hA, mul_add]
  rw [Nat.add_comm g h, iterate_add_apply, hland, shortcutFork_halvings]

private theorem middleEvenSuffixReference {D : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40) :
    Nonempty (TriplingUpperAffineLanding D 72 2 8) := by
  interval_cases D
  · exact ⟨⟨3728070468297990010515, 39497384720881799, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1242690156099330003505, 39497384720881799, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨3562474373946206810299, 339686655314880041, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨4335735779895165745897, 1240254467096874767, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨4593489581878152057763, 3941957902442858945, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨4679407515872480828385, 12047068208480811479, by decide, by decide, by decide, by decide⟩⟩

/-- The six highest middle phases have one common reference at clock 72
and a three-step even suffix. Every initial piece of that suffix replays. -/
theorem triplingMiddleHigh_lift_evenSuffix {D j u v : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40)
    (hj : j ≤ 3) (hshape : 3 ^ D * u = 1 + 2 ^ (72 + j) * v) :
    shortcutStep^[72 + j] u = 2 ^ (3 - j) + 9 * v := by
  obtain ⟨p⟩ := middleEvenSuffixReference hD hmax
  have hpow : 8 = (2 : ℕ) ^ j * 2 ^ (3 - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
    decide
  have h := triplingUpperAffine_lift_then_halve p hpow hshape
  simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using h

/-- A specified clock and factor select any landing in the same even suffix. -/
theorem triplingMiddleHigh_lift_atClock {D g a u v : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40)
    (hg : 72 ≤ g) (ha : 2 ^ (g - 72) * a = 8)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) : shortcutStep^[g] u = a + 9 * v := by
  obtain ⟨p⟩ := middleEvenSuffixReference hD hmax
  have hclock : 72 + (g - 72) = g := Nat.add_sub_of_le hg
  have hshape' : 3 ^ D * u = 1 + 2 ^ (72 + (g - 72)) * v := by rw [hclock, hshape]
  have h := triplingUpperAffine_lift_then_halve p ha.symm hshape'
  rw [hclock, show (3 : ℕ) ^ 2 = 9 by decide] at h
  exact h

/-- On `v = 11 + 18 * k`, the anchor is `(81 * v - 1) / 2 = 445 + 729 * k`. -/
private def middleClockSeventyFourPath : List EarlySignedStep := [
  ⟨421, 5, 0, 4, false, 1, 5, true⟩,
  ⟨761, 6, 0, 4, false, 5, 6, true⟩,
  ⟨94, 3, 0, 2, false, 6, 3, true⟩,
  ⟨707, 6, 0, 3, false, 3, 6, true⟩
]

private theorem middleClockSeventyFourPath_checked :
    earlySignedCheck ⟨2 ^ 27 * 11, 2 ^ 27 * 18⟩ ⟨101, 162⟩ 445
      (6, 1) ⟨11, 18⟩ middleClockSeventyFourPath = true := by decide

/-- Four full-cap comparisons join the odd gap-two pair on every odd
base congruent to two modulo nine. -/
theorem triplingGapTwo_of_oddMod9TwoWithBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hmod : v % 9 = 2) (hv : Odd v) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (9 * v + 2) := by
  let k := v / 18
  have hq := Nat.mod_add_div v 9
  have ho := Nat.odd_iff.mp hv
  have hv' : v = 11 + 18 * k := by dsimp [k]; omega
  have hcost : (⟨2 ^ 27 * 11, 2 ^ 27 * 18⟩ : EarlySignedAffine).value k ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv']
    exact hprice
  rw [show 9 * v + 2 = 101 + 162 * k by omega, hv']
  exact earlySignedCheck_sound hp hW middleClockSeventyFourPath_checked k hcost hbelow

/-- A sufficient exponent comparison funds a cofactor price in the original
base. -/
theorem triplingUpperCofactor_price_of_powerBound {d D g u v C : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hc : 2 * D + C ≤ d + g) :
    2 ^ C * v ≤ 2 ^ d * u := by
  have hpow : 3 ^ D ≤ (2 : ℕ) ^ (2 * D) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hcoeff : 3 ^ D * 2 ^ C ≤ 2 ^ (d + g) := calc
    _ ≤ (2 : ℕ) ^ (2 * D) * 2 ^ C := Nat.mul_le_mul_right _ hpow
    _ = 2 ^ (2 * D + C) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (d + g) := Nat.pow_le_pow_right (by decide) hc
  have hbase : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    _ = (3 ^ D * 2 ^ C) * v := by ring
    _ ≤ 2 ^ (d + g) * v := Nat.mul_le_mul_right v hcoeff
    _ ≤ 3 ^ D * (2 ^ d * u) := by rw [hbase]; exact Nat.le_add_left _ _

private theorem middleClock74_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a z clock : ℕ} (h : shortcutStep^[clock] a = z) : P a ↔ P z := by
  subst z
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem middleClock74_residue {D u v : ℕ} (hD : 2 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 74 * v) : v % 9 = 2 := by
  have hdiv : (9 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hz : Nat.ModEq 9 (1 + 2 ^ 74 * v) 0 := by
    change (1 + 2 ^ 74 * v) % 9 = 0
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv]
  have h8 := Nat.ModEq.add_left_cancel' 1 (hz.trans (by decide : Nat.ModEq 9 0 (1 + 8)))
  have hperiod : Nat.ModEq 9 ((2 : ℕ) ^ 6) 1 := by decide
  have hpower := (hperiod.pow 12).mul_right ((2 : ℕ) ^ 2)
  rw [← pow_mul, ← pow_add] at hpower
  have h2 : Nat.ModEq 9 ((2 : ℕ) ^ 74) 4 := by
    simpa only [show (6 : ℕ) * 12 + 2 = 74 by decide, one_pow, one_mul,
      show (2 : ℕ) ^ 2 = 4 by decide] using hpower
  have hm : Nat.ModEq 9 (4 * v) (4 * 2) := (h2.mul_right v).symm.trans h8
  exact hm.cancel_left_of_coprime (by decide)

private theorem middleClock74_joins {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D u v : ℕ} (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 74 * v)
    (hland : shortcutStep^[74] u = 9 * v + 2) (hcore : P (9 * v + 2) ↔ P v) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 74 * v by positivity)) hshape
  have hleft := (middleClock74_label hp (shortcutFork_halvings d u)).trans (middleClock74_label hp hland)
  have hright := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 74) hphase hshape
  exact hleft.trans (hcore.trans hright.symm)

private theorem middleClock74_exponents {d D : ℕ} (hmax : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3) :
    2 * D + 27 ≤ d + 74 := by omega

set_option maxHeartbeats 1000000 in
/-- Clock 74 returns throughout the twelve highest middle depth-and-phase
profiles through the odd gap-two comparison. -/
theorem triplingAgreement_of_middleClockSeventyFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 74 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hs : shortcutStep^[74] u = 2 + 9 * v :=
    triplingMiddleHigh_lift_atClock (D := D) (g := 74) (a := 2) (u := u) (v := v)
      hD hmax (by decide) (by decide) hshape
  have hland : shortcutStep^[74] u = 9 * v + 2 := hs.trans (Nat.add_comm 2 (9 * v))
  have hprice : 2 ^ 27 * v ≤ 2 ^ d * u :=
    triplingUpperCofactor_price_of_powerBound (d := d) (D := D) (g := 74) (u := u) (v := v) (C := 27)
      hshape (middleClock74_exponents hmax hphase)
  have hres : v % 9 = 2 := middleClock74_residue (D := D) (u := u) (v := v)
    ((by decide : 2 ≤ 35).trans hD) hshape
  have hcore : P v ↔ P (9 * v + 2) :=
    triplingGapTwo_of_oddMod9TwoWithBudget hp hW (b := 2 ^ d * u) (v := v) hres hv hprice hbelow
  exact middleClock74_joins (d := d) (D := D) (u := u) (v := v) hp hphase hshape hland hcore.symm

#print axioms triplingUpperAffine_lift_then_halve
#print axioms triplingMiddleHigh_lift_evenSuffix
#print axioms triplingGapTwo_of_oddMod9TwoWithBudget
#print axioms triplingAgreement_of_middleClockSeventyFour

end CollatzConjecture
