import Collatz.Ledger.TriplingClockSixtyTwoReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

private theorem clock61Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A rational reference with a scaled integer landing transfers its affine
offset and ternary slope to every lift through the full reference word. -/
theorem triplingRationalReplay_scaled {m k g E A x v : ℕ} {a : ℤ} (hk : k ≤ m)
    (hx : (3 : ℤ) ^ m * (x : ℤ) = a + 2 ^ (g + 0) * (v : ℤ))
    (hland : (shortcutRationalNumeratorStep ((3 : ℤ) ^ m))^[g] a = 3 ^ (m - k) * (A : ℤ))
    (hodds : shortcutRationalOddCount ((3 : ℤ) ^ m) g a = m - k + E) :
    3 ^ k * shortcutStep^[g] x = A + 3 ^ E * v := by
  have hmod : (3 : ℤ) ^ m % 2 = 1 := Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have h := shortcutRational_lift_numerator hmod hx hland hodds
  have he : (3 : ℤ) ^ (m - k) * (3 ^ k * (shortcutStep^[g] x : ℤ)) =
      3 ^ (m - k) * ((A : ℤ) + 3 ^ E * (v : ℤ)) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, h, pow_zero, one_mul, pow_add, mul_add, mul_assoc]
  exact_mod_cast (mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (m - k) ≠ 0) he)

private theorem clock61Positive {D u v g : ℕ} (hshape : 3 ^ D * u = 1 + 2 ^ g * v) : 0 < u := by
  apply Nat.pos_of_ne_zero
  intro hu
  rw [hu, mul_zero] at hshape
  exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape

/-- The upper arm at a smaller depth uses the signed reference `1-3^m`
whenever the original upper arm has cofactor `v` at clock `g`. -/
theorem triplingDepthDrop_scaledLanding {m k g E A e D u v : ℕ} (hk : k ≤ m)
    (hD : D = e + 2 + m) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hland : (shortcutRationalNumeratorStep ((3 : ℤ) ^ m))^[g] (1 - 3 ^ m) = 3 ^ (m - k) * (A : ℤ))
    (hodds : shortcutRationalOddCount ((3 : ℤ) ^ m) g (1 - 3 ^ m) = m - k + E) :
    3 ^ k * shortcutStep^[g] (3 ^ (e + 2) * u - 1) = A + 3 ^ E * v := by
  let x := (3 : ℕ) ^ (e + 2) * u - 1
  have hpos : 1 ≤ (3 : ℕ) ^ (e + 2) * u := Nat.succ_le_of_lt (by have := clock61Positive hshape; positivity)
  have hcast : (x : ℤ) = (3 : ℤ) ^ (e + 2) * (u : ℤ) - 1 := by
    dsimp only [x]
    simp only [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hs : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ g * (v : ℤ) := by exact_mod_cast hshape
  have hx : (3 : ℤ) ^ m * (x : ℤ) = 1 - 3 ^ m + 2 ^ (g + 0) * (v : ℤ) := by
    rw [hcast, mul_sub, mul_one, ← mul_assoc, ← pow_add, Nat.add_comm m (e + 2), ← hD, hs]
    simp only [Nat.add_zero]
    ring
  exact triplingRationalReplay_scaled hk hx hland hodds

/-- A common raw cofactor budget through phase 42, from the exact bound
`3^42 ≤ 2^67` and the phase relation between `D` and `d`. -/
theorem triplingUpperClockCofactorPrice {d D u v g C : ℕ} (hC : C + 28 ≤ g) (hmax : D ≤ 42)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    2 ^ C * v ≤ 2 ^ d * u := by
  have hpow : (3 : ℕ) ^ D ≤ 2 ^ (D + 25) := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (42 - D)) _ (by positivity)
    calc
      _ ≤ 3 ^ D * 3 ^ (42 - D) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ 42 := by rw [← pow_add, Nat.add_sub_of_le hmax]
      _ ≤ 2 ^ 67 := by decide
      _ = _ := by rw [← pow_add, show D + 25 + (42 - D) = 67 by omega]
  have hcoef : (3 : ℕ) ^ D * 2 ^ C ≤ 2 ^ (d + g) := calc
    _ ≤ 2 ^ (D + 25) * 2 ^ C := Nat.mul_le_mul_right _ hpow
    _ = 2 ^ (D + 25 + C) := by rw [pow_add (2 : ℕ) (D + 25) C]
    _ ≤ 2 ^ (d + g) := Nat.pow_le_pow_right (by decide) (by omega)
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right _ hcoef).trans (Nat.le_add_left _ _)

private def clock61Path : List EarlySignedStep := [⟨2997, 6, 0, 4, false, 0, 5, true⟩]

private theorem clock61Checked :
    earlySignedCheck ⟨2 ^ 27 * 31, 2 ^ 27 * 486⟩ ⟨31, 486⟩
      0 (6, 1) ⟨11, 162⟩ clock61Path = true := by decide

/-- One rational predecessor joins the shifted clock-61 landing to the
upper cofactor on the entire forced residue class. -/
theorem triplingClock61_adjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 486 = 31) (hraw : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 2) / 3) ↔ P v := by
  let k := v / 486
  have hv : v = 31 + 486 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hl : (v + 2) / 3 = 11 + 162 * k := by rw [hv]; omega
  have hcost : (⟨2 ^ 27 * 31, 2 ^ 27 * 486⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 27 * 31 + (2 ^ 27 * 486) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW clock61Checked k hcost hbelow
  change P (11 + 162 * k) ↔ P (31 + 486 * k) at hcore
  rwa [← hl, ← hv] at hcore

private theorem clock61Residue {D u v : ℕ} (hD : 5 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 61 * v) (hv : Odd v) : v % 486 = 31 := by
  have hd : (243 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hm : Nat.ModEq 243 (1 + 2 ^ 61 * v) (1 + 2 ^ 61 * 31) := by
    change (1 + 2 ^ 61 * v) % 243 = (1 + 2 ^ 61 * 31) % 243
    rw [← hshape, Nat.mod_eq_zero_of_dvd hd]
    decide
  have hmod := (Nat.ModEq.add_left_cancel' 1 hm).cancel_left_of_coprime
    ((by decide : Nat.Coprime 243 2).pow_right 61)
  have hOdd : Nat.ModEq 2 v 31 := Nat.odd_iff.mp hv
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 243)).mp ⟨hOdd, hmod⟩

theorem triplingAgreement_of_clockSixtyOneReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 61 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu := clock61Positive hshape
  have hleft := clock61Label hp (shortcutFork_halvings d u)
  have hright := triplingUpperHalving_upperLabel hp hu (by decide) hphase hshape
  have hadj := triplingClock61_adjacent hp hW (clock61Residue (by omega) hshape hv)
    (triplingUpperClockCofactorPrice (by decide : 27 + 28 ≤ 61) hmax hphase hshape) hbelow
  refine hleft.trans ((?_ : P u ↔ P ((v + 2) / 3)).trans (hadj.trans hright.symm))
  rcases hguard with hd | ⟨rfl, rfl⟩
  · let e := d - 24
    let c := 2 ^ e * u
    have he : e + 24 = d := by dsimp [e]; omega
    have hbudget : W c < W (2 ^ d * u) := triplingCofactor_budget_of_largeDrop
      (show 2 ^ d * u = 2 ^ (e + 24) * u by rw [he]) rfl hu (by decide)
      (hW.2.1 c) ((extendedTriplingWeight_ge _).trans (hW.1 _))
    have hm := (show Nat.ModEq 9 (2 ^ 24) 1 by decide).mul_right c
    have hn : 2 ^ 24 * c = 2 ^ d * u := by
      dsimp only [c]
      rw [← mul_assoc, ← pow_add, Nat.add_comm 24 e, he]
    rw [hn, one_mul] at hm
    change (2 ^ d * u) % 9 = c % 9 at hm
    have hpaid := hbelow c (by dsimp [c]; positivity) (hm.symm.trans hadm) hbudget
    have hnorm := (triplingCofactor_normalized hp (d := e) rfl hu).mp hpaid
    have hland : 3 * shortcutStep^[61] (3 ^ (e + 2) * u - 1) = 2 + v := by
      rcases hphase with h | h
      · simpa only [pow_one, pow_zero, one_mul] using
          triplingDepthDrop_scaledLanding (m := 24) (k := 1) (E := 0) (A := 2) (e := e)
            (by decide) (by omega) hshape (by decide) (by decide)
      · simpa only [pow_one, pow_zero, one_mul] using
          triplingDepthDrop_scaledLanding (m := 25) (k := 1) (E := 0) (A := 2) (e := e)
            (by decide) (by omega) hshape (by decide) (by decide)
    have hland' : shortcutStep^[61] (3 ^ (e + 2) * u - 1) = (v + 2) / 3 := by
      rw [Nat.add_comm v 2, ← hland, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact hnorm.trans (clock61Label hp hland')
  · have hx : (3 : ℤ) ^ 26 * (u : ℤ) = 1 + 2 ^ (61 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
    have ht : 3 * shortcutStep^[61] u = 2 + v := by
      simpa only [pow_one, pow_zero, one_mul] using
        triplingRationalReplay_scaled (m := 26) (k := 1) (E := 0) (A := 2)
          (by decide) hx (by decide) (by decide)
    have ht' : shortcutStep^[61] u = (v + 2) / 3 := by
      rw [Nat.add_comm v 2, ← ht, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact clock61Label hp ht'

#print axioms triplingRationalReplay_scaled
#print axioms triplingDepthDrop_scaledLanding
#print axioms triplingUpperClockCofactorPrice
#print axioms triplingClock61_adjacent
#print axioms triplingAgreement_of_clockSixtyOneReturn

end CollatzConjecture
