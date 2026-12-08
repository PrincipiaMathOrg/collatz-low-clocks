import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

private theorem clock56Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- At the earlier two clocks, the same paid predecessor now has lower
rational seed `-4/3`, with one odd shortcut, and upper seed `-13`. -/
theorem triplingAgreement_of_clockFiftyFiveToFiftySixCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h v w : ℕ} (hmin : 3 ≤ h) (hmax : h ≤ 4)
    (hshape : v + 7 * 2 ^ (4 - h) = 27 * w) (hres : (2 ^ h * v + 4) % 729 = 81)
    (hraw : 2 ^ 20 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v := by
  let c := (2 ^ h * v + 4) / 81
  have hres' := Nat.mod_add_div (2 ^ h * v + 4) 729
  rw [hres] at hres'
  have hc : 81 * c = 2 ^ h * v + 4 := by dsimp only [c]; omega
  have hpos : 0 < c := by omega
  have hc9 : c % 9 = 1 := by omega
  have hv : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp only [hz, mul_zero, zero_add] at hres
    exact (by decide : (4 : ℕ) % 729 ≠ 81) hres
  have hpow : (2 : ℕ) ^ h * 2 ^ (4 - h) = 16 := by
    rw [← pow_add, Nat.add_sub_of_le hmax]
    decide
  have hz : 27 * (2 ^ h * w) = 2 ^ h * v + 112 := calc
    _ = 2 ^ h * (27 * w) := by ring
    _ = _ := by
      rw [← hshape, mul_add, ← mul_left_comm 7, hpow, show (7 : ℕ) * 16 = 112 by decide]
  have hcoeff : 3 * c + 4 = 2 ^ h * w := by omega
  have hcast : (3 : ℤ) ^ 1 * (c : ℤ) = -4 + 2 ^ (h + 0) * (w : ℤ) := by
    have hc' : (3 : ℤ) * (c : ℤ) + 4 = 2 ^ h * (w : ℤ) := by exact_mod_cast hcoeff
    rw [pow_one, Nat.add_zero]
    linarith
  have hleftWord : TriplingScaledClockReplay 1 h 0 0 0 (-4) := by interval_cases h <;> decide
  have hl : shortcutStep^[h] c = w := by
    simpa only [pow_zero, one_mul, zero_add] using
      triplingRationalReplay_scaled (m := 1) (k := 0) (E := 0) (A := 0)
        (by decide) hcast hleftWord.1 hleftWord.2
  have hrightWord : TriplingSignedClock 13 (7 * 2 ^ (4 - h)) h 2 := by interval_cases h <;> decide
  have hprod : 2 ^ h * (3 * w) = 3 * (2 ^ h * w) := by ring
  have hq : 9 * c - 1 = 2 ^ h * (3 * w) - 13 := by rw [hprod]; omega
  have hr : shortcutStep^[h] (9 * c - 1) = v := by
    rw [hq, triplingSignedClock_replay hrightWord (by rw [hprod]; omega)]
    rw [show (3 : ℕ) ^ 2 * (3 * w) = 27 * w by ring]
    omega
  have hpow' : (2 : ℕ) ^ h ≤ 16 := Nat.pow_le_pow_right (by decide) hmax
  have hmul := Nat.mul_le_mul_right v hpow'
  have hcheap : c < v := by omega
  have hfull : 1048576 * c < 2 ^ 20 * v :=
    Nat.mul_lt_mul_of_pos_left hcheap (by decide)
  have hcost : W c < W b := (hW.2.1 _).trans_lt
    (hfull.trans_le (hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  exact (clock56Label hp hl).symm.trans ((hbelow c hpos hc9 hcost).trans (clock56Label hp hr))

private theorem clock56CofactorResidue {D u v g h : ℕ} (hD : 6 ≤ D) (hg : g = 52 + h)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) : (2 ^ h * v + 4) % 729 = 81 := by
  have hd : (729 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hs : 1 + 2 ^ 52 * (2 ^ h * v) = 3 ^ D * u := by rw [hshape, hg, pow_add, mul_assoc]
  have hmod : Nat.ModEq 729 (1 + 2 ^ 52 * (2 ^ h * v)) (1 + 2 ^ 52 * 77) := by
    change (1 + 2 ^ 52 * (2 ^ h * v)) % 729 = (1 + 2 ^ 52 * 77) % 729
    rw [hs, Nat.mod_eq_zero_of_dvd hd]
    decide
  have h := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    ((by decide : Nat.Coprime 729 2).pow_right 52)
  exact h.add_right 4

private theorem clock56Replays {g : ℕ} (hmin : 55 ≤ g) (hmax : g ≤ 56) :
    TriplingScaledClockReplay 24 g 3 0 (7 * 2 ^ (4 - (g - 52))) (1 - 3 ^ 24) ∧
    TriplingScaledClockReplay 25 g 3 0 (7 * 2 ^ (4 - (g - 52))) (1 - 3 ^ 25) ∧
    TriplingScaledClockReplay 26 g 3 0 (7 * 2 ^ (4 - (g - 52))) 1 := by
  interval_cases g <;> decide

/-- The funded drop and the phase-26 direct replay agree with the single
predecessor at clocks 55 and 56 for every cofactor. -/
theorem triplingAgreement_of_clockFiftyFiveToFiftySixReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v g : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3) (hminG : 55 ≤ g) (hmaxG : g ≤ 56)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let h := g - 52
  let A := 7 * (2 : ℕ) ^ (4 - h)
  have hhmin : 3 ≤ h := by dsimp only [h]; omega
  have hhmax : h ≤ 4 := by dsimp only [h]; omega
  have hg : g = 52 + h := by dsimp only [h]; omega
  have hres := clock56CofactorResidue (by omega) hg hshape
  have hsum : 2 ^ h * (v + A) = 2 ^ h * v + 112 := by
    have hpow : (2 : ℕ) ^ h * 2 ^ (4 - h) = 16 := by
      rw [← pow_add, Nat.add_sub_of_le hhmax]
      decide
    dsimp only [A]
    rw [mul_add, ← mul_left_comm 7, hpow, show (7 : ℕ) * 16 = 112 by decide]
  have hd : 27 ∣ 2 ^ h * (v + A) := by
    have hm := Nat.mod_add_div (2 ^ h * v + 4) 729
    rw [hres] at hm
    exact ⟨7 + 27 * ((2 ^ h * v + 4) / 729), by rw [hsum]; omega⟩
  obtain ⟨w, hw⟩ := (((by decide : Nat.Coprime 27 2).pow_right h).dvd_of_dvd_mul_left hd)
  have hraw := triplingUpperClockCofactorPrice (C := 20) (d := d) (by omega) hmax hphase hshape
  have hcmp := triplingAgreement_of_clockFiftyFiveToFiftySixCofactor
    hp hW hhmin hhmax hw hres hraw hbelow
  obtain ⟨htwo, hthree, hsmall⟩ := clock56Replays hminG hmaxG
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase (by omega) (by decide)
    hshape htwo hthree hsmall _ hadm hbelow
  rw [pow_zero, one_mul, Nat.add_comm A v, hw,
    show (3 : ℕ) ^ 3 = 27 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 27)]
  exact hcmp

#print axioms triplingAgreement_of_clockFiftyFiveToFiftySixCofactor
#print axioms triplingAgreement_of_clockFiftyFiveToFiftySixReturn

end CollatzConjecture
