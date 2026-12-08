import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

private theorem quarterScaleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The same admissible rational predecessor closes each of the four shifted
lower landings at clocks 57 through 60. The lower reference `-28/9` reaches
zero in five steps, and the upper reference `-29` gives the matching offset. -/
theorem triplingAgreement_of_quarterScaleCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h v w : ℕ} (hmin : 5 ≤ h) (hmax : h ≤ 8)
    (hshape : v + 2 ^ (8 - h) = 9 * w) (hres : (2 ^ h * v + 4) % 729 = 81)
    (hraw : 2 ^ 27 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v := by
  let c := (2 ^ h * v + 4) / 81
  have hres' := Nat.mod_add_div (2 ^ h * v + 4) 729
  rw [hres] at hres'
  have hc : 81 * c = 2 ^ h * v + 4 := by dsimp [c]; omega
  have hpos : 0 < c := by omega
  have hc9 : c % 9 = 1 := by omega
  have hb : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp only [hz, mul_zero, zero_add] at hres
    exact (by decide : (4 : ℕ) % 729 ≠ 81) hres
  have hpow : (2 : ℕ) ^ h * 2 ^ (8 - h) = 256 := by
    rw [← pow_add, Nat.add_sub_of_le hmax]
    decide
  have hz : 9 * (2 ^ h * w) = 2 ^ h * v + 256 := calc
    _ = 2 ^ h * (9 * w) := by ring
    _ = _ := by rw [← hshape, mul_add, hpow]
  have hcoeff : 9 * c + 28 = 2 ^ h * w := by omega
  have hcast : (3 : ℤ) ^ 2 * (c : ℤ) = -28 + 2 ^ (h + 0) * (w : ℤ) := by
    have hc' : (9 : ℤ) * (c : ℤ) + 28 = 2 ^ h * (w : ℤ) := by exact_mod_cast hcoeff
    rw [show (3 : ℤ) ^ 2 = 9 by decide, Nat.add_zero]
    linarith
  have hleftWord : (shortcutRationalNumeratorStep ((3 : ℤ) ^ 2))^[h] (-28) = 0 ∧
      shortcutRationalOddCount ((3 : ℤ) ^ 2) h (-28) = 2 := by interval_cases h <;> decide
  have hl : shortcutStep^[h] c = w := by
    simpa only [pow_zero, one_mul, zero_add] using
      triplingRationalReplay_scaled (m := 2) (k := 0) (E := 0) (A := 0)
        (by decide) hcast hleftWord.1 hleftWord.2
  have hrightWord : TriplingSignedClock 29 (2 ^ (8 - h)) h 2 := by interval_cases h <;> decide
  have hq : 9 * c - 1 = 2 ^ h * w - 29 := by omega
  have hr : shortcutStep^[h] (9 * c - 1) = v := by
    rw [hq, triplingSignedClock_replay hrightWord (by omega : 29 < 2 ^ h * w)]
    change 9 * w - 2 ^ (8 - h) = v
    omega
  have hpow' : (2 : ℕ) ^ h ≤ 256 := Nat.pow_le_pow_right (by decide) hmax
  have hmul := Nat.mul_le_mul_right v hpow'
  have hcheap : c < 4 * v := by omega
  have hfull : 1048576 * c < 2 ^ 27 * v := by
    exact (Nat.mul_lt_mul_of_pos_left hcheap (by decide)).trans_le
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right v (by decide))
  have hcost : W c < W b := (hW.2.1 _).trans_lt
    (hfull.trans_le (hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  exact (quarterScaleLabel hp hl).symm.trans ((hbelow c hpos hc9 hcost).trans (quarterScaleLabel hp hr))

private theorem quarterScaleResidue {D u v g h : ℕ} (hD : 6 ≤ D) (hg : g = 52 + h)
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

/-- The normalized group uses a single paid comparison independent of the
phase depth, once the four-clock frame has supplied its lower landing. -/
theorem triplingAgreement_of_quarterScaleClockCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h g D u v w : ℕ} (hmin : 5 ≤ h) (hmax : h ≤ 8) (hg : g = 52 + h)
    (hD : 6 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hword : v + 2 ^ (8 - h) = 9 * w)
    (hraw : 2 ^ 27 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v :=
  triplingAgreement_of_quarterScaleCofactor hp hW hmin hmax hword
    (quarterScaleResidue hD hg hshape) hraw hbelow

private theorem quarterScaleReplays {g : ℕ} (hmin : 57 ≤ g) (hmax : g ≤ 60) :
    TriplingScaledClockReplay 24 g 2 0 (2 ^ (8 - (g - 52))) (1 - 3 ^ 24) ∧
    TriplingScaledClockReplay 25 g 2 0 (2 ^ (8 - (g - 52))) (1 - 3 ^ 25) ∧
    TriplingScaledClockReplay 26 g 2 0 (2 ^ (8 - (g - 52))) 1 := by
  interval_cases g <;> decide

/-- One rational comparison closes the four consecutive clocks whose
depth-drop landing is `(v + 2^(60-g)) / 9`. -/
theorem triplingAgreement_of_clockFiftySevenToSixtyReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v g : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3) (hminG : 57 ≤ g) (hmaxG : g ≤ 60)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let h := g - 52
  let A := (2 : ℕ) ^ (8 - h)
  have hhmin : 5 ≤ h := by dsimp [h]; omega
  have hhmax : h ≤ 8 := by dsimp [h]; omega
  have hg : g = 52 + h := by dsimp [h]; omega
  have hres := quarterScaleResidue (by omega) hg hshape
  have hsum : 2 ^ h * (v + A) = 2 ^ h * v + 256 := by
    rw [mul_add, show (2 : ℕ) ^ h * A = 256 by
      dsimp only [A]; rw [← pow_add, Nat.add_sub_of_le hhmax] <;> decide]
  have hd : 9 ∣ 2 ^ h * (v + A) := by
    have hm := Nat.mod_add_div (2 ^ h * v + 4) 729
    rw [hres] at hm
    exact ⟨37 + 81 * ((2 ^ h * v + 4) / 729), by rw [hsum]; omega⟩
  have hdiv : 9 ∣ v + A := (((by decide : Nat.Coprime 9 2).pow_right h).dvd_of_dvd_mul_left hd)
  obtain ⟨w, hw⟩ := hdiv
  have hraw := triplingUpperClockCofactorPrice (C := 27) (d := d) (by omega) hmax hphase hshape
  have hcmp := triplingAgreement_of_quarterScaleCofactor hp hW hhmin hhmax hw hres hraw hbelow
  obtain ⟨htwo, hthree, hsmall⟩ := quarterScaleReplays hminG hmaxG
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase (by omega) (by decide)
    hshape htwo hthree hsmall _ hadm hbelow
  rw [pow_zero, one_mul, Nat.add_comm A v, hw,
    show (3 : ℕ) ^ 2 = 9 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
  exact hcmp

#print axioms triplingAgreement_of_quarterScaleCofactor
#print axioms triplingAgreement_of_quarterScaleClockCofactor
#print axioms triplingAgreement_of_clockFiftySevenToSixtyReturn

end CollatzConjecture
