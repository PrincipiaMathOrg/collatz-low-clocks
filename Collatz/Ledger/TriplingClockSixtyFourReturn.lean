import Collatz.Ledger.TriplingCofactorBudget
import Collatz.Ledger.TriplingMiddleClockSixtyFiveReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

private theorem clock64Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def clock64AdjacentPath : List EarlySignedStep :=
  [⟨145881, 9, 0, 4, true, 0, 9, true⟩, ⟨72981, 8, 0, 4, true, 3, 2, true⟩]

private theorem clock64AdjacentChecked :
    earlySignedCheck ⟨2 ^ 27 * 95, 2 ^ 27 * 243⟩ ⟨287, 729⟩
      0 (8, 0) ⟨95, 243⟩ clock64AdjacentPath = true := by decide

/-- The two rational predecessors of `3*z-1` and `9*z-1` meet after their
paid comparisons for the entire forced clock-64 cofactor progression. -/
theorem triplingClock64_adjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 243 = 95) (hraw : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 * v + 2) := by
  let k := v / 243
  have hv : v = 95 + 243 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hz : 3 * v + 2 = 287 + 729 * k := by omega
  have hcost : (⟨2 ^ 27 * 95, 2 ^ 27 * 243⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 27 * 95 + (2 ^ 27 * 243) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW clock64AdjacentChecked k hcost hbelow
  change P (95 + 243 * k) ↔ P (287 + 729 * k) at hcore
  rwa [← hv, ← hz] at hcore

private theorem clock64Residue {D u v : ℕ} (hD : 5 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 64 * v) : v % 243 = 95 := by
  have hd : (243 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hm : Nat.ModEq 243 (1 + 2 ^ 64 * v) (1 + 2 ^ 64 * 95) := by
    change (1 + 2 ^ 64 * v) % 243 = (1 + 2 ^ 64 * 95) % 243
    rw [← hshape, Nat.mod_eq_zero_of_dvd hd]
    decide
  exact (Nat.ModEq.add_left_cancel' 1 hm).cancel_left_of_coprime
    ((by decide : Nat.Coprime 243 2).pow_right 64)

private theorem clock64Price {d D u v : ℕ} (hmax : D ≤ 42)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 64 * v) :
    2 ^ 27 * v ≤ 2 ^ d * u := by
  have hpow : (3 : ℕ) ^ D ≤ 2 ^ (D + 25) := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (42 - D)) _ (by positivity)
    calc
      _ ≤ 3 ^ D * 3 ^ (42 - D) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ 42 := by rw [← pow_add, Nat.add_sub_of_le hmax]
      _ ≤ 2 ^ 67 := by decide
      _ = _ := by rw [← pow_add, show D + 25 + (42 - D) = 67 by omega]
  have hcoef : (3 : ℕ) ^ D * 2 ^ 27 ≤ 2 ^ (d + 64) := calc
    _ ≤ 2 ^ (D + 25) * 2 ^ 27 := Nat.mul_le_mul_right _ hpow
    _ = 2 ^ (D + 25 + 27) := by rw [pow_add (2 : ℕ) (D + 25) 27]
    _ ≤ 2 ^ (d + 64) := Nat.pow_le_pow_right (by decide) (by omega)
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 64) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right _ hcoef).trans (Nat.le_add_left _ _)

private theorem clock64Positive {D u v : ℕ} (hshape : 3 ^ D * u = 1 + 2 ^ 64 * v) : 0 < u := by
  apply Nat.pos_of_ne_zero
  intro hu
  rw [hu, mul_zero] at hshape
  exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 64 * v by positivity)) hshape

private theorem clock64DropLanding {m e D u v : ℕ} (hm : m = 24 ∨ m = 25)
    (hD : D = e + 2 + m) (hshape : 3 ^ D * u = 1 + 2 ^ 64 * v) :
    shortcutStep^[64] (3 ^ (e + 2) * u - 1) = 3 * v + 2 := by
  let M := (3 : ℤ) ^ m
  let a := (1 : ℤ) - 2 ^ (64 : ℕ) - M
  let x := (3 : ℕ) ^ (e + 2) * u - 1
  have hpos : 1 ≤ (3 : ℕ) ^ (e + 2) * u := Nat.succ_le_of_lt (by have := clock64Positive hshape; positivity)
  have hcast : (x : ℤ) = (3 : ℤ) ^ (e + 2) * (u : ℤ) - 1 := by
    dsimp only [x]
    simp only [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hs : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (64 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  have hx : M * (x : ℤ) = a + 2 ^ (64 + 0 : ℕ) * ((v + 1 : ℕ) : ℤ) := by
    rw [hcast, mul_sub, mul_one, ← mul_assoc, show M * (3 : ℤ) ^ (e + 2) = 3 ^ D by
      dsimp [M]; rw [← pow_add, Nat.add_comm m (e + 2), ← hD]]
    rw [hs]
    push_cast
    dsimp only [a]
    ring
  have htrace : (shortcutRationalNumeratorStep M)^[64] a = -M ∧
      shortcutRationalOddCount M 64 a = m + 1 := by
    rcases hm with rfl | rfl <;> decide
  have hmod : M % 2 = 1 := Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have h := shortcutRational_lift_numerator hmod hx htrace.1 htrace.2
  have hscale : M * (shortcutStep^[64] x : ℤ) = M * (3 * (v : ℤ) + 2) := by
    rw [h, pow_zero, one_mul, pow_succ]
    push_cast
    dsimp only [M]
    ring
  exact_mod_cast (mul_left_cancel₀ (by dsimp [M]; positivity : M ≠ 0) hscale)

/-- At clock 64 a drop of 24 binary places reaches `3*v+2` instead of
the original upper cofactor. The two rational predecessors close the difference. -/
theorem triplingAgreement_of_clockSixtyFourDrop {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 24 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 64 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let e := d - 24
  let c := 2 ^ e * u
  have he : e + 24 = d := by dsimp [e]; omega
  have hu := clock64Positive hshape
  have hm := (show Nat.ModEq 9 (2 ^ 24) 1 by decide).mul_right c
  have hn : 2 ^ 24 * c = 2 ^ d * u := by
    dsimp only [c]
    rw [← mul_assoc, ← pow_add, Nat.add_comm 24 e, he]
  rw [hn, one_mul] at hm
  have hc : c % 9 = 1 := by
    change (2 ^ d * u) % 9 = c % 9 at hm
    exact hm.symm.trans hadm
  have hprice : W c < W (2 ^ d * u) := triplingCofactor_budget_of_largeDrop
    (show 2 ^ d * u = 2 ^ (e + 24) * u by rw [he]) rfl hu (by decide)
    (hW.2.1 c) ((extendedTriplingWeight_ge _).trans (hW.1 _))
  have hpaid := hbelow c (by dsimp [c]; positivity) hc hprice
  have hnorm := (triplingCofactor_normalized hp (d := e) rfl hu).mp hpaid
  have hland : shortcutStep^[64] (3 ^ (e + 2) * u - 1) = 3 * v + 2 := by
    rcases hphase with h | h
    · exact clock64DropLanding (m := 24) (Or.inl rfl) (by omega) hshape
    · exact clock64DropLanding (m := 25) (Or.inr rfl) (by omega) hshape
  have hmid := triplingClock64_adjacent hp hW (clock64Residue (by omega) hshape)
    (clock64Price hmax hphase hshape) hbelow
  have hleft := clock64Label hp (shortcutFork_halvings d u)
  have hright := triplingUpperHalving_upperLabel hp hu (by decide) hphase hshape
  exact hleft.trans (hnorm.trans ((clock64Label hp hland).trans (hmid.symm.trans hright.symm)))

/-- At depth 23 in phase 26, the lower arm itself reaches the shifted cofactor. -/
theorem triplingAgreement_of_clockSixtyFourDepthTwentyThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (hshape : 3 ^ 26 * u = 1 + 2 ^ 64 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 23 * u)) :
    P (2 ^ 23 * u) ↔ P (9 * (2 ^ 23 * u) - 1) := by
  have hx : (3 : ℤ) ^ 26 * (u : ℤ) = 1 + 2 ^ (64 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  have hlift := shortcutRational_lift_numerator (by decide : (3 : ℤ) ^ 26 % 2 = 1) hx
    (by decide : (shortcutRationalNumeratorStep ((3 : ℤ) ^ 26))^[64] 1 = 2 * 3 ^ (26 : ℕ))
    (by decide : shortcutRationalOddCount ((3 : ℤ) ^ 26) 64 1 = 27)
  have he : (3 : ℤ) ^ 26 * (shortcutStep^[64] u : ℤ) = 3 ^ (26 : ℕ) * (3 * (v : ℤ) + 2) := by
    rw [hlift, pow_zero, one_mul, show (3 : ℤ) ^ 27 = 3 ^ (26 : ℕ) * 3 by decide]
    ring
  have hland : shortcutStep^[64] u = 3 * v + 2 := by
    exact_mod_cast (mul_left_cancel₀ (by positivity : (3 : ℤ) ^ 26 ≠ 0) he)
  have hphase : 26 = 23 + 2 ∨ 26 = 23 + 3 := Or.inr rfl
  have hmid := triplingClock64_adjacent hp hW (clock64Residue (by decide) hshape)
    (clock64Price (by decide) hphase hshape) hbelow
  have hleft := (clock64Label hp (shortcutFork_halvings 23 u)).trans (clock64Label hp hland)
  have hright := triplingUpperHalving_upperLabel hp (clock64Positive hshape) (by decide) hphase hshape
  exact hleft.trans (hmid.symm.trans hright.symm)

#print axioms triplingClock64_adjacent
#print axioms triplingAgreement_of_clockSixtyFourDrop
#print axioms triplingAgreement_of_clockSixtyFourDepthTwentyThree

end CollatzConjecture
