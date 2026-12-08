import Collatz.Ledger.TriplingClockTwentyFivePhaseFortyTwoR3
import Collatz.Ledger.TriplingRationalSignedReturn

namespace CollatzConjecture

open Function

private theorem stableAdjacentLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem stableAdjacentResidue {a : ℕ} (ha : 0 < a)
    (hstable : 59049 ∣ 10 * a - 1) : a % 59049 = 5905 := by
  obtain ⟨t, ht⟩ := hstable
  have he : 10 * a = 1 + 59049 * t := by omega
  have hzero : (59049 * t) % 59049 = 0 := Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
  have hmul : Nat.ModEq 59049 (10 * a) (10 * 5905) := by
    change (10 * a) % 59049 = (10 * 5905) % 59049
    rw [he, Nat.add_mod, hzero]
  have h := Nat.ModEq.cancel_left_of_coprime (by decide) hmul
  exact h

/-- A protected rational comparison for the eventual ternary class of
the adjacent terminal. The two reference replays land at one and zero. -/
theorem triplingAgreement_of_adjacentStableTernary {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {a b : ℕ} (ha : 0 < a) (hstable : 59049 ∣ 10 * a - 1)
    (hbudget : 16384 * a ≤ 729 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P a ↔ P (a + 1) := by
  have hares := stableAdjacentResidue ha hstable
  let t := a / 59049
  have haform : a = 5905 + 59049 * t := by dsimp only [t]; omega
  let c := 132706 + 1327104 * t
  have hc : 0 < c := by dsimp only [c]; omega
  have hshape : 729 * c + 4846 = 16384 * a := by dsimp only [c]; omega
  have hqshape : 81 * (9 * c - 1) + 4927 = 16384 * a := by omega
  have h81 : c % 81 = 28 := by dsimp only [c]; omega
  have h8 : c % 8 = 2 := by dsimp only [c]; omega
  have h9 : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), h81]
  have hEven : Even c := by
    apply Nat.even_iff.mpr
    rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 8), h8]
  have hbig := Nat.mod_mod_of_dvd c (by decide : 8 ∣ 1099511627776)
  have hzero : c % 1099511627776 ≠ 0 := by
    intro he
    rw [he, h8] at hbig
    contradiction
  have height : c % 1099511627776 ≠ 1099511627768 := by
    intro he
    rw [he, h8] at hbig
    contradiction
  have hw : W c = c := triplingClockTwentyFiveReverseEntry_weight hW
    (by omega) (by omega) (triplingClockTwentyFiveReverseEntry_protectedEven hEven hzero height)
  have hprice : W c < W b := by
    rw [hw]
    exact lt_of_lt_of_le (by omega) (le_trans (extendedTriplingWeight_ge b) (hW.1 b))
  have hL : (3 : ℤ) ^ 6 * (c : ℤ) + 4846 = 2 ^ (14 + 0) * (a : ℤ) := by
    exact_mod_cast hshape
  have hR : (3 : ℤ) ^ 4 * ((9 * c - 1 : ℕ) : ℤ) + 4927 = 2 ^ (13 + 1) * (a : ℤ) := by
    exact_mod_cast hqshape
  have hLeft : shortcutStep^[14] c = a + 1 := by
    have h := shortcutRational_lift_to_integer (M := 6) (k := 14) (H := 0)
      (A := 4846) (z := 1) (e := 0) hL (by decide) (by decide)
    simp only [pow_zero, one_mul] at h
    exact_mod_cast h.trans (add_comm _ _)
  have hRight : shortcutStep^[13] (9 * c - 1) = 2 * a := by
    have h := shortcutRational_lift_to_integer (M := 4) (k := 13) (H := 1)
      (A := 4927) (z := 0) (e := 0) hR (by decide) (by decide)
    simp only [pow_zero, pow_one, one_mul, zero_add] at h
    exact_mod_cast h
  have hHalf : shortcutStep^[1] (2 * a) = a := by
    simpa only [pow_one] using shortcutFork_halvings 1 a
  exact (stableAdjacentLabel hp hHalf).symm.trans
    ((stableAdjacentLabel hp hRight).symm.trans
      ((hbelow c hc h9 hprice).symm.trans (stableAdjacentLabel hp hLeft)))

/-- After contraction, the terminal budget and ternary condition can
be expressed directly in the coordinate being contracted. -/
theorem triplingAgreement_of_adjacentStableContraction {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {a b x : ℕ} (hx : 0 < x) (hexit : 8 * a + 1 = 9 * x)
    (hstable : 6561 ∣ 5 * x - 1) (hbudget : 32 * x ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P a ↔ P (a + 1) := by
  have hfactor : 4 * (10 * a - 1) = 9 * (5 * x - 1) := by omega
  have hmul : 59049 ∣ 4 * (10 * a - 1) := by
    rw [hfactor, show (59049 : ℕ) = 9 * 6561 by decide]
    exact Nat.mul_dvd_mul_left 9 hstable
  have hdiv := (by decide : Nat.Coprime 59049 4).dvd_of_dvd_mul_left hmul
  exact triplingAgreement_of_adjacentStableTernary hp hW (by omega) hdiv (by omega) hbelow

#print axioms triplingAgreement_of_adjacentStableTernary
#print axioms triplingAgreement_of_adjacentStableContraction

end CollatzConjecture
