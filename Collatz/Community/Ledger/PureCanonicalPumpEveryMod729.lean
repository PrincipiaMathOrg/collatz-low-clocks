import Collatz.Community.Ledger.PureCanonicalPumpStart

namespace CollatzConjecture.PureCanonicalPumpEveryMod729
open PureCanonicalPumpStart TriplingNineStackedThree
open private seedBounds dyadicBank from Collatz.Community.Ledger.PureMergedTariffPeriod

set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

private theorem centerBound : ∀ r : Fin 729,
    (PureSingleOddPumpRows.row r).u≤6*(PureSingleOddPumpRows.row r).w := by
  decide +kernel

theorem allGrades (r : Fin 729) (M n : ℕ) (hm : 0<M)
    (budget : M*(2:ℕ)^n ≤ 4*(3:ℕ)^n) :
    ∃ first period : ℕ, 0<period ∧ period≤3^(28+n) ∧ first<period ∧ ∀ v : ℕ, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%729=r.val ∧ 0<C ∧ M*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let e := PureSingleOddPumpRows.row r
  obtain ⟨valid, depth, seed⟩ := PureSingleOddPumpRows.verified r
  obtain ⟨grade, oneClock, oneOdd, exponentBound⟩ := PureSingleOddPumpRows.shape r
  have bBound := (seedBounds r).1
  have uBound := centerBound r
  have congruence : Nat.ModEq (9*3^6) ((2:ℕ)^(812+e.d+66*e.first)) e.b := by
    change (2:ℕ)^(812+e.d+66*e.first)%6561=e.b%6561
    rwa [←Nat.powMod_def]
  have clockEq : e.clock = 1 := oneClock
  have oddEq : e.odd = 1 := oneOdd
  have budget' : M*(2:ℕ)^(e.clock*n) ≤ 4*3^(e.odd*n) := by
    rw [clockEq, oddEq, one_mul]
    exact budget
  have maximumDenominator : e.m≤510 := by
    change e.m≤28 at exponentBound
    omega
  obtain ⟨first,firstUpper,witnesses⟩ :=
    progressionCanonical e valid 6 depth congruence M n hm budget' bBound uBound
      maximumDenominator clockEq oddEq (dyadicBank r)
  let period := (3:ℕ)^(e.m+e.odd*n)
  refine ⟨first, period, by dsimp [period]; positivity, ?_, firstUpper, ?_⟩
  · change (3:ℕ)^(e.m+e.odd*n) ≤ 3^(28+n)
    apply Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
    rw [oddEq, one_mul]
    change e.m ≤ 28 at exponentBound
    omega
  · intro v
    obtain ⟨C, grade_eq, rest⟩ := witnesses v
    change (first+period*v)%729=e.first%729 at grade_eq
    exact ⟨C, grade_eq.trans (by rw [grade, Nat.mod_eq_of_lt r.isLt]), rest⟩

#print axioms allGrades
end CollatzConjecture.PureCanonicalPumpEveryMod729
