import Collatz.Community.Ledger.TriplingClockNineDepthFour
import Collatz.Community.Ledger.TriplingClockNineWeakAdjacent

/-! At the weak-profile price rank, every clock-nine parent outside exponent
three is resolved. The remaining comparison is at the original cofactor. -/
namespace CollatzConjecture.TriplingClockNineWeakTwoForms
open TriplingClockNineWeakPriceBank
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem checked : TriplingClockNineDepthFour.Checks rule := by decide +kernel

private theorem two_price {base : ℕ → ℕ} (n : ℕ) (two : n%4=2) :
    rank base n≤TriplingClockElevenPriceBank.rank base n := by
  rw [rank_eq_of_off base (by omega),TriplingClockTenPolePriceBank.rank_eq_of_even base
    (Nat.even_iff.mpr (by omega))]

/-- The physical parent comparison reduces exactly to cofactor tripling
at exponent three. All other exponents are covered under the same Below. -/
theorem clock_nine_iff_tripling {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+512*v) (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (D=3 → (P (3*v) ↔ P v)) := by
  have both := TriplingClockNineDepthFour.clock_nine_via hp hb (prices hb) checked two_price
    (initial_interval hp (prices hb)) odd adm phase shape
    ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans (bounds hb _).1))
    (fun h => ((masked_budget base _ h).trans (TriplingClockTenPolePriceBank.extends_rank base _)).trans (extends_rank base _)) below
  rw [both]
  exact ⟨And.left,fun t => ⟨t,fun r =>
    TriplingClockNineWeakAdjacent.agreement hp hb odd adm phase r shape below⟩⟩

#print axioms clock_nine_iff_tripling
end CollatzConjecture.TriplingClockNineWeakTwoForms
