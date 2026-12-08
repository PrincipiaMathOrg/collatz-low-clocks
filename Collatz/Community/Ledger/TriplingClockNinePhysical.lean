import Collatz.Community.Ledger.TriplingClockNineSignedThird
import Collatz.Community.Ledger.TriplingClockNineRepairedRoutes
import Collatz.Community.Ledger.TriplingClockNineZeroTripling

/-! Agreement at every admitted physical clock-nine parent under the
clock-nine price rank, using only comparisons below the original parent. -/
namespace CollatzConjecture.TriplingClockNinePhysical
open TriplingClockNineZeroPriceBank
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem paired : TriplingClockNineDepthFour.Checks rule := by decide +kernel
private theorem signed : TriplingClockNineSignedThird.Checks rule := by decide +kernel

private theorem two_price {base : ℕ → ℕ} (n : ℕ) (two : n%4=2) :
    rank base n≤TriplingClockElevenPriceBank.rank base n := by
  rw [rank_eq_of_off base (by omega),TriplingClockNineWeakPriceBank.rank_eq_of_off base (by omega),
    TriplingClockTenPolePriceBank.rank_eq_of_even base (Nat.even_iff.mpr (by omega))]

/-- Every clock-nine parent, at every depth and either physical exponent. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+512*v) (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (bounds hb _).1)
  apply (TriplingClockNineDepthFour.clock_nine_via hp hb (prices hb) paired two_price
    (initial_interval hp (prices hb)) odd adm phase shape raw
    (fun h => (((masked_budget base _ h).trans (TriplingClockTenPolePriceBank.extends_rank base _)).trans
      (TriplingClockNineWeakPriceBank.extends_rank base _)).trans (extends_rank base _)) below).mpr
  refine ⟨?_,fun r => TriplingClockNineRepairedRoutes.adjacent hp hb odd adm phase r shape below⟩
  intro d3
  by_cases zero : d=0
  · subst d;subst D
    exact (TriplingClockNineZeroTripling.comparison hp hb odd (by simpa using adm)
      shape (by simpa using below)).symm
  obtain ⟨rfl,rfl⟩ : d=1 ∧ D=3 := by clear * -phase d3 zero;omega
  apply TriplingClockNineRepairedRoutes.tripling_of_center hp hb odd adm shape below
  intro deep
  apply TriplingClockNineSignedThird.paid3v_via hp (prices hb) signed _ adm shape deep raw
      (fun _ p h => initial_interval hp (prices hb) below p h) below
  exact TriplingClockNineSignedThird.middle_of_weak hb
      (fun n h => (rank_eq_of_off base (n:=n) (by clear * -h;omega)).le)

#print axioms agreement
end CollatzConjecture.TriplingClockNinePhysical
