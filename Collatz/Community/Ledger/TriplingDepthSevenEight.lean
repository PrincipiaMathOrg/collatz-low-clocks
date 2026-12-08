import Collatz.Community.Ledger.TriplingClockEightTransport
import Collatz.Community.Ledger.TriplingDepthSevenEightChecks
import Collatz.Community.Ledger.TriplingDepthSevenIntervalBank

/-! All physical clock-eight comparisons at the capped depth-seven rank. -/
namespace CollatzConjecture.TriplingDepthSevenEight
/-- A single instance preserves the original wallets, checks the route certificates at the proposed
price and retains the direct symbolic helper bounds. -/
def wallet {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) :
    TriplingClockEightTransport.Wallet base where
  V := TriplingDepthSevenPriceBank.rank base
  rule := TriplingDepthSevenPriceBank.rule
  cert := certified
  price := TriplingDepthSevenPriceBank.prices hb
  floor n := (TriplingClockSevenFourthPriceBank.extends_rank base n).trans
    (TriplingDepthSevenPriceBank.extends_rank base n)
  direct n site := by
    rw [TriplingDepthSevenPriceBank.off base (by omega),
      TriplingClockSevenFourthPriceBank.off base (by omega)]
  pay hp below pos cost := TriplingDepthSevenIntervalBank.initial_interval hp
    (TriplingDepthSevenPriceBank.prices hb) below pos cost

theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (2^d*u)) :
    P (2^d*u)↔P (9*(2^d*u)-1) :=
  TriplingClockEightTransport.agreement (wallet hb) hp hb odd adm ph shape below

#print axioms agreement
end CollatzConjecture.TriplingDepthSevenEight
