import Collatz.Community.Ledger.Row314ShieldOwnOneFee
import Collatz.Community.Ledger.Row314ShieldPeriodOriginal
namespace CollatzConjecture.Row314ShieldOwnPeriod
open Row314ShieldPeriodData (ownCut ownP)
open Row314ShieldPeriodOriginal (every_lift)
open Row314ShieldOriginalLookup (check check_iff)
open Row314ShieldOwnOneFee (rate)

theorem rate_period (b k : ℕ) (large : ownCut ≤ b) : rate (b+ownP*k)=rate b := by
  have boolean : check (b+ownP*k)=check b := by
    apply Bool.eq_iff_iff.mpr
    exact (check_iff _).trans ((every_lift b k large).symm.trans (check_iff b).symm)
  have moduli : ownP%419904=0 := by decide +kernel
  have congruence : (b+ownP*k)%419904=b%419904 := by simp [Nat.add_mod,Nat.mul_mod,moduli]
  simp only [rate,boolean,congruence]

theorem original (b k : ℕ) (one : b%576=82) (large : ownCut ≤ b) :
    Row314TwoFamilyIndependentPointed.fee (b+ownP*k)=Row314TwoFamilyIndependentPointed.fee b := by
  have m : ownP%576=0 := by decide +kernel
  have next : (b+ownP*k)%576=82 := by simp [Nat.add_mod,Nat.mul_mod,m,one]
  rw [Row314ShieldOwnOneFee.original _ next,Row314ShieldOwnOneFee.original b one,rate_period b k large]

#print axioms rate_period
#print axioms original
end CollatzConjecture.Row314ShieldOwnPeriod
