import Collatz.Community.Ledger.Row314ShieldOriginalLookup
import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
namespace CollatzConjecture.Row314ShieldOwnOneFee
open Row314ShieldOriginalLookup (check check_iff)

/-- Executable own-one tariff, including the protected original 729-entry grade table. -/
def rate (b : ℕ) : ℕ :=
  if check b then 2^30 else
    2^(96+32*min 15 (Row314OwnOneFullGradeTable.grade (((b%419904)-82)/576)))

theorem original (b : ℕ) (one : b%576=82) :
    Row314TwoFamilyIndependentPointed.fee b = rate b := by
  classical
  have off : b%4608≠946 := by omega
  unfold Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyPrice.price
    Row314FlexiblePrice.price rate
  by_cases h : check b=true
  · have yes := (check_iff b).mp h
    simp [off,one,h,yes,Row314FootRank.low]
  · have no := fun hs => h ((check_iff b).mpr hs)
    have factor_value (k : ℕ) :
        Row314FootRank.factor k = 2^(96+32*min 15 k) := rfl
    have index_value (j : ℕ) : Row314FootRank.idx j = ((j%419904)-82)/576 := rfl
    simp [off,one,h,factor_value,index_value]
    exact fun hs => False.elim (no hs)

#print axioms original
end CollatzConjecture.Row314ShieldOwnOneFee
