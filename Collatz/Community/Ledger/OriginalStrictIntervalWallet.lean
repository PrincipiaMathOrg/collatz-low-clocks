import Collatz.Community.Ledger.OriginalStrictIntervalSample
import Collatz.Community.Ledger.OriginalShieldFreshCash
import Collatz.Community.Ledger.OriginalEvenIntervalPrice
namespace CollatzConjecture.OriginalStrictIntervalWallet
open OriginalStrictIntervalSample (b index x y)
open OriginalEvenIntervalPrice (multiplier actualRate)
open HeavyLockOriginalPrice (cost Mark)
open HeavyLockShieldWitness (q buyer)
set_option exponentiation.threshold 8192
private theorem deep : 4096 ∣ 940+6561*q index := by
  exact dvd_trans (by decide +kernel : 4096 ∣ 65536) OriginalStrictIntervalSample.depth.1
theorem shields : Row314TwoFamilyIndependentFootprints.Shield b ∧
    HeavyLockOneFloorFilter.covered b=false ∧
    ∀ r∈HeavyLockFloorBook.plates, ¬HeavyLockFloorBook.Hit r index :=
  ⟨HeavyLockShieldWitness.shield index,OriginalShieldFreshCash.clear (t:=index) ⟨_,rfl⟩⟩
theorem old_price (extra : ℕ→Prop) : cost extra b=multiplier*(2^30*b) :=
  HeavyLockOriginalPrice.price extra deep
theorem no_mark (extra : ℕ→Prop) : ¬Mark extra b := HeavyLockOriginalPrice.unmarked deep
def last (n : ℕ) := 10+288*((196609*n-11)/288)
theorem fees (extra : ℕ→Prop) : cost extra b<2^4096 ∧ actualRate*last (max x y)<cost extra b := by
  rw [old_price];decide +kernel
theorem paths : Row314SmallerTransfers.Meets b x ∧ Row314SmallerTransfers.Meets (9*b-1) y :=
  ⟨⟨9017,0,OriginalStrictIntervalSample.lo⟩,⟨8055,0,OriginalStrictIntervalSample.hi⟩⟩
#print axioms shields
#print axioms old_price
#print axioms fees
#print axioms paths
end CollatzConjecture.OriginalStrictIntervalWallet
