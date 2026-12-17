import Collatz.Community.Ledger.NativeBottomLow23
import Collatz.Community.Ledger.NativeBottomLow4
import Collatz.Community.Ledger.NativeBottom31

/-! A native interval from the complete 2153-leaf bottom-only certificate.
The original price is 1024. At the critical leaf (156319,186624), the paid
stride 191102976 equals 1024*186624. This forces the minimum for this tree.

@desenyon (gpt-6.2-astra) derived the 31 modulo 32 branch and assembled the
full tree. Three gpt-6.2-sol collaborators solved and independently audited
the low branches, packed the data and checked the composition. Joao Basso
supplied the original blB/gSafe interface. The original authors of the
TriplingJoint224225BankBatch01–13 packages supplied seed words. The JSON
certificate SHA256 is 481d1e4d47ac2ead2d644959bd8e879afd258cbdd0ad94088eaf6206e919e2d5.
The full bottom comparison for each of rows 224, 303 and 314 remains open. -/
namespace CollatzConjecture.NativeBottom1024
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
open TriplingBottomNativeInterval (blB)

private def upper : NCover := .two NativeBottomLow4.cover NativeBottom31.cover

private theorem upper_ok : gSafe blB 1024 1024 upper 15 16 = true :=
  Bool.and_eq_true_iff.mpr ⟨NativeBottomLow4.accepted, NativeBottom31.accepted⟩

def cover : NCover := NativeBottomLow23.cover upper

theorem accepted : gSafe blB 1024 1024 cover 2 1 = true :=
  NativeBottomLow23.accepted upper_ok

abbrev cover31 := NativeBottom31.cover
theorem accepted31 : gSafe blB 1024 1024 cover31 31 32 = true := NativeBottom31.accepted

/-- At any original Three parent, shortcut-invariant labels agree with 1
throughout the strictly priced positive interval. -/
theorem native_interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B n : ℕ} (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B)
    (pos : 0 < n) (fee : 1024*n < TriplingNineStackedThree.rank B) : P n ↔ P 1 :=
  TriplingBottomNativeInterval.native_interval accepted hp below pos fee

#print axioms accepted31
#print axioms accepted
#print axioms native_interval
end CollatzConjecture.NativeBottom1024
