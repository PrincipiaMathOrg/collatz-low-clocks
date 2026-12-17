import Collatz.Community.Ledger.WalletMatchedReturn
namespace CollatzConjecture.WalletStatic101
open WalletWholeCalledExit (Y O)
open WalletMatchedCycles (follow)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1500
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem lower_word : follow 1350851717672992089 257 (-93854732302310502227383550)=(1350851717672992089,120) :=by decide +kernel

theorem upper_word (t:ℕ) : follow 150094635296999121 (257+t) (-93854732452405137524382671)=(-150094635296999121,174+t) :=by
  simpa only [one_mul] using WalletMatchedReturn.periodic
    (by decide +kernel : follow 150094635296999121 257 (-93854732452405137524382671)=(-150094635296999121,174))
    (by decide +kernel : follow 150094635296999121 1 (-150094635296999121)=(-150094635296999121,1)) t


#print axioms lower_word
#print axioms upper_word

end CollatzConjecture.WalletStatic101
