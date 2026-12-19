import Collatz.Community.Ledger.Row314Cell27Middle
import Collatz.Community.Ledger.Row314DirectChainCut

namespace CollatzConjecture.Row314Cell27Chain
open AffineHelperChain (Chain)
open Row314Cell27TwoFloor (caller first second index)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

/-- Both helpers are traversed from the upper arm to the lower arm. -/
def certificate : Chain :=
  ⟨caller, 566, [⟨first, true, 419, 149⟩, ⟨second, true, 318, 317⟩], 295⟩

theorem valid : certificate.Valid := by decide +kernel

theorem small : certificate.Small := by decide +kernel

theorem registered : Row314DirectChainCut.Hops certificate = true ∧
    Row314DirectChainCut.Caller certificate = true := by
  constructor <;> decide +kernel

theorem singleton_good : Row314DirectChainCut.Good [certificate] := by
  intro c hc
  have eq : c = certificate := by simpa using hc
  subst c
  exact ⟨valid, small, registered.1, registered.2⟩

theorem selected (z : ℕ) : Row314DirectChainCut.Selected [certificate] (index z) :=
  ⟨certificate, by simp, z, (Row314Cell27TwoFloor.caller_index z).symm⟩

#print axioms registered
#print axioms singleton_good
#print axioms selected
end CollatzConjecture.Row314Cell27Chain
