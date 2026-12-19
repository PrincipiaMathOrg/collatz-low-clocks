import Collatz.Ledger.PowerGate504Fast
import Collatz.Ledger.PowerFortyOwners
import Collatz.Ledger.PowerDirectMask

/-!
# Verified path rules on the physical progression of ray 40

Use the physical parameter and the exact clock at each source. The
congruence proof supplies the discount exclusion on the entire source.
-/
namespace CollatzConjecture.PowerFortyBase
open ThreeHeightSixGateCertificates (Form value)
open PowerThreadProof (Tree)
open PowerThreadNeighbours (Good Holds)
open PowerFortyOwners (book)
open PowerGate504Fast (test fromWords)

namespace R40
def line : Form := ⟨27023769890578,21134460321792⟩

theorem good : Good line := by
  intro t
  exact ⟨by unfold line value; dsimp; omega, PowerDirectMask.clear40 t⟩

theorem part {r m : ℕ} (tree : Tree)
    (valid : test (fromWords book) line 30 r m tree=true) : Holds line r m :=
  PowerGate504Fast.part good book tree valid

#print axioms good
#print axioms part
end R40

end CollatzConjecture.PowerFortyBase
