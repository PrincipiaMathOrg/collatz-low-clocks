import Collatz.Ledger.PowerGate504Fast
import Collatz.Ledger.PowerGate504AOwners
import Collatz.Ledger.PowerGate504Binary

/-!
# Checked ternary paths for A

Keep the physical caller of the binary reduction. Each helper has
a receipt, and the eight-step verifier checks the complete path
at the same caller with its actual price.
-/
namespace CollatzConjecture.PowerGate504ABase
open PowerGate504Demand (A G InChart)
open PowerGate504Binary (line addr)
open PowerGate504AOwners (book)
open PowerGate504Fast (test fromWords)
open PowerThreadNeighbours (Good Holds)
open PowerThreadProof (Tree)

theorem good : Good line := by
  intro u
  rw [addr]
  exact ⟨by unfold A G; omega, PowerGate504Demand.clear (by unfold InChart A G; omega)⟩

theorem part {r m : ℕ} (t : Tree) (valid : test (fromWords book) line 21 r m t = true) :
    Holds line r m := PowerGate504Fast.part good book t valid

#print axioms good
#print axioms part
end CollatzConjecture.PowerGate504ABase
