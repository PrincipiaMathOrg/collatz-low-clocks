import Collatz.Ledger.PowerGate504Fast
import Collatz.Ledger.PowerDirectOwners
import Collatz.Ledger.PowerDirectMask

/-!
# Verified path rules on the three largest direct inputs

Use the physical parameter and the exact clock at each source. The
congruence proof supplies the discount exclusion on the entire source.
-/
namespace CollatzConjecture.PowerDirectBase
open ThreeHeightSixGateCertificates (Form value)
open PowerThreadProof (Tree)
open PowerThreadNeighbours (Good Holds)
open PowerDirectOwners (book)
open PowerGate504Fast (test fromWords)

namespace R41
def line : Form := ⟨189640977565330,95105071448064⟩

theorem good : Good line := by
  intro t
  exact ⟨by unfold line value; dsimp; omega, PowerDirectMask.clear41 t⟩

theorem part {r m : ℕ} (tree : Tree)
    (valid : test (fromWords book) line 29 r m tree=true) : Holds line r m :=
  PowerGate504Fast.part good book tree valid

#print axioms good
#print axioms part
end R41

namespace R42
def line : Form := ⟨853384399043986,427972821516288⟩

theorem good : Good line := by
  intro t
  exact ⟨by unfold line value; dsimp; omega, PowerDirectMask.clear42 t⟩

theorem part {r m : ℕ} (tree : Tree)
    (valid : test (fromWords book) line 28 r m tree=true) : Holds line r m :=
  PowerGate504Fast.part good book tree valid

#print axioms good
#print axioms part
end R42

namespace R43
def line : Form := ⟨1517127820522642,760840571584512⟩

theorem good : Good line := by
  intro t
  exact ⟨by unfold line value; dsimp; omega, PowerDirectMask.clear43 t⟩

theorem part {r m : ℕ} (tree : Tree)
    (valid : test (fromWords book) line 32 r m tree=true) : Holds line r m :=
  PowerGate504Fast.part good book tree valid

#print axioms good
#print axioms part
end R43

end CollatzConjecture.PowerDirectBase
