import Collatz.Community.Ledger.Row224HeightThreePageA
import Collatz.Community.Ledger.Row224HeightThreePageB
import Collatz.Community.Ledger.Row224HeightThreePageC
import Collatz.Community.Ledger.Row224HeightThreePageD
import Collatz.Community.Ledger.Row224HeightThreePageE
import Collatz.Community.Ledger.Row224HeightThreePageF
import Collatz.Community.Ledger.Row224HeightThreePageG

namespace CollatzConjecture.Row224HeightThreeTable
open Row224HeightThreeDAG Row224HeightThreeIndex
abbrev table : Array Node := prefix53

theorem table_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    PaidPrefix P table := by
  have empty : PaidPrefix P prefix0 := by intro i n h; simp [prefix0] at h
  exact Row224HeightThreePageG.advance inv (Row224HeightThreePageF.advance inv (Row224HeightThreePageE.advance inv (Row224HeightThreePageD.advance inv (Row224HeightThreePageC.advance inv (Row224HeightThreePageB.advance inv (Row224HeightThreePageA.advance inv empty))))))

#print axioms table_paid
end CollatzConjecture.Row224HeightThreeTable
