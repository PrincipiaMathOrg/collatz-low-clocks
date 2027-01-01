import Collatz.Community.Ledger.Row314Common13Upper32FiveChildren
import Collatz.Community.Ledger.Row314Common13Common34ShortTrit729_233
import Collatz.Community.Ledger.Row314Common13UpperRowTransfer
import Collatz.Community.Ledger.Row314Common13Common34Route

namespace CollatzConjecture.Row314Common13Upper32AllOriginal
open Row314Common13Original (rows SignedRow)
open Row314Common13Phases (modulus rawBuyer)
open Row314Common13Common34Short

theorem funded (n : ℕ) : Row314RunOneSourceOriginalClient.Witness
    (Row314Common13NativePorts.common34 (71+81*n)) :=
  Row314Common13Common34Route.of_remaining part71_729 part233_729 part314_729
    part476_729 part557_729 part638_729 n

theorem raw (row : SignedRow) (mem : row ∈ rows) (hi : 34≤row.ell) (k : ℕ)
    (on : k%modulus=row.first → (row.offset+row.stride*(k/modulus))%81=13)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) :=
  Row314Common13UpperRowTransfer.raw13 funded row mem hi k on inv below
#print axioms funded
#print axioms raw
end CollatzConjecture.Row314Common13Upper32AllOriginal
