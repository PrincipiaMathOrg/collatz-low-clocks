import Collatz.Community.Ledger.Row314Common13Upper32AllOriginal
import Collatz.Community.Ledger.Row314Common13Exact33DirectPackedAll
import Collatz.Community.Ledger.Row314Common13Exact32ShapesAllOriginal

namespace CollatzConjecture.Row314Common13RemainingThree
open Row314Common13Original (SignedRow Span issuer rows)
open Row314Common13NativePorts (exact31)
open Row314Common13Phases (modulus rawBuyer)
open Row314RunOneSourceOriginalClient (Witness)

theorem sector
    (native29 : ∀ j, Witness (issuer (2*(47+81*j))))
    (native30 : ∀ j, Witness (issuer (3+4*(43+81*j))))
    (native31 : ∀ j, Witness (exact31 (1+81*j))) : Span 13 81 :=
  Row314Common13NativePorts.span native29 native30 native31
    Row314Common13Exact32Shapes.complete Row314Common13Exact33Direct.complete
    Row314Common13Upper32AllOriginal.funded

theorem raw
    (native29 : ∀ j, Witness (issuer (2*(47+81*j))))
    (native30 : ∀ j, Witness (issuer (3+4*(43+81*j))))
    (native31 : ∀ j, Witness (exact31 (1+81*j)))
    (row : SignedRow) (mem : row ∈ rows) (k : ℕ)
    (sectorHit : k%modulus=row.first → (row.offset+row.stride*(k/modulus))%81=13)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  apply Row314Common13Phases.raw row mem k _ inv below
  intro phase
  let v := row.offset+row.stride*(k/modulus)
  have reduction : 13+81*(v/81)=v := by
    rw [←show v%81=13 from sectorHit phase]
    exact Nat.mod_add_div _ _
  change Witness (issuer v)
  exact (congrArg (fun x => Witness (issuer x)) reduction).mp (sector native29 native30 native31 (v/81))

#print axioms sector
#print axioms raw
end CollatzConjecture.Row314Common13RemainingThree
