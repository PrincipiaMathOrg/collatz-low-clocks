import Collatz.Community.Ledger.Row314FourPhaseParent

namespace CollatzConjecture.Row314Four81SixSources
open Row314Common13Original (SignedRow rows)
open Row314Common13Phases (rawBuyer modulus)
open Row314Common13NativePorts (exact31 exact32 exact33 common34)
open Row314CommonFourModNine (native29)
open Row314RunOneSourceOriginalClient (Witness)
open Row314FourPhaseParent (Funded four81 four81_original)

structure Sources : Prop where
  even : ∀ k, Witness (native29 (2+81*k))
  thirty : ∀ k, Witness (Row314Exact30OriginalClient.source (61+81*k))
  thirtyOne : ∀ k, Witness (exact31 (10+81*k))
  thirtyTwo : ∀ k, Witness (exact32 (66+81*k))
  thirtyThree : ∀ k, Witness (exact33 (12+81*k))
  upper : ∀ k, Witness (common34 (53+81*k))

theorem shared (s : Sources) (n : Nat) :
    Witness (Row314Shared32Original.source (51+81*n)) := by
  by_cases odd : n % 2 = 1
  · have eqn : Row314Shared32Original.source (51+81*n) = exact32 (66+81*(n/2)) := by
      unfold Row314Shared32Original.source exact32
      omega
    rw [eqn]
    exact s.thirtyTwo (n/2)
  by_cases zero : n % 4 = 0
  · have eqn : Row314Shared32Original.source (51+81*n) = exact33 (12+81*(n/4)) := by
      unfold Row314Shared32Original.source exact33
      omega
    rw [eqn]
    exact s.thirtyThree (n/4)
  · have eqn : Row314Shared32Original.source (51+81*n) = common34 (53+81*(n/4)) := by
      unfold Row314Shared32Original.source common34
      omega
    rw [eqn]
    exact s.upper (n/4)

theorem funded (s : Sources) : Funded four81 := by
  constructor
  intro phase k
  cases phase with
  | even => exact s.even k
  | three => exact s.thirty k
  | five => exact s.thirtyOne k
  | one => exact shared s k

theorem original (s : Sources) (row : SignedRow) (member : row ∈ rows) (k : Nat)
    (selected : k % modulus = row.first → (row.offset+row.stride*(k/modulus)) % 81 = 4)
    {P : Nat → Prop} (invariant : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) :=
  four81_original (funded s) row member k selected invariant prior

#print axioms shared
#print axioms funded
#print axioms original
end CollatzConjecture.Row314Four81SixSources
