import Collatz.Community.Ledger.Row314CommonPaidParents

namespace CollatzConjecture.Row314CommonNativeJointOriginalChart
open Row314FourPhaseParent (Parent Phase source)
open Row314Common13Original (issuer SignedRow rows)
open Row314Common13Phases (rawBuyer modulus)
open Row314RunOneSourceOriginalClient (Witness)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Every source index with this ternary residue has its original witness. -/
def On (r : Nat) : Prop := ∀ v : Nat, v % 14348907 = r → Witness (issuer v)

theorem at_chart (p : Parent) (period : p.period = 14348907) (valid : ∀ s, Row314CommonPaidParents.valid p s)
    (even : ∀ n, Witness (source .even (p.zeroWord+p.period*n)))
    (three : ∀ n, Witness (source .three (p.threeWord+p.period*n)))
    (five : ∀ n, Witness (source .five (p.fiveWord+p.period*n)))
    (one : ∀ n, Witness (source .one (p.oneWord+p.period*n))) : On p.word := by
  intro v hit
  apply Row314FourPhaseParent.on_issuer p (by omega) (fun s => Row314CommonPaidParents.correct p s (valid s))
  · constructor
    intro s n
    cases s with
    | even => exact even n
    | three => exact three n
    | five => exact five n
    | one => exact one n
  · simpa only [period] using hit

theorem original_of (residues : List Nat) (funded : ∀ r ∈ residues, On r)
    (row : SignedRow) (member : row ∈ rows) (k : Nat)
    (on : k % modulus = row.first → (row.offset+row.stride*(k/modulus)) % 14348907 ∈ residues)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) :=
  Row314Common13Phases.raw row member k (fun h => funded _ (on h) _ rfl) inv prior

end CollatzConjecture.Row314CommonNativeJointOriginalChart
#print axioms CollatzConjecture.Row314CommonNativeJointOriginalChart.at_chart
#print axioms CollatzConjecture.Row314CommonNativeJointOriginalChart.original_of
