import Collatz.Community.Ledger.Row314FourPhaseParent

namespace CollatzConjecture.Row314CommonPaidParents

open Row314FourPhaseParent (Phase Parent Funded start stride source on_issuer)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (SignedRow rows)
open Row314Common13Phases (rawBuyer modulus)

/-- Certify an original source coordinate with a modular affine identity and a gcd. -/
def valid (p : Parent) (s : Phase) : Prop :=
  p.native s < p.period ∧ p.period.Coprime (stride s) ∧
    (start s + stride s * p.native s) % p.period = p.word

instance (p : Parent) (s : Phase) : Decidable (valid p s) := by
  unfold valid
  infer_instance

theorem correct (p : Parent) (s : Phase) (h : valid p s) : p.correct s := by
  obtain ⟨small, coprime, target⟩ := h
  intro k hit
  have combined : Nat.ModEq p.period (start s + stride s * k.val)
      (start s + stride s * p.native s) := hit.trans target.symm
  have cancelled : Nat.ModEq p.period (stride s * k.val) (stride s * p.native s) := by
    exact?
  have residue := Nat.ModEq.cancel_left_of_coprime coprime cancelled
  change k.val % p.period = p.native s % p.period at residue
  simpa only [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt small] using residue

/-- The two exceptional rows need funding only on this progression. -/
theorem original (p : Parent) (chart : ∀ s, valid p s)
    (lo : ∀ j, Witness (source .even (p.native .even + p.period*j)))
    (hi : ∀ j, Witness (source .five (p.native .five + p.period*j)))
    (thirty : ∀ t, Witness (Row314Exact30OriginalClient.source t))
    (upper : ∀ t, Witness (Row314Shared32Original.source t))
    (row : SignedRow) (member : row ∈ rows) (k : Nat)
    (hit : k % modulus = row.first →
      (row.offset + row.stride * (k / modulus)) % p.period = p.word)
    {P : Nat → Prop} (invariant : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  have positive := Nat.zero_lt_of_lt (chart .even).1
  have paid : Funded p := by
    constructor
    intro s n
    cases s with
    | even => exact lo n
    | three => exact thirty _
    | five => exact hi n
    | one => exact upper _
  exact Row314Common13Phases.raw row member k
    (fun h => on_issuer p positive (fun s => correct p s (chart s)) paid _ (hit h))
    invariant prior

#print axioms correct
#print axioms original
end CollatzConjecture.Row314CommonPaidParents
