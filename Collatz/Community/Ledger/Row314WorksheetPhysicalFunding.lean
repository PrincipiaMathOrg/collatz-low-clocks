import Collatz.Community.Ledger.Row314WorksheetSourcePhase
import Collatz.Community.Ledger.Row314CrestSignatureModel

namespace CollatzConjecture.Row314WorksheetPhysicalFunding

open Row314RunOneSourceOriginalClient (Witness)
open Row314WorksheetSourcePhase (Original sourceIndex domain excluded)

/-- The positive heads after 24 shortcut steps, shifted by one for the crest test. -/
abbrev lower (s : ℕ) := 107049618 + 3^18*s
abbrev upper (s : ℕ) := 234117510858 + 3^25*s
abbrev issuer (s : ℕ) := 273737926450 + 990677827584*s
abbrev commonIssuer (v : ℕ) := 39920627478251314 + 64925062108545024*v

noncomputable def signSlot (s : ℕ) : ℕ :=
  (if Row314CrestSignatureModel.minus (lower s) then 2 else 0) +
  (if Row314CrestSignatureModel.minus (upper s) then 1 else 0)

def Outstanding (raw : ℕ → ℕ) (common : ℕ → Bool) (s : ℕ) : Prop :=
  (raw (s % 3^15)).testBit (signSlot s) = false ∧
  (s % 65536 = 40296 → common ((s / 65536) % 3^15) = false)

/-- A physical source witness pays the actual buyer on its only marking progression. -/
theorem original_of_source (s : ℕ) (paid : Witness (issuer s))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) : Original P (sourceIndex s) := by
  intro prior
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*s) _ inv prior
  intro h t addr mark
  have same : s=t := by omega
  subst t
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock s) paid

/-- Both finite tables must fund their selected original source and its two actual contacts. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (raw : ℕ → ℕ) (common : ℕ → Bool)
    (rawPaid : ∀ s, (raw (s % 3^15)).testBit (signSlot s) = true → Witness (issuer s))
    (commonPaid : ∀ v, common (v % 3^15) = true → Witness (commonIssuer v)) :
    (∀ s, s % 524288 ∉ excluded → Original P (sourceIndex s)) ↔
    (∀ s, s % 524288 ∉ excluded → Outstanding raw common s → Original P (sourceIndex s)) := by
  constructor
  · intro all s active _
    exact all s active
  · intro rest s active
    cases rawBit : (raw (s % 3^15)).testBit (signSlot s) with
    | true => exact original_of_source s (rawPaid s rawBit) inv
    | false =>
      by_cases bin : s % 65536 = 40296
      · cases coarse : common ((s/65536) % 3^15) with
        | false => exact rest s active ⟨rawBit,fun _ => coarse⟩
        | true =>
          have split := Nat.mod_add_div s 65536
          rw [bin] at split
          have natural : issuer s = commonIssuer (s/65536) := by
            unfold issuer commonIssuer
            omega
          have paid := commonPaid (s/65536) coarse
          rw [← natural] at paid
          exact original_of_source s paid inv
      · exact rest s active ⟨rawBit,fun impossible => False.elim (bin impossible)⟩

#print axioms original_of_source
#print axioms remaining_iff
end CollatzConjecture.Row314WorksheetPhysicalFunding
