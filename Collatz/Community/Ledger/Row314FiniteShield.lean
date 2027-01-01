import Collatz.Community.Ledger.Row314InteriorNoTwo
import Collatz.Community.Ledger.Row314CarrySixShield

namespace CollatzConjecture.Row314FiniteShield
open Row314ConditionalInterior (Transition)

def predecessor (c : ℕ) : ℕ := (16*c+2)/9

theorem predecessor_eq {b c : ℕ} (h : Transition b c) : predecessor c = b := by
  have rel := (Row314InteriorNoTwo.classify h).1
  unfold predecessor
  omega

def oldLayer (c : ℕ) : Prop := Row314RebookedFootprints.Seed c ∨
  (Row314RebookedFootprints.Seed (predecessor c) ∧ Transition (predecessor c) c)

theorem old_iff (c : ℕ) : Row314RebookedFootprints.Shield c ↔ oldLayer c := by
  constructor
  · intro h
    cases h with
    | seed hs => exact Or.inl hs
    | next prev last =>
      cases prev with
      | seed hs => exact Or.inr ⟨(predecessor_eq last).symm ▸ hs, (predecessor_eq last).symm ▸ last⟩
      | next _ earlier => exact False.elim (Row314InteriorNoTwo.no_two earlier last)
  · rintro (hs | ⟨hs,h⟩)
    · exact .seed hs
    · exact .next (.seed hs) h

def seed (R : ℕ → Prop) (c : ℕ) : Prop := oldLayer c ∧
  (Row314RepriceLower.DirectImages c ∨ ∃ b, R b ∧ Row314CarrySix.Edge b c)

def layer (R : ℕ → Prop) (c : ℕ) : Prop := seed R c ∨
  (seed R (predecessor c) ∧ Transition (predecessor c) c)

theorem shield_iff (R : ℕ → Prop) (c : ℕ) :
    Row314CarrySixShield.Shield R c ↔ layer R c := by
  constructor
  · intro h
    cases h with
    | seed old why => exact Or.inl ⟨(old_iff _).mp old,why⟩
    | next prev last =>
      cases prev with
      | seed old why =>
        exact Or.inr ⟨(predecessor_eq last).symm ▸ (show seed R _ from ⟨(old_iff _).mp old,why⟩),
          (predecessor_eq last).symm ▸ last⟩
      | next _ earlier => exact False.elim (Row314InteriorNoTwo.no_two earlier last)
  · rintro (⟨hold,why⟩ | ⟨⟨hold,why⟩,last⟩)
    · exact .seed ((old_iff _).mpr hold) why
    · exact .next (.seed ((old_iff _).mpr hold) why) last

theorem old_seed_of_outgoing {b c : ℕ} (shield : Row314RebookedFootprints.Shield b)
    (next : Transition b c) : Row314RebookedFootprints.Seed b := by
  rcases (old_iff _).mp shield with old | ⟨_,first⟩
  · exact old
  · exact False.elim (Row314InteriorNoTwo.no_two first next)


theorem shield_eq (R : ℕ → Prop) : Row314CarrySixShield.Shield R = layer R :=
  funext (fun c => propext (shield_iff R c))

#print axioms old_iff
#print axioms shield_iff
#print axioms shield_eq
end CollatzConjecture.Row314FiniteShield
