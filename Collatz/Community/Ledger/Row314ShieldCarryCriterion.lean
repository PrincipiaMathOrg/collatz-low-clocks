import Collatz.Community.Ledger.Row314FiniteShield
import Collatz.Community.Ledger.Row314CarrySixOldSeed

namespace CollatzConjecture.Row314ShieldCarryCriterion
open Row314FiniteShield (predecessor)
open Row314CarrySix (Edge)
open Row314ConditionalInterior (Transition)

private theorem direct_one {c : ℕ} (h : Row314RepriceLower.DirectImages c) : c%576=82 := by
  cases h <;> omega

private theorem old_one {c : ℕ} (h : Row314RebookedFootprints.Shield c) : c%576=82 := by
  cases h with
  | seed hs =>
    rcases hs with low | wide | direct
    · exact low.1
    · exact wide.1
    · exact direct_one direct
  | next _ edge => exact edge.1

def seed (R : ℕ → Prop) (c : ℕ) : Prop :=
  c%576=82 ∧ (Row314RepriceLower.DirectImages c ∨ ∃ b,R b ∧ Edge b c)

theorem seed_iff (R : ℕ → Prop) (c : ℕ) : Row314FiniteShield.seed R c ↔ seed R c := by
  constructor
  · rintro ⟨h,reasons⟩
    exact ⟨old_one ((Row314FiniteShield.old_iff c).mpr h), reasons⟩
  · rintro ⟨one,reasons⟩
    refine ⟨(Row314FiniteShield.old_iff c).mp ?_,reasons⟩
    rcases reasons with direct | ⟨b,h,edge⟩
    · exact .seed (Or.inr (Or.inr direct))
    · exact .seed (Row314CarrySixOldSeed.edge_seed edge one)

theorem shield_iff (R : ℕ → Prop) (c : ℕ) :
    Row314CarrySixShield.Shield R c ↔ seed R c ∨ (seed R (predecessor c) ∧ Transition (predecessor c) c) := by
  rw [Row314FiniteShield.shield_iff]
  simp only [Row314FiniteShield.layer,seed_iff]

#print axioms seed_iff
#print axioms shield_iff
end CollatzConjecture.Row314ShieldCarryCriterion
