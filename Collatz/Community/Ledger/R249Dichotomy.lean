import Mathlib.Tactic

/-!
# R249 prepaid/crossed dichotomy (abstract form)

Part `lean-422083e8ede8`.  Merger-class facts (`previous c ≤
previous B`, transport, meets) are explicit hypotheses; the
dichotomy is: `old c < old B` gives the crossed/square branch,
otherwise the prepaid branch.  Density arithmetic for
`7679/262144` included.
-/

namespace CollatzConjecture.R249Dichotomy

/-- Abstract crossed branch predicate. -/
def Crossed (old : ℕ → ℕ) (c B : ℕ) (Meets : ℕ → ℕ → Prop) : Prop :=
  old c < old B ∧ Meets B c

/-- Abstract prepaid branch predicate. -/
def Prepaid (old rank : ℕ → ℕ) (c B : ℕ)
    (Transport : Prop) : Prop :=
  ¬ old c < old B ∧ rank c < rank B ∧ Transport

/-- The dichotomy: given transport and rank drop, either the
crossed branch (old-cheaper) or the prepaid branch holds. -/
theorem dichotomy {old rank : ℕ → ℕ} {c B : ℕ}
    {Meets : ℕ → ℕ → Prop} {Transport : Prop}
    (hmeets : Meets B c) (hrank : rank c < rank B)
    (htrans : Transport) :
    Crossed old c B Meets ∨ Prepaid old rank c B Transport := by
  by_cases h : old c < old B
  · exact Or.inl ⟨h, hmeets⟩
  · exact Or.inr ⟨h, hrank, htrans⟩

/-- Source-empty consequence: if Source requires neither branch,
the merger class contains no Source point. -/
theorem source_empty {old rank : ℕ → ℕ} {c B : ℕ}
    {Meets : ℕ → ℕ → Prop} {Transport Source : Prop}
    (hmeets : Meets B c) (hrank : rank c < rank B)
    (htrans : Transport)
    (hsource : Source →
      ¬ Crossed old c B Meets ∧ ¬ Prepaid old rank c B Transport) :
    ¬ Source := by
  intro hs
  obtain ⟨h1, h2⟩ := hsource hs
  rcases dichotomy hmeets hrank htrans with h | h
  · exact h1 h
  · exact h2 h

/-- Merger union density arithmetic. -/
theorem density : (7679 : ℚ) / 262144 < 1 / 34 := by norm_num

theorem density_pos : (0 : ℚ) < 7679 / 262144 := by norm_num

theorem complement_density :
    1 - (7679 : ℚ) / 262144 = 254465 / 262144 := by norm_num

#print axioms dichotomy
#print axioms source_empty
#print axioms density

end CollatzConjecture.R249Dichotomy
