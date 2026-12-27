import Mathlib

/- t = 817 union, staged abstract core (part lean-2d52221441b1).

The two sibling families `t = 817 mod 2048` and
`t = 1841 mod 2048` union to exactly `t = 817 mod 1024`, since
`1841 = 817 + 1024`.  Parametrically,
`(exists z, t = 817 + 2048z) or (exists z, t = 1841 + 2048z)`
iff `exists w, t = 817 + 1024w`, splitting `w` by parity.
Hence any property proved on both sibling families transfers to
the whole union family, and no `t` outside `817 mod 1024` lies
in either sibling family.

NOT established here: the 1413-helper arithmetic replay
(n-da55633d85), RayFortyPaidDoors.b, Below -> Q at original
prices, the rank transfer with guards, and any transfer to
noDivergentOrbit / noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.ResidueUnion817Core

/-- The two sibling residue classes mod 2048 union to the single
class 817 mod 1024. -/
theorem mod_union (t : ℕ) :
    t % 1024 = 817 ↔ t % 2048 = 817 ∨ t % 2048 = 1841 := by
  omega

/-- The sibling classes are disjoint. -/
theorem classes_disjoint (t : ℕ) :
    ¬ (t % 2048 = 817 ∧ t % 2048 = 1841) := by
  omega

/-- Exclusion: outside 817 mod 1024, neither sibling family
applies. -/
theorem excluded_of_ne (t : ℕ) (h : t % 1024 ≠ 817) :
    t % 2048 ≠ 817 ∧ t % 2048 ≠ 1841 := by
  constructor <;> intro ht <;> apply h <;> omega

/-- Parametric form: the union family is exactly
`t = 817 + 1024w`, splitting `w` by parity. -/
theorem param_union (t : ℕ) :
    (∃ z, t = 817 + 2048 * z) ∨ (∃ z, t = 1841 + 2048 * z) ↔
      ∃ w, t = 817 + 1024 * w := by
  constructor
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨2 * z, by ring⟩
    · exact ⟨2 * z + 1, by ring⟩
  · rintro ⟨w, rfl⟩
    rcases Nat.even_or_odd w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact Or.inl ⟨z, by ring⟩
    · exact Or.inr ⟨z, by ring⟩

/-- Support transfer: a property on both sibling families holds
on the whole union family. -/
theorem support_union {P : ℕ → Prop}
    (h817 : ∀ z, P (817 + 2048 * z))
    (h1841 : ∀ z, P (1841 + 2048 * z)) :
    ∀ w, P (817 + 1024 * w) := by
  intro w
  rcases Nat.even_or_odd w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have h : 817 + 1024 * (z + z) = 817 + 2048 * z := by ring
    rw [h]; exact h817 z
  · have h : 817 + 1024 * (2 * z + 1) = 1841 + 2048 * z := by ring
    rw [h]; exact h1841 z

/-- Implication form, as needed for Below -> Q style support:
if the implication holds on both sibling families it holds on
the union. -/
theorem imp_union {A B : ℕ → Prop}
    (h817 : ∀ z, A (817 + 2048 * z) → B (817 + 2048 * z))
    (h1841 : ∀ z, A (1841 + 2048 * z) → B (1841 + 2048 * z)) :
    ∀ w, A (817 + 1024 * w) → B (817 + 1024 * w) :=
  support_union (P := fun t => A t → B t) h817 h1841

/-- The two sibling representatives are distinct and both lie
in the union class. -/
theorem representatives :
    (817 : ℕ) % 1024 = 817 ∧ (1841 : ℕ) % 1024 = 817 ∧
      (817 : ℕ) ≠ 1841 ∧ 1841 = 817 + 1024 := by
  decide

end CollatzConjecture.ResidueUnion817Core
