import Mathlib

namespace CollatzConjecture.OffsetEvenSyncConditional

/-- An even offset is twice a natural number: the synchronised
half-offset. -/
theorem even_offset_exists_half {d : ℕ} (h : Even d) : ∃ k, d = 2 * k := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by omega⟩

/-- An even offset has remainder `0` modulo `2`. -/
theorem even_offset_mod_two {d : ℕ} (h : Even d) : d % 2 = 0 :=
  Nat.even_iff.mp h

/-- An even offset is not odd: the even and odd offset cases are
disjoint. -/
theorem even_offset_not_odd {d : ℕ} (h : Even d) : ¬ Odd d :=
  Nat.not_odd_iff_even.mpr h

/-- Halving an even offset twice recovers it: `d / 2 + d / 2 = d`. -/
theorem even_offset_half_add_half {d : ℕ} (h : Even d) : d / 2 + d / 2 = d := by
  obtain ⟨k, hk⟩ := even_offset_exists_half h
  omega

/-- Conditional even-offset sync bridge.

`Merged` and `Descent` (descent to the cycle) are not landed
definitions in the materials for this part, so the synchronisation
step itself is an explicit hypothesis `sync`: for every candidate
`b`, an even async-merger offset together with descent to the cycle
implies `Merged b`.  Under that hypothesis, a candidate with even
offset and descent is merged.  No unconditional merger claim is
made. -/
theorem merged_of_even_offset_descent {B : Type*} {offset : B → ℕ}
    {Descent Merged : B → Prop}
    (sync : ∀ b, Even (offset b) → Descent b → Merged b)
    {b : B} (he : Even (offset b)) (hd : Descent b) : Merged b :=
  sync b he hd

/-- The same bridge with the even offset presented as `2 * k`. -/
theorem merged_of_offset_eq_two_mul_descent {B : Type*} {offset : B → ℕ}
    {Descent Merged : B → Prop}
    (sync : ∀ b, Even (offset b) → Descent b → Merged b)
    {b : B} {k : ℕ} (hk : offset b = 2 * k) (hd : Descent b) : Merged b :=
  sync b ⟨k, by omega⟩ hd

/-- Contrapositive form: under the same explicit sync hypothesis, a
candidate that is not merged either has an odd (non-even) offset or
does not descend to the cycle. -/
theorem not_merged_imp_not_even_or_not_descent {B : Type*} {offset : B → ℕ}
    {Descent Merged : B → Prop}
    (sync : ∀ b, Even (offset b) → Descent b → Merged b)
    {b : B} (hm : ¬ Merged b) : ¬ Even (offset b) ∨ ¬ Descent b := by
  by_cases he : Even (offset b)
  · exact Or.inr (fun hd => hm (sync b he hd))
  · exact Or.inl he

/-- Family form: if every candidate in a family has even offset and
descends, then under the explicit sync hypothesis every candidate
in the family is merged. -/
theorem all_merged_of_even_offset_descent {B : Type*} {offset : B → ℕ}
    {Descent Merged : B → Prop} {S : B → Prop}
    (sync : ∀ b, Even (offset b) → Descent b → Merged b)
    (he : ∀ b, S b → Even (offset b))
    (hd : ∀ b, S b → Descent b) :
    ∀ b, S b → Merged b :=
  fun b hb => sync b (he b hb) (hd b hb)

end CollatzConjecture.OffsetEvenSyncConditional
