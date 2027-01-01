import Mathlib

namespace CollatzConjecture.OffsetOddNotMergedConditional

/-- An odd offset is `2 * k + 1` for some natural number `k`. -/
theorem odd_offset_exists {d : ℕ} (h : Odd d) : ∃ k, d = 2 * k + 1 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by omega⟩

/-- An odd offset has remainder `1` modulo `2`. -/
theorem odd_offset_mod_two {d : ℕ} (h : Odd d) : d % 2 = 1 :=
  Nat.odd_iff.mp h

/-- An odd offset is not even: the odd and even offset cases are
disjoint. -/
theorem odd_offset_not_even {d : ℕ} (h : Odd d) : ¬ Even d :=
  Nat.not_even_iff_odd.mpr h

/-- Conditional odd-offset bridge.

`Merged` and `Descent` (descent to the cycle) are not landed
definitions in the materials for this part, so the odd-offset
obstruction step itself is an explicit hypothesis `obstruction`:
for every candidate `b`, an odd async-merger offset together with
descent to the cycle implies `¬ Merged b`.  Under that hypothesis,
a candidate with odd offset and descent is not merged.  No
unconditional non-merger claim is made. -/
theorem not_merged_of_odd_offset_descent {B : Type*} {offset : B → ℕ}
    {Descent Merged : B → Prop}
    (obstruction : ∀ b, Odd (offset b) → Descent b → ¬ Merged b)
    {b : B} (ho : Odd (offset b)) (hd : Descent b) : ¬ Merged b :=
  obstruction b ho hd

/-- The same bridge with the odd offset presented as `2 * k + 1`. -/
theorem not_merged_of_offset_eq_two_mul_add_one_descent {B : Type*}
    {offset : B → ℕ} {Descent Merged : B → Prop}
    (obstruction : ∀ b, Odd (offset b) → Descent b → ¬ Merged b)
    {b : B} {k : ℕ} (hk : offset b = 2 * k + 1) (hd : Descent b) :
    ¬ Merged b :=
  obstruction b ⟨k, by omega⟩ hd

/-- Contrapositive form: under the same explicit obstruction
hypothesis, a merged candidate that descends must have an even
(non-odd) offset. -/
theorem merged_descent_imp_not_odd_offset {B : Type*} {offset : B → ℕ}
    {Descent Merged : B → Prop}
    (obstruction : ∀ b, Odd (offset b) → Descent b → ¬ Merged b)
    {b : B} (hm : Merged b) (hd : Descent b) : ¬ Odd (offset b) :=
  fun ho => obstruction b ho hd hm

/-- Parity dichotomy under both explicit hypotheses: a descending
candidate is merged if its offset is even (sync hypothesis) and
not merged if its offset is odd (obstruction hypothesis); every
offset is one or the other. -/
theorem merged_iff_even_offset_of_descent {B : Type*} {offset : B → ℕ}
    {Descent Merged : B → Prop}
    (sync : ∀ b, Even (offset b) → Descent b → Merged b)
    (obstruction : ∀ b, Odd (offset b) → Descent b → ¬ Merged b)
    {b : B} (hd : Descent b) : Merged b ↔ Even (offset b) := by
  constructor
  · intro hm
    rcases Nat.even_or_odd (offset b) with he | ho
    · exact he
    · exact absurd hm (obstruction b ho hd)
  · intro he
    exact sync b he hd

end CollatzConjecture.OffsetOddNotMergedConditional
