import Mathlib

namespace CollatzConjecture.K24WidthAnchor

/-- Width of the symbolic `b` interval `[-n0, W - n0]` (integers):
the endpoint difference plus one is `W + 1`, independent of the
shift `n0` (and hence of the gate parameter `s` that determines
`n0`).  Here `W = ⌊(2^30 * A - 1 - x) / m⌋` in the application. -/
theorem b_interval_width (W n0 : ℤ) : (W - n0) - (-n0) + 1 = W + 1 := by
  ring

/-- The same width statement with the floor expression substituted:
for any integers `A x m n0` with `m ≠ 0`, the interval
`[-n0, ⌊(2^30 * A - 1 - x) / m⌋ - n0]` has width
`⌊(2^30 * A - 1 - x) / m⌋ + 1`. -/
theorem b_interval_width_floor (A x m n0 : ℤ) :
    (⌊(2 ^ 30 * A - 1 - x) / m⌋ - n0) - (-n0) + 1 =
      ⌊(2 ^ 30 * A - 1 - x) / m⌋ + 1 :=
  b_interval_width _ _

/-- Price identity over `ℚ`: if the enlarged price `a_b` satisfies
the defining relation `a_b * M = s * A + (m * b - delta) * M`
(i.e. `a_b = s * (A / M) + (m * b - delta)`), with `s ≠ 0` and
`M ≠ 0`, then the centring defect is exactly
`a_b / s - A / M = (m * b - delta) / s`. -/
theorem price_identity {a_b s A M m b delta : ℚ} (hs : s ≠ 0) (hM : M ≠ 0)
    (hdef : a_b * M = s * A + (m * b - delta) * M) :
    a_b / s - A / M = (m * b - delta) / s := by
  field_simp
  linear_combination hdef

/-- Union/anchor pair lemma.  A pair of forms `f g` joins the `C`-`E`
test when the union over the pair touches `C` and the union touches
`E`.  Then one of the four touching combinations holds; in
particular some form touches `C` and some (possibly the same) form
touches `E`. -/
theorem pair_joining_cases {Form : Type*} {C E : Form → Prop} {f g : Form}
    (hC : C f ∨ C g) (hE : E f ∨ E g) :
    (C f ∧ E f) ∨ (C f ∧ E g) ∨ (C g ∧ E f) ∨ (C g ∧ E g) := by
  rcases hC with hf | hg <;> rcases hE with hf' | hg'
  · exact Or.inl ⟨hf, hf'⟩
  · exact Or.inr (Or.inl ⟨hf, hg'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hg, hf'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hg, hg'⟩))

/-- Anchor form: anchor the `E`-touch at the first form `f`
(`E f`); if the pair joins the test then `C` is touched by `f` or
by its partner `g`, i.e. the partner lies in the union-incident
set `{x | C x ∨ C f}`. -/
theorem anchor_partner_union_incident {Form : Type*} {C E : Form → Prop}
    {f g : Form} (hE : E f) (hC : C f ∨ C g) : C g ∨ C f :=
  hC.symm

/-- If neither form alone touches both `C` and `E`, a joining pair
must cross: one form touches `C` only-side and the other touches
`E`, in one of the two orders. -/
theorem pair_joining_cross {Form : Type*} {C E : Form → Prop} {f g : Form}
    (hC : C f ∨ C g) (hE : E f ∨ E g)
    (hf : ¬ (C f ∧ E f)) (hg : ¬ (C g ∧ E g)) :
    (C f ∧ E g) ∨ (C g ∧ E f) := by
  rcases pair_joining_cases hC hE with h | h | h | h
  · exact absurd h hf
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hg

end CollatzConjecture.K24WidthAnchor
