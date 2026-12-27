import Mathlib
/-! # Width / leaves / distinct pools: generic core
Pool-exhaustion claim of critic-parked lean-b0a2a400d37f.
Critic steer: density/model identity with no written chain
to Q(B) at an actual buyer. Only generic image-card and
min-bound interfaces. No SourceLeaf/Local/Stalled or T(c)
identification, no 24307 census, neither open step. -/
namespace CollatzConjecture.WidthLeavesCore

/-- Distinct terminal sets (image) do not exceed leaves. -/
theorem distinct_le_leaves {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

/-- Width bounded by each of three quantities is bounded
by their minimum. -/
theorem width_le_min {w a b c : ℕ}
    (ha : w ≤ a) (hb : w ≤ b) (hc : w ≤ c) :
    w ≤ min a (min b c) :=
  le_min ha (le_min hb hc)

/-- Conditional census bound: width at most leaf count and
leaf count at most 24307 gives width at most 24307. -/
theorem width_le_census {w L : ℕ} (hw : w ≤ L)
    (hL : L ≤ 24307) : w ≤ 24307 :=
  le_trans hw hL

/-- Representative classes injecting into width positions
are bounded by width. -/
theorem classes_le_width {α : Type*} [DecidableEq ℕ]
    (s : Finset α) (w : ℕ) (f : α → ℕ)
    (hf : Set.InjOn f s) (hmaps : ∀ a ∈ s, f a < w) :
    s.card ≤ w := by
  have h := Finset.card_le_card_of_injOn f
    (t := Finset.range w) (fun a ha => Finset.mem_range.mpr (hmaps a ha)) hf
  simpa using h

/-- Twice-width bound is weaker than width bound. -/
theorem width_le_two_width (w : ℕ) : w ≤ 2 * w := by omega

end CollatzConjecture.WidthLeavesCore
