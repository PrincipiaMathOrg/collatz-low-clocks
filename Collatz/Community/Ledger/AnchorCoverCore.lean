import Mathlib

/- Anchor family cover of the unmarked-owner complement: abstract core.
Staged slice of lean-5c6af686802e. The concrete signed centres, the
remaining z masks in lower H16, their exact clocks/stock and the literal
marked price are NOT established here. This file proves the cover layer:
a finite family of anchor centres, each with a strictly smaller z',
both contacts, and clock/stock at most 2^65, covers every assigned
mask with those properties; masks not assigned fall in the discounted
terminal alternative; and the number of distinct centres used is at
most the size of the centre family. Collatz is not proved; neither
open step is discharged. -/

namespace CollatzConjecture.AnchorCoverCore

variable {Mask Centre : Type} [DecidableEq Mask] [DecidableEq Centre]

/-- Cover conclusion: every assigned mask has an anchor centre in the
family with z' < Z, both contacts, and clock/stock ≤ 2^65. -/
theorem anchor_cover {masks : Finset Mask} {centres : Finset Centre}
    {assign : Mask → Centre} {z' clock stock : Centre → ℕ}
    {contact₁ contact₂ : Centre → Prop} {Z : ℕ}
    (hassign : ∀ z ∈ masks, assign z ∈ centres)
    (hcentre : ∀ a ∈ centres, z' a < Z ∧ contact₁ a ∧ contact₂ a ∧
      clock a ≤ 2 ^ 65 ∧ stock a ≤ 2 ^ 65) :
    ∀ z ∈ masks, ∃ a ∈ centres, z' a < Z ∧ contact₁ a ∧ contact₂ a ∧
      clock a ≤ 2 ^ 65 ∧ stock a ≤ 2 ^ 65 := by
  intro z hz
  exact ⟨assign z, hassign z hz, hcentre _ (hassign z hz)⟩

/-- Dichotomy form: every remaining mask is either anchor-covered as
above or in the discounted terminal family. -/
theorem anchor_or_discounted {masks : Finset Mask} {centres : Finset Centre}
    {assign : Mask → Centre} {z' clock stock : Centre → ℕ}
    {contact₁ contact₂ : Centre → Prop} {discounted : Mask → Prop} {Z : ℕ}
    (hsplit : ∀ z ∈ masks, assign z ∈ centres ∨ discounted z)
    (hcentre : ∀ a ∈ centres, z' a < Z ∧ contact₁ a ∧ contact₂ a ∧
      clock a ≤ 2 ^ 65 ∧ stock a ≤ 2 ^ 65) :
    ∀ z ∈ masks, (∃ a ∈ centres, z' a < Z ∧ contact₁ a ∧ contact₂ a ∧
      clock a ≤ 2 ^ 65 ∧ stock a ≤ 2 ^ 65) ∨ discounted z := by
  intro z hz
  rcases hsplit z hz with h | h
  · exact Or.inl ⟨assign z, h, hcentre _ h⟩
  · exact Or.inr h

/-- The distinct centres actually used number at most the family size. -/
theorem used_centres_card_le {masks : Finset Mask} {centres : Finset Centre}
    {assign : Mask → Centre}
    (hassign : ∀ z ∈ masks, assign z ∈ centres) :
    (masks.image assign).card ≤ centres.card :=
  Finset.card_le_card (fun a ha => by
    simp only [Finset.mem_image] at ha
    obtain ⟨z, hz, rfl⟩ := ha
    exact hassign z hz)

/-- Clock plus stock budget: each at most 2^65 gives total at most 2^66. -/
theorem clock_add_stock_le {clock stock : Centre → ℕ} {a : Centre}
    (hc : clock a ≤ 2 ^ 65) (hs : stock a ≤ 2 ^ 65) :
    clock a + stock a ≤ 2 ^ 66 := by
  have h : (2 : ℕ) ^ 66 = 2 ^ 65 + 2 ^ 65 := by ring
  omega

/-- Strict descent form: z' < Z gives z' + 1 ≤ Z and 2 * z' < 2 * Z,
the O(z') smaller-owner comparison layer. -/
theorem descent_bounds {z' Z : ℕ} (h : z' < Z) :
    z' + 1 ≤ Z ∧ 2 * z' < 2 * Z := by omega

/-- Signed centre bound: |a| ≤ B gives a^2 ≤ B^2. -/
theorem signed_centre_sq_le {a B : ℤ} (h : |a| ≤ B) : a ^ 2 ≤ B ^ 2 := by
  have hB : 0 ≤ B := le_trans (abs_nonneg a) h
  nlinarith [sq_abs a, sq_nonneg (B - |a|), abs_nonneg a]

end CollatzConjecture.AnchorCoverCore
