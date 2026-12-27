import Mathlib

/-!
# Covered atypical bound for exits (abstract word-bijection core)

Part `lean-f31d4a8a5936`. A word bijection (or injection) from exits
into covered words bounds the number of exits by the number of covered
words; atypical exits, as a subset, inherit the bound; and adjoining
the paired exceptional exits adds at most two. No Covered predicate,
buyer-exit construction, or Collatz instantiation is claimed.
-/

namespace CoveredAtypicalBoundExits

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Word-injection bound: exits injecting into covered words number at
most the covered words. -/
theorem card_exits_le_of_injOn {exits : Finset α} {covered : Finset β}
    {word : α → β}
    (hmaps : ∀ e ∈ exits, word e ∈ covered)
    (hinj : Set.InjOn word exits) :
    exits.card ≤ covered.card :=
  Finset.card_le_card_of_injOn word hmaps hinj

/-- Word-bijection bound: a bijection onto covered words gives equal
counts, hence the bound with equality. -/
theorem card_exits_eq_of_bijOn {exits : Finset α} {covered : Finset β}
    {word : α → β}
    (hmaps : ∀ e ∈ exits, word e ∈ covered)
    (hinj : Set.InjOn word exits)
    (hsurj : ∀ c ∈ covered, ∃ e ∈ exits, word e = c) :
    exits.card = covered.card := by
  have himage : exits.image word = covered := by
    ext c
    constructor
    · intro hc
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
      exact hmaps e he
    · intro hc
      obtain ⟨e, he, hword⟩ := hsurj c hc
      exact Finset.mem_image.mpr ⟨e, he, hword⟩
  rw [← himage, Finset.card_image_of_injOn hinj]

/-- Atypical exits are a subset of exits, so the word bound applies to
them directly. -/
theorem card_atypical_le {exits atypical : Finset α} {covered : Finset β}
    {word : α → β}
    (hsub : atypical ⊆ exits)
    (hmaps : ∀ e ∈ exits, word e ∈ covered)
    (hinj : Set.InjOn word exits) :
    atypical.card ≤ covered.card :=
  le_trans (Finset.card_le_card hsub)
    (card_exits_le_of_injOn hmaps hinj)

/-- Covered/atypical split: if every exit is covered or atypical, the
exit count is at most covered plus atypical counts. -/
theorem card_exits_le_add {exits covered atypical : Finset α}
    (hcover : exits ⊆ covered ∪ atypical) :
    exits.card ≤ covered.card + atypical.card :=
  le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)

/-- Paired exceptional exits: adjoining two named exceptional exits
(the `-10` and `-1` pair, abstractly) adds at most two to any bound. -/
theorem card_insert_pair_le {exits : Finset α} {e₁ e₂ : α} {B : ℕ}
    (h : exits.card ≤ B) :
    (insert e₁ (insert e₂ exits)).card ≤ B + 2 := by
  calc (insert e₁ (insert e₂ exits)).card
      ≤ (insert e₂ exits).card + 1 := Finset.card_insert_le _ _
    _ ≤ (exits.card + 1) + 1 := by
        have := Finset.card_insert_le e₂ exits
        omega
    _ ≤ B + 2 := by omega

/-- Combined bound: atypical exits injecting into covered words, plus
the paired exceptional exits, number at most covered plus two. -/
theorem atypical_pair_bound {exits atypical : Finset α}
    {covered : Finset β} {word : α → β} {e₁ e₂ : α}
    (hsub : atypical ⊆ exits)
    (hmaps : ∀ e ∈ exits, word e ∈ covered)
    (hinj : Set.InjOn word exits) :
    (insert e₁ (insert e₂ atypical)).card ≤ covered.card + 2 :=
  card_insert_pair_le (card_atypical_le hsub hmaps hinj)

end CoveredAtypicalBoundExits
