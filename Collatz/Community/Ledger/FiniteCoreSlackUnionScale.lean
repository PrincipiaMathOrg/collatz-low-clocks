import Mathlib

/- Finite-core slack union and scaling bounds (lean-f prep,
   do-not-submit until FiniteCoreSlackDyadic lands). Consumer:
   Ellison finite core / slack finite checks and the
   lean-0906d98fb6c4 Shield window handoff: bad indices for a sum
   of two slack functions lie in the union of the individual bad
   sets, and positive rescaling does not change the bad set, so
   separate slack budgets combine without reindexing. Abstract
   rational algebra only; no external constant is cited, and
   absorption is NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackUnionScale

open Finset

/-- Bad indices for a sum lie in the union of the bad sets. -/
theorem filter_add_subset_union (f g : ℕ → ℚ) (t₁ t₂ : ℚ)
    (s : Finset ℕ) :
    s.filter (fun k => t₁ + t₂ < f k + g k)
      ⊆ s.filter (fun k => t₁ < f k)
        ∪ s.filter (fun k => t₂ < g k) := by
  intro k hk
  rw [Finset.mem_filter] at hk
  rw [Finset.mem_union]
  by_cases h1 : t₁ < f k
  · exact Or.inl (Finset.mem_filter.mpr ⟨hk.1, h1⟩)
  · refine Or.inr (Finset.mem_filter.mpr ⟨hk.1, ?_⟩)
    push_neg at h1
    linarith [hk.2]

/-- The bad count for a sum is at most the sum of bad counts. -/
theorem card_bad_add_le (f g : ℕ → ℚ) (t₁ t₂ : ℚ)
    (s : Finset ℕ) :
    (s.filter (fun k => t₁ + t₂ < f k + g k)).card
      ≤ (s.filter (fun k => t₁ < f k)).card
        + (s.filter (fun k => t₂ < g k)).card :=
  le_trans (Finset.card_le_card (filter_add_subset_union f g t₁ t₂ s))
    (Finset.card_union_le _ _)

/-- Positive rescaling does not change the bad set. -/
theorem filter_smul_eq (f : ℕ → ℚ) (c t : ℚ) (s : Finset ℕ)
    (hc : 0 < c) :
    s.filter (fun k => c * t < c * f k)
      = s.filter (fun k => t < f k) := by
  apply Finset.filter_congr
  intro k _
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left hcon (le_of_lt hc)) h
  · intro h
    exact mul_lt_mul_of_pos_left h hc

/-- Positive rescaling does not change the bad count. -/
theorem card_bad_smul_eq (f : ℕ → ℚ) (c t : ℚ) (s : Finset ℕ)
    (hc : 0 < c) :
    (s.filter (fun k => c * t < c * f k)).card
      = (s.filter (fun k => t < f k)).card := by
  rw [filter_smul_eq f c t s hc]

/-- Pointwise domination can only grow the bad set. -/
theorem filter_bad_mono (f g : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (h : ∀ k ∈ s, f k ≤ g k) :
    s.filter (fun k => t < f k)
      ⊆ s.filter (fun k => t < g k) := by
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, lt_of_lt_of_le hk.2 (h k hk.1)⟩

/-- Pointwise domination can only grow the bad count. -/
theorem card_bad_mono (f g : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (h : ∀ k ∈ s, f k ≤ g k) :
    (s.filter (fun k => t < f k)).card
      ≤ (s.filter (fun k => t < g k)).card :=
  Finset.card_le_card (filter_bad_mono f g t s h)

/-- Indices good for both summands are good for the sum. -/
theorem filter_good_inter_subset (f g : ℕ → ℚ) (t₁ t₂ : ℚ)
    (s : Finset ℕ) :
    s.filter (fun k => f k ≤ t₁) ∩ s.filter (fun k => g k ≤ t₂)
      ⊆ s.filter (fun k => f k + g k ≤ t₁ + t₂) := by
  intro k hk
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hk
  exact Finset.mem_filter.mpr ⟨hk.1.1, add_le_add hk.1.2 hk.2.2⟩

end Collatz.Community.Ledger.FiniteCoreSlackUnionScale
