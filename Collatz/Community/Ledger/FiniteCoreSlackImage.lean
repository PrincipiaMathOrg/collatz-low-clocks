import Mathlib

/- Finite-core slack reindexing (lean-f prep,
   Interval landed 04cd7fcb).
   Consumer: Ellison finite core / slack finite checks : relabelling a finite window by an
   injective index map preserves totals, sizes and bad
   counts exactly. Abstract rational algebra only; no
   external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackImage

open Finset

/-- Relabelling a window by an injective map preserves
    its total. -/
theorem sum_image_eq (f : ℕ → ℚ) (g : ℕ → ℕ)
    (s : Finset ℕ)
    (hg : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) :
    (∑ j ∈ s.image g, f j) = ∑ k ∈ s, f (g k) :=
  Finset.sum_image hg

/-- Relabelling a window by an injective map preserves
    its size. -/
theorem card_image_eq (g : ℕ → ℕ) (s : Finset ℕ)
    (hg : Set.InjOn g s) :
    (s.image g).card = s.card :=
  Finset.card_image_of_injOn hg

/-- Without injectivity, relabelling cannot grow the
    window. -/
theorem card_image_le (g : ℕ → ℕ) (s : Finset ℕ) :
    (s.image g).card ≤ s.card :=
  Finset.card_image_le

/-- Bad indices of a relabelled window are the relabelled
    bad indices. -/
theorem filter_bad_image (f : ℕ → ℚ) (g : ℕ → ℕ)
    (u : ℚ) (s : Finset ℕ) :
    (s.image g).filter (fun j => u < f j)
      = (s.filter (fun k => u < f (g k))).image g := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hju⟩
    exact ⟨k, ⟨hk, hju⟩, rfl⟩
  · rintro ⟨k, ⟨hk, hju⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, hju⟩

/-- Bad count is preserved by injective relabelling. -/
theorem card_bad_image (f : ℕ → ℚ) (g : ℕ → ℕ)
    (u : ℚ) (s : Finset ℕ)
    (hg : Set.InjOn g s) :
    ((s.image g).filter (fun j => u < f j)).card
      = (s.filter (fun k => u < f (g k))).card := by
  rw [filter_bad_image]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact hg (Finset.mem_coe.mpr (Finset.mem_filter.mp
      (Finset.mem_coe.mp hx)).1)
    (Finset.mem_coe.mpr (Finset.mem_filter.mp
      (Finset.mem_coe.mp hy)).1) hxy

/-- Bad total is preserved by injective relabelling. -/
theorem bad_sum_image (f : ℕ → ℚ) (g : ℕ → ℕ)
    (u : ℚ) (s : Finset ℕ)
    (hg : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) :
    (∑ j ∈ (s.image g).filter (fun j => u < f j), f j)
      = ∑ k ∈ s.filter (fun k => u < f (g k)), f (g k) := by
  rw [filter_bad_image]
  apply Finset.sum_image
  intro x hx y hy hxy
  exact hg x (Finset.mem_filter.mp hx).1
    y (Finset.mem_filter.mp hy).1 hxy

/-- A budget for the relabelled window is a budget for
    the original window. -/
theorem sum_image_le (f : ℕ → ℚ) (g : ℕ → ℕ)
    (s : Finset ℕ)
    (hg : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y)
    (b : ℚ)
    (hb : (∑ k ∈ s, f (g k)) ≤ b) :
    (∑ j ∈ s.image g, f j) ≤ b := by
  rw [sum_image_eq f g s hg]
  exact hb

end Collatz.Community.Ledger.FiniteCoreSlackImage
