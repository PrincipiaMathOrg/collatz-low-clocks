import Mathlib

/- Finite-core slack complement (lean-f prep, do-not-submit
   until FiniteCoreSlackScale lands). Consumer: Ellison
   finite core / slack finite checks and lean-0906d98fb6c4:
   a sub-window and its complement inside a window split
   totals, sizes and bad counts exactly. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackComplement

open Finset

/-- A window is disjoint from its complement in a larger
    window. -/
theorem disjoint_self_sdiff (s t : Finset ℕ) :
    Disjoint s (t \ s) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  exact (Finset.mem_sdiff.mp hk2).2 hk1

/-- Sub-window total plus complement total is the whole
    window total. -/
theorem sum_sdiff_add (f : ℕ → ℚ) (s t : Finset ℕ)
    (hst : s ⊆ t) :
    (∑ k ∈ s, f k) + (∑ k ∈ t \ s, f k)
      = ∑ k ∈ t, f k := by
  rw [add_comm (∑ k ∈ s, f k)]
  exact Finset.sum_sdiff hst

/-- Complement total is whole minus sub-window. -/
theorem sum_sdiff_eq_sub (f : ℕ → ℚ) (s t : Finset ℕ)
    (hst : s ⊆ t) :
    (∑ k ∈ t \ s, f k)
      = (∑ k ∈ t, f k) - ∑ k ∈ s, f k := by
  have h := sum_sdiff_add f s t hst
  linarith

/-- Sub-window size plus complement size is the whole
    window size. -/
theorem card_sdiff_add (s t : Finset ℕ) (hst : s ⊆ t) :
    s.card + (t \ s).card = t.card := by
  have htu : s ∪ (t \ s) = t := by
    ext k
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hst h
      · exact h
    · intro hk
      by_cases hks : k ∈ s
      · exact Or.inl hks
      · exact Or.inr ⟨hk, hks⟩
  rw [← Finset.card_union_of_disjoint
      (disjoint_self_sdiff s t), htu]

/-- Bad indices in the complement are bad indices of the
    whole window outside the sub-window. -/
theorem filter_bad_sdiff (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) :
    (t \ s).filter (fun k => u < f k)
      = t.filter (fun k => u < f k) \ s := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

/-- Bad count splits over sub-window and complement. -/
theorem card_bad_sdiff_add (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) (hst : s ⊆ t) :
    (s.filter (fun k => u < f k)).card
        + ((t \ s).filter (fun k => u < f k)).card
      = (t.filter (fun k => u < f k)).card := by
  have htu : s ∪ (t \ s) = t := by
    ext k
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hst h
      · exact h
    · intro hk
      by_cases hks : k ∈ s
      · exact Or.inl hks
      · exact Or.inr ⟨hk, hks⟩
  have h1 : (s ∪ (t \ s)).filter (fun k => u < f k)
      = s.filter (fun k => u < f k)
        ∪ (t \ s).filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [htu] at h1
  rw [h1, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ s)
    (Finset.filter_subset _ (t \ s)) (disjoint_self_sdiff s t)

/-- Bad total splits over sub-window and complement. -/
theorem bad_sum_sdiff_add (f : ℕ → ℚ) (u : ℚ)
    (s t : Finset ℕ) (hst : s ⊆ t) :
    (∑ k ∈ s.filter (fun k => u < f k), f k)
        + (∑ k ∈ (t \ s).filter (fun k => u < f k), f k)
      = ∑ k ∈ t.filter (fun k => u < f k), f k := by
  have htu : s ∪ (t \ s) = t := by
    ext k
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hst h
      · exact h
    · intro hk
      by_cases hks : k ∈ s
      · exact Or.inl hks
      · exact Or.inr ⟨hk, hks⟩
  have h1 : (s ∪ (t \ s)).filter (fun k => u < f k)
      = s.filter (fun k => u < f k)
        ∪ (t \ s).filter (fun k => u < f k) :=
    Finset.filter_union _ _ _
  rw [htu] at h1
  rw [h1, Finset.sum_union]
  exact Disjoint.mono (Finset.filter_subset _ s)
    (Finset.filter_subset _ (t \ s)) (disjoint_self_sdiff s t)

/-- Budget split over sub-window and complement. -/
theorem sum_le_of_sdiff_le (f : ℕ → ℚ) (s t : Finset ℕ)
    (hst : s ⊆ t) (bs bc : ℚ)
    (hs : (∑ k ∈ s, f k) ≤ bs)
    (hc : (∑ k ∈ t \ s, f k) ≤ bc) :
    (∑ k ∈ t, f k) ≤ bs + bc := by
  have h := sum_sdiff_add f s t hst
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackComplement
