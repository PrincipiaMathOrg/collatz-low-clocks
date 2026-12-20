import Mathlib

/- Finite-core slack insert/erase (lean-f prep,
   land3 proof-only fix).
   Consumer: Ellison finite core / slack finite checks: adjoining or removing one index
   changes window totals, sizes and bad counts by exactly
   that index's contribution. Abstract rational algebra
   only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackInsertErase

open Finset

/-- Adjoining a new index adds its slack to the total. -/
theorem sum_insert_of_not_mem (f : ℕ → ℚ) (s : Finset ℕ)
    (k : ℕ) (hk : k ∉ s) :
    (∑ j ∈ insert k s, f j) = f k + ∑ j ∈ s, f j :=
  Finset.sum_insert hk

/-- Removing a present index subtracts its slack. -/
theorem sum_erase_add (f : ℕ → ℚ) (s : Finset ℕ)
    (k : ℕ) (hk : k ∈ s) :
    (∑ j ∈ s.erase k, f j) + f k = ∑ j ∈ s, f j := by
  have h := Finset.sum_insert (s := s.erase k) (f := f)
    (by simp : k ∉ s.erase k)
  rw [Finset.insert_erase hk] at h
  linarith

/-- Erased total is the window total minus the index. -/
theorem sum_erase_eq_sub (f : ℕ → ℚ) (s : Finset ℕ)
    (k : ℕ) (hk : k ∈ s) :
    (∑ j ∈ s.erase k, f j)
      = (∑ j ∈ s, f j) - f k := by
  have h := sum_erase_add f s k hk
  linarith

/-- Removing a present index drops the size by one. -/
theorem card_erase_add_one (s : Finset ℕ) (k : ℕ)
    (hk : k ∈ s) :
    (s.erase k).card + 1 = s.card :=
  Finset.card_erase_add_one hk

/-- Bad indices after adjoining a bad new index. -/
theorem filter_bad_insert_of_bad (f : ℕ → ℚ) (u : ℚ)
    (s : Finset ℕ) (k : ℕ) (hk : k ∉ s)
    (hu : u < f k) :
    (insert k s).filter (fun j => u < f j)
      = insert k (s.filter (fun j => u < f j)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hj, hju⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hj, hju⟩
  · rintro (rfl | ⟨hj, hju⟩)
    · exact ⟨Or.inl rfl, hu⟩
    · exact ⟨Or.inr hj, hju⟩

/-- Bad indices after adjoining a good new index. -/
theorem filter_bad_insert_of_good (f : ℕ → ℚ) (u : ℚ)
    (s : Finset ℕ) (k : ℕ) (hk : k ∉ s)
    (hu : f k ≤ u) :
    (insert k s).filter (fun j => u < f j)
      = s.filter (fun j => u < f j) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hj, hju⟩
    · linarith
    · exact ⟨hj, hju⟩
  · rintro ⟨hj, hju⟩
    exact ⟨Or.inr hj, hju⟩

/-- Budget after adjoining one index. -/
theorem sum_insert_le (f : ℕ → ℚ) (s : Finset ℕ)
    (k : ℕ) (hk : k ∉ s) (b c : ℚ)
    (hs : (∑ j ∈ s, f j) ≤ b) (hc : f k ≤ c) :
    (∑ j ∈ insert k s, f j) ≤ b + c := by
  rw [sum_insert_of_not_mem f s k hk]
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackInsertErase
