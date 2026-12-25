import Mathlib

/- Finite-core slack trimmed-window bounds (lean-f). Consumer:
   Ellison finite core / slack finite checks and
   lean-0906d98fb6c4: deleting bad indices leaves a window whose
   total is at most good-card times threshold. Abstract rational
   algebra only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackTrim

open Finset

/-- Good and bad counts add to the window size. -/
theorem card_good_add_card_bad (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    (s.filter (fun k => f k ≤ t)).card
      + (s.filter (fun k => t < f k)).card = s.card := by
  have h := Finset.card_filter_add_card_filter_not (s := s) (fun k => t < f k)
  have e : s.filter (fun k => ¬ t < f k)
      = s.filter (fun k => f k ≤ t) := by
    apply Finset.filter_congr
    intro k _
    exact not_lt
  rw [e] at h
  omega

/-- Good total is at most good count times threshold. -/
theorem good_sum_le (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s.filter (fun k => f k ≤ t), f k)
      ≤ (s.filter (fun k => f k ≤ t)).card * t := by
  calc (∑ k ∈ s.filter (fun k => f k ≤ t), f k)
      ≤ ∑ _k ∈ s.filter (fun k => f k ≤ t), t :=
        Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2)
    _ = (s.filter (fun k => f k ≤ t)).card * t := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Total is at most good budget plus bad total. -/
theorem total_le_good_budget_add_bad (f : ℕ → ℚ) (t : ℚ)
    (s : Finset ℕ) :
    (∑ k ∈ s, f k)
      ≤ (s.filter (fun k => f k ≤ t)).card * t
        + ∑ k ∈ s.filter (fun k => t < f k), f k := by
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun k => t < f k) f
  have e : s.filter (fun k => ¬ t < f k)
      = s.filter (fun k => f k ≤ t) := by
    apply Finset.filter_congr
    intro k _
    exact not_lt
  rw [e] at hsplit
  have hgood := good_sum_le f t s
  linarith [hsplit, hgood]

/-- With no bad indices the total fits the window budget. -/
theorem total_le_of_no_bad (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (h : s.filter (fun k => t < f k) = ∅) :
    (∑ k ∈ s, f k) ≤ s.card * t := by
  have h1 := total_le_good_budget_add_bad f t s
  rw [h] at h1
  simp at h1
  have hcard := card_good_add_card_bad f t s
  rw [h] at hcard
  simp at hcard
  rw [← hcard]
  exact h1

/-- A total over budget forces a bad index. -/
theorem exists_bad_of_total_gt (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (h : s.card * t < ∑ k ∈ s, f k) :
    ∃ k ∈ s, t < f k := by
  by_contra hcon
  push Not at hcon
  have hempty : s.filter (fun k => t < f k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk
    exact not_lt_of_ge (hcon k hk)
  exact not_lt_of_ge (total_le_of_no_bad f t s hempty) h

/-- Good total of nonnegative slack is nonnegative. -/
theorem good_sum_nonneg (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (hf : ∀ k ∈ s, 0 ≤ f k) :
    0 ≤ ∑ k ∈ s.filter (fun k => f k ≤ t), f k :=
  Finset.sum_nonneg (fun k hk =>
    hf k (Finset.mem_filter.mp hk).1)

/-- Bad count is at most the window size. -/
theorem card_bad_le_card (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    (s.filter (fun k => t < f k)).card ≤ s.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

end Collatz.Community.Ledger.FiniteCoreSlackTrim
