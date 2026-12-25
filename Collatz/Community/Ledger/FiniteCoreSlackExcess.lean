import Mathlib

/- Finite-core slack excess / cap decomposition over a finite window
   (lean-f prep, do-not-submit until FiniteCoreSlackUnionScale lands).
   Consumer: Ellison finite core / slack finite checks and the
   lean-0906d98fb6c4 Shield window handoff: splitting a window total
   into a capped part and an excess part, so a budget bounds total
   excess above threshold, not only the bad count. Abstract rational
   algebra only; no external constant is cited, and absorption is
   NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackExcess

open Finset

/-- Excess above threshold over bad indices is nonnegative. -/
theorem excess_bad_nonneg (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    0 ≤ ∑ k ∈ s.filter (fun k => t < f k), (f k - t) :=
  Finset.sum_nonneg (fun k hk =>
    sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hk).2))

/-- The bad-index total splits as count times threshold plus excess. -/
theorem sum_bad_eq_card_mul_add_excess (f : ℕ → ℚ) (t : ℚ)
    (s : Finset ℕ) :
    ∑ k ∈ s.filter (fun k => t < f k), f k
      = ((s.filter (fun k => t < f k)).card : ℚ) * t
        + ∑ k ∈ s.filter (fun k => t < f k), (f k - t) := by
  rw [Finset.sum_sub_distrib]
  have hconst : ∑ _k ∈ s.filter (fun k => t < f k), t
      = ((s.filter (fun k => t < f k)).card : ℚ) * t := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  ring

/-- Count times threshold plus excess is at most the window total
    for nonnegative values. -/
theorem card_mul_add_excess_le_sum (f : ℕ → ℚ) (t : ℚ)
    (s : Finset ℕ) (hf : ∀ k ∈ s, 0 ≤ f k) :
    ((s.filter (fun k => t < f k)).card : ℚ) * t
        + ∑ k ∈ s.filter (fun k => t < f k), (f k - t)
      ≤ ∑ k ∈ s, f k := by
  rw [← sum_bad_eq_card_mul_add_excess]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _)
    (fun k hk _ => hf k hk)

/-- Total excess above threshold is at most the window total when
    threshold and values are nonnegative. -/
theorem excess_le_sum (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (ht : 0 ≤ t) (hf : ∀ k ∈ s, 0 ≤ f k) :
    ∑ k ∈ s.filter (fun k => t < f k), (f k - t)
      ≤ ∑ k ∈ s, f k := by
  have h := card_mul_add_excess_le_sum f t s hf
  have hcard : 0 ≤ ((s.filter (fun k => t < f k)).card : ℚ) * t :=
    mul_nonneg (Nat.cast_nonneg _) ht
  linarith

/-- The capped window total is at most count times threshold. -/
theorem cap_sum_le_card_mul (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    ∑ k ∈ s, min (f k) t ≤ (s.card : ℚ) * t := by
  calc ∑ k ∈ s, min (f k) t
      ≤ ∑ _k ∈ s, t :=
        Finset.sum_le_sum (fun k _ => min_le_right _ _)
    _ = (s.card : ℚ) * t := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The capped window total is at most the window total. -/
theorem cap_sum_le_sum (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    ∑ k ∈ s, min (f k) t ≤ ∑ k ∈ s, f k :=
  Finset.sum_le_sum (fun k _ => min_le_left _ _)

/-- Window total splits pointwise into capped part plus positive
    excess part. -/
theorem sum_eq_cap_add_pos_excess (f : ℕ → ℚ) (t : ℚ)
    (s : Finset ℕ) :
    ∑ k ∈ s, f k
      = ∑ k ∈ s, min (f k) t + ∑ k ∈ s, max (f k - t) 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : f k ≤ t
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · push_neg at h
    rw [min_eq_right (le_of_lt h),
      max_eq_left (sub_nonneg.mpr (le_of_lt h))]
    ring

end Collatz.Community.Ledger.FiniteCoreSlackExcess
