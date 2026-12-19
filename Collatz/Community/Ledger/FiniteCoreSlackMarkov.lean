import Mathlib

/- Finite-core slack Markov bound (lean-f prep, do-not-submit until
   FiniteCoreSlackAverage lands).
   Consumer: Ellison finite core / slack finite checks and the
   lean-0906d98fb6c4 Shield window handoff: nonnegative window values
   with a total budget bound the number of bad indices above a
   positive threshold. Abstract rational algebra only; no external
   constant is cited, and absorption is NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackMarkov

open Finset

/-- Bad indices each contribute at least the threshold to their sum. -/
theorem card_bad_mul_le_sum_bad (f : ℕ → ℚ) (t : ℚ) (m : ℕ) :
    (((Finset.range m).filter (fun k => t < f k)).card : ℚ) * t
      ≤ ∑ k ∈ (Finset.range m).filter (fun k => t < f k), f k := by
  calc (((Finset.range m).filter (fun k => t < f k)).card : ℚ) * t
      = ∑ _k ∈ (Finset.range m).filter (fun k => t < f k), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ (Finset.range m).filter (fun k => t < f k), f k :=
        Finset.sum_le_sum (fun k hk =>
          le_of_lt (Finset.mem_filter.mp hk).2)

/-- Markov bound: bad count times threshold is at most the total. -/
theorem card_bad_mul_le_sum (f : ℕ → ℚ) (t : ℚ) (m : ℕ)
    (hf : ∀ k, k < m → 0 ≤ f k) :
    (((Finset.range m).filter (fun k => t < f k)).card : ℚ) * t
      ≤ ∑ k ∈ Finset.range m, f k :=
  le_trans (card_bad_mul_le_sum_bad f t m)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _)
      (fun k hk _ => hf k (Finset.mem_range.mp hk)))

/-- A total budget bounds the bad count against any integer cap. -/
theorem card_bad_le_of_sum_lt (f : ℕ → ℚ) (t : ℚ) (m r : ℕ)
    (ht : 0 < t) (hf : ∀ k, k < m → 0 ≤ f k)
    (h : ∑ k ∈ Finset.range m, f k < ((r : ℚ) + 1) * t) :
    ((Finset.range m).filter (fun k => t < f k)).card ≤ r := by
  by_contra hcon
  push_neg at hcon
  have hcard : ((r : ℚ) + 1)
      ≤ (((Finset.range m).filter (fun k => t < f k)).card : ℚ) := by
    have : r + 1 ≤ ((Finset.range m).filter (fun k => t < f k)).card :=
      hcon
    have hcast : ((r + 1 : ℕ) : ℚ)
        ≤ (((Finset.range m).filter (fun k => t < f k)).card : ℚ) :=
      Nat.cast_le.mpr this
    push_cast at hcast
    exact hcast
  have hmul := mul_le_mul_of_nonneg_right hcard (le_of_lt ht)
  exact not_lt_of_ge (le_trans hmul (card_bad_mul_le_sum f t m hf)) h

/-- Good and bad counts partition the window. -/
theorem card_good_add_card_bad (f : ℕ → ℚ) (t : ℚ) (m : ℕ) :
    ((Finset.range m).filter (fun k => ¬ t < f k)).card
      + ((Finset.range m).filter (fun k => t < f k)).card = m := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range m) (fun k => t < f k)
  rw [Finset.card_range] at h
  omega

/-- A budget below the full-window threshold leaves a good index. -/
theorem exists_good_of_sum_lt_card_mul (f : ℕ → ℚ) (t : ℚ) (m : ℕ)
    (ht : 0 < t) (hf : ∀ k, k < m → 0 ≤ f k)
    (h : ∑ k ∈ Finset.range m, f k < (m : ℚ) * t) :
    ∃ k, k < m ∧ f k ≤ t := by
  by_contra hcon
  push_neg at hcon
  have hbad : (Finset.range m).filter (fun k => t < f k)
      = Finset.range m := by
    apply Finset.filter_true_of_mem
    intro k hk
    exact hcon k (Finset.mem_range.mp hk)
  have hle := card_bad_mul_le_sum f t m hf
  rw [hbad, Finset.card_range] at hle
  exact not_lt_of_ge hle h

end Collatz.Community.Ledger.FiniteCoreSlackMarkov
