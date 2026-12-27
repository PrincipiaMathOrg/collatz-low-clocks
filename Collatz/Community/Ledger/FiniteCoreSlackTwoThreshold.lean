import Mathlib

/- Finite-core slack two-threshold bounds (lean-f). Consumer:
   Ellison finite core / slack finite checks and
   lean-0906d98fb6c4: bad sets shrink as the threshold rises and
   a window splits into good, middle and bad bands. Abstract
   rational algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackTwoThreshold

open Finset

/-- Bad sets are antitone in the threshold. -/
theorem bad_antitone (f : ℕ → ℚ) (t u : ℚ) (s : Finset ℕ)
    (h : t ≤ u) :
    s.filter (fun k => u < f k) ⊆ s.filter (fun k => t < f k) := by
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, lt_of_le_of_lt h hk.2⟩

/-- Bad counts are antitone in the threshold. -/
theorem card_bad_antitone (f : ℕ → ℚ) (t u : ℚ) (s : Finset ℕ)
    (h : t ≤ u) :
    (s.filter (fun k => u < f k)).card
      ≤ (s.filter (fun k => t < f k)).card :=
  Finset.card_le_card (bad_antitone f t u s h)

/-- Bad total is at least bad count times threshold. -/
theorem card_bad_mul_le_bad_sum (f : ℕ → ℚ) (t : ℚ)
    (s : Finset ℕ) :
    (s.filter (fun k => t < f k)).card * t
      ≤ ∑ k ∈ s.filter (fun k => t < f k), f k := by
  calc (s.filter (fun k => t < f k)).card * t
      = ∑ _k ∈ s.filter (fun k => t < f k), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ s.filter (fun k => t < f k), f k :=
        Finset.sum_le_sum (fun k hk =>
          le_of_lt (Finset.mem_filter.mp hk).2)

/-- Middle-band total is at most middle count times upper
    threshold. -/
theorem mid_sum_le (f : ℕ → ℚ) (t u : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s.filter (fun k => t < f k ∧ f k ≤ u), f k)
      ≤ (s.filter (fun k => t < f k ∧ f k ≤ u)).card * u := by
  calc (∑ k ∈ s.filter (fun k => t < f k ∧ f k ≤ u), f k)
      ≤ ∑ _k ∈ s.filter (fun k => t < f k ∧ f k ≤ u), u :=
        Finset.sum_le_sum (fun k hk =>
          (Finset.mem_filter.mp hk).2.2)
    _ = (s.filter (fun k => t < f k ∧ f k ≤ u)).card * u := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Middle plus upper-bad totals equal the lower-bad total. -/
theorem mid_add_bad_eq (f : ℕ → ℚ) (t u : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s.filter (fun k => t < f k ∧ f k ≤ u), f k)
      + (∑ k ∈ s.filter (fun k => t < f k ∧ u < f k), f k)
      = ∑ k ∈ s.filter (fun k => t < f k), f k := by
  have h := Finset.sum_filter_add_sum_filter_not
    (s.filter (fun k => t < f k)) (fun k => f k ≤ u) f
  have e1 : (s.filter (fun k => t < f k)).filter
        (fun k => f k ≤ u)
      = s.filter (fun k => t < f k ∧ f k ≤ u) := by
    rw [Finset.filter_filter]
  have e2 : (s.filter (fun k => t < f k)).filter
        (fun k => ¬ f k ≤ u)
      = s.filter (fun k => t < f k ∧ u < f k) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro k _
    simp [not_le]
  rw [e1, e2] at h
  exact h

/-- Good, middle and upper-bad counts add to the window size
    when the thresholds are ordered. -/
theorem card_three_split (f : ℕ → ℚ) (t u : ℚ) (s : Finset ℕ)
    (h : t ≤ u) :
    (s.filter (fun k => f k ≤ t)).card
      + (s.filter (fun k => t < f k ∧ f k ≤ u)).card
      + (s.filter (fun k => u < f k)).card = s.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s)
    (fun k => t < f k)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := s.filter (fun k => t < f k)) (fun k => f k ≤ u)
  have e1 : s.filter (fun k => ¬ t < f k)
      = s.filter (fun k => f k ≤ t) := by
    apply Finset.filter_congr
    intro k _
    exact not_lt
  have e2 : (s.filter (fun k => t < f k)).filter
        (fun k => f k ≤ u)
      = s.filter (fun k => t < f k ∧ f k ≤ u) := by
    rw [Finset.filter_filter]
  have e3 : (s.filter (fun k => t < f k)).filter
        (fun k => ¬ f k ≤ u)
      = s.filter (fun k => u < f k) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro k _
    constructor
    · intro hk
      exact not_le.mp hk.2
    · intro hk
      exact ⟨lt_of_le_of_lt h hk, not_le.mpr hk⟩
  rw [e1] at h1
  rw [e2, e3] at h2
  omega

/-- Two-threshold Markov: upper bad count times upper threshold
    plus lower bad count times lower threshold is at most twice
    the total of nonnegative slack. -/
theorem two_threshold_markov (f : ℕ → ℚ) (t u : ℚ)
    (s : Finset ℕ) (hf : ∀ k ∈ s, 0 ≤ f k) :
    (s.filter (fun k => u < f k)).card * u
      + (s.filter (fun k => t < f k)).card * t
      ≤ 2 * ∑ k ∈ s, f k := by
  have h1 : (s.filter (fun k => u < f k)).card * u
      ≤ ∑ k ∈ s, f k :=
    le_trans (card_bad_mul_le_bad_sum f u s)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun k hk _ => hf k hk))
  have h2 : (s.filter (fun k => t < f k)).card * t
      ≤ ∑ k ∈ s, f k :=
    le_trans (card_bad_mul_le_bad_sum f t s)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun k hk _ => hf k hk))
  linarith [h1, h2]

end Collatz.Community.Ledger.FiniteCoreSlackTwoThreshold
