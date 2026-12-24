import Mathlib

/- Finite-core slack Markov bound over an arbitrary finite window
   (lean-f prep, do-not-submit until FiniteCoreSlackMarkov lands).
   Consumer: Ellison finite core / slack finite checks and the
   lean-0906d98fb6c4 Shield window handoff: the range-window Markov
   bound generalized to any Finset window, so subwindows and sparse
   index sets need no reindexing. Abstract rational algebra only;
   no external constant is cited, and absorption is NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackFinset

open Finset

/-- Bad indices in any finite window each contribute at least the
    threshold to their sum. -/
theorem card_bad_mul_le_sum_bad (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    ((s.filter (fun k => t < f k)).card : ℚ) * t
      ≤ ∑ k ∈ s.filter (fun k => t < f k), f k := by
  calc ((s.filter (fun k => t < f k)).card : ℚ) * t
      = ∑ _k ∈ s.filter (fun k => t < f k), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ s.filter (fun k => t < f k), f k :=
        Finset.sum_le_sum (fun k hk =>
          le_of_lt (Finset.mem_filter.mp hk).2)

/-- Markov bound over any finite window: bad count times threshold
    is at most the window total for nonnegative values. -/
theorem card_bad_mul_le_sum (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (hf : ∀ k ∈ s, 0 ≤ f k) :
    ((s.filter (fun k => t < f k)).card : ℚ) * t
      ≤ ∑ k ∈ s, f k :=
  le_trans (card_bad_mul_le_sum_bad f t s)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _)
      (fun k hk _ => hf k hk))

/-- A window budget bounds the bad count against any integer cap. -/
theorem card_bad_le_of_sum_lt (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (r : ℕ) (ht : 0 < t) (hf : ∀ k ∈ s, 0 ≤ f k)
    (h : ∑ k ∈ s, f k < ((r : ℚ) + 1) * t) :
    (s.filter (fun k => t < f k)).card ≤ r := by
  by_contra hcon
  push_neg at hcon
  have hcard : ((r : ℚ) + 1)
      ≤ ((s.filter (fun k => t < f k)).card : ℚ) := by
    have hle : r + 1 ≤ (s.filter (fun k => t < f k)).card := hcon
    have hcast : ((r + 1 : ℕ) : ℚ)
        ≤ ((s.filter (fun k => t < f k)).card : ℚ) :=
      Nat.cast_le.mpr hle
    push_cast at hcast
    exact hcast
  have hmul := mul_le_mul_of_nonneg_right hcard (le_of_lt ht)
  exact not_lt_of_ge (le_trans hmul (card_bad_mul_le_sum f t s hf)) h

/-- Good and bad counts partition any finite window. -/
theorem card_good_add_card_bad (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    (s.filter (fun k => ¬ t < f k)).card
      + (s.filter (fun k => t < f k)).card = s.card := by
  have h := Finset.card_filter_add_card_filter_not (s := s)
    (fun k => t < f k)
  omega

/-- A budget below the full-window threshold leaves a good index
    in the window. -/
theorem exists_good_of_sum_lt_card_mul (f : ℕ → ℚ) (t : ℚ)
    (s : Finset ℕ) (hf : ∀ k ∈ s, 0 ≤ f k)
    (h : ∑ k ∈ s, f k < (s.card : ℚ) * t) :
    ∃ k ∈ s, f k ≤ t := by
  by_contra hcon
  push_neg at hcon
  have hbad : s.filter (fun k => t < f k) = s :=
    Finset.filter_true_of_mem (fun k hk => hcon k hk)
  have hle := card_bad_mul_le_sum f t s hf
  rw [hbad] at hle
  exact not_lt_of_ge hle h

/-- Raising the threshold cannot increase the bad count. -/
theorem card_bad_antitone (f : ℕ → ℚ) (t₁ t₂ : ℚ) (s : Finset ℕ)
    (h : t₁ ≤ t₂) :
    (s.filter (fun k => t₂ < f k)).card
      ≤ (s.filter (fun k => t₁ < f k)).card :=
  Finset.card_le_card (fun k hk => by
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, lt_of_le_of_lt h hk.2⟩)

end Collatz.Community.Ledger.FiniteCoreSlackFinset
