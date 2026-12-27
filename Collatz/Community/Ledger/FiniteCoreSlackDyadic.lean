import Mathlib

/- Finite-core slack dyadic thresholds (lean-f prep, do-not-submit
   until FiniteCoreSlackFinset lands). Consumer: Ellison finite
   core / slack finite checks and lean-0906d98fb6c4: bad counts at
   dyadic thresholds t, 2t, 4t are nested and each is budget-bound,
   so a single total budget controls every dyadic scale at once.
   Abstract rational algebra only; no external constant is cited,
   and absorption is NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackDyadic

open Finset

/-- Bad count at any positive threshold is budget-bound. -/
theorem card_bad_mul_le_sum (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (hf : ∀ k ∈ s, 0 ≤ f k) :
    ((s.filter (fun k => t < f k)).card : ℚ) * t
      ≤ ∑ k ∈ s, f k := by
  have h1 : ((s.filter (fun k => t < f k)).card : ℚ) * t
      ≤ ∑ k ∈ s.filter (fun k => t < f k), f k := by
    calc ((s.filter (fun k => t < f k)).card : ℚ) * t
        = ∑ _k ∈ s.filter (fun k => t < f k), t := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ s.filter (fun k => t < f k), f k :=
          Finset.sum_le_sum (fun k hk =>
            le_of_lt (Finset.mem_filter.mp hk).2)
  exact le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun k hk _ => hf k hk))

/-- Dyadic bad sets are nested: 4t-bad ⊆ 2t-bad ⊆ t-bad for t ≥ 0. -/
theorem filter_four_subset_two (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (ht : 0 ≤ t) :
    s.filter (fun k => 4 * t < f k)
      ⊆ s.filter (fun k => 2 * t < f k) := by
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, lt_of_le_of_lt (by linarith) hk.2⟩

theorem filter_two_subset_one (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (ht : 0 ≤ t) :
    s.filter (fun k => 2 * t < f k)
      ⊆ s.filter (fun k => t < f k) := by
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, lt_of_le_of_lt (by linarith) hk.2⟩

/-- Dyadic bad counts are antitone in the scale. -/
theorem card_bad_dyadic_antitone (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (ht : 0 ≤ t) :
    (s.filter (fun k => 4 * t < f k)).card
        ≤ (s.filter (fun k => 2 * t < f k)).card
      ∧ (s.filter (fun k => 2 * t < f k)).card
        ≤ (s.filter (fun k => t < f k)).card :=
  ⟨Finset.card_le_card (filter_four_subset_two f t s ht),
   Finset.card_le_card (filter_two_subset_one f t s ht)⟩

/-- One budget bounds all three dyadic bad counts simultaneously. -/
theorem dyadic_budget (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (hf : ∀ k ∈ s, 0 ≤ f k) :
    ((s.filter (fun k => t < f k)).card : ℚ) * t ≤ ∑ k ∈ s, f k
      ∧ ((s.filter (fun k => 2 * t < f k)).card : ℚ) * (2 * t)
        ≤ ∑ k ∈ s, f k
      ∧ ((s.filter (fun k => 4 * t < f k)).card : ℚ) * (4 * t)
        ≤ ∑ k ∈ s, f k :=
  ⟨card_bad_mul_le_sum f t s hf,
   card_bad_mul_le_sum f (2 * t) s hf,
   card_bad_mul_le_sum f (4 * t) s hf⟩

/-- If the budget is below the window size times t, some index is
    good at the coarsest scale, hence at every dyadic scale. -/
theorem exists_good_all_scales (f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (ht : 0 ≤ t) (hf : ∀ k ∈ s, 0 ≤ f k)
    (h : ∑ k ∈ s, f k < (s.card : ℚ) * t) :
    ∃ k ∈ s, f k ≤ t ∧ f k ≤ 2 * t ∧ f k ≤ 4 * t := by
  have hex : ∃ k ∈ s, f k ≤ t := by
    by_contra hcon
    push_neg at hcon
    have hbad : s.filter (fun k => t < f k) = s :=
      Finset.filter_true_of_mem (fun k hk => hcon k hk)
    have hle := card_bad_mul_le_sum f t s hf
    rw [hbad] at hle
    exact not_lt_of_ge hle h
  obtain ⟨k, hk, hkle⟩ := hex
  exact ⟨k, hk, hkle, by linarith, by linarith⟩

end Collatz.Community.Ledger.FiniteCoreSlackDyadic
