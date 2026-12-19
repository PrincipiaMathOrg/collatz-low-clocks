import Mathlib

/- Finite-core slack weighted bounds (lean-f). Consumer: Ellison finite
   core / slack finite checks and lean-0906d98fb6c4: weighted
   bad-mass Markov bound over a finite window. Abstract rational
   algebra only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackWeighted

open Finset

/-- Weighted total of nonnegative slack is nonnegative. -/
theorem weighted_sum_nonneg (w f : ℕ → ℚ) (s : Finset ℕ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hf : ∀ k ∈ s, 0 ≤ f k) :
    0 ≤ ∑ k ∈ s, w k * f k :=
  Finset.sum_nonneg (fun k hk => mul_nonneg (hw k hk) (hf k hk))

/-- Weighted Markov: threshold times bad weight is at most total. -/
theorem weighted_markov (w f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hf : ∀ k ∈ s, 0 ≤ f k) :
    (∑ k ∈ s.filter (fun k => t < f k), w k) * t
      ≤ ∑ k ∈ s, w k * f k := by
  rw [Finset.sum_mul]
  calc (∑ k ∈ s.filter (fun k => t < f k), w k * t)
      ≤ ∑ k ∈ s.filter (fun k => t < f k), w k * f k :=
        Finset.sum_le_sum (fun k hk => by
          rw [Finset.mem_filter] at hk
          exact mul_le_mul_of_nonneg_left (le_of_lt hk.2) (hw k hk.1))
    _ ≤ ∑ k ∈ s, w k * f k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k hk _ => mul_nonneg (hw k hk) (hf k hk))

/-- Weighted bad mass bound in divided form. -/
theorem weighted_bad_le_div (w f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (ht : 0 < t) (hw : ∀ k ∈ s, 0 ≤ w k) (hf : ∀ k ∈ s, 0 ≤ f k) :
    (∑ k ∈ s.filter (fun k => t < f k), w k)
      ≤ (∑ k ∈ s, w k * f k) / t := by
  rw [le_div_iff₀ ht]
  exact weighted_markov w f t s hw hf

/-- Good weighted sum is at most threshold times good weight. -/
theorem weighted_good_le (w f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ)
    (hw : ∀ k ∈ s, 0 ≤ w k) :
    (∑ k ∈ s.filter (fun k => f k ≤ t), w k * f k)
      ≤ t * ∑ k ∈ s.filter (fun k => f k ≤ t), w k := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k hk => by
    rw [Finset.mem_filter] at hk
    have := mul_le_mul_of_nonneg_left hk.2 (hw k hk.1)
    linarith [this])

/-- Pointwise domination grows the weighted total. -/
theorem weighted_sum_mono (w f g : ℕ → ℚ) (s : Finset ℕ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (h : ∀ k ∈ s, f k ≤ g k) :
    (∑ k ∈ s, w k * f k) ≤ ∑ k ∈ s, w k * g k :=
  Finset.sum_le_sum (fun k hk =>
    mul_le_mul_of_nonneg_left (h k hk) (hw k hk))

/-- Weighted total splits into bad and good parts. -/
theorem weighted_total_split (w f : ℕ → ℚ) (t : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s.filter (fun k => t < f k), w k * f k)
      + (∑ k ∈ s.filter (fun k => ¬ t < f k), w k * f k)
      = ∑ k ∈ s, w k * f k :=
  Finset.sum_filter_add_sum_filter_not s _ _

/-- Constant weights recover a scaled unweighted total. -/
theorem weighted_const (f : ℕ → ℚ) (c : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s, c * f k) = c * ∑ k ∈ s, f k := by
  rw [Finset.mul_sum]

end Collatz.Community.Ledger.FiniteCoreSlackWeighted
