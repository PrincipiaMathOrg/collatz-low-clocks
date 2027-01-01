import Mathlib

/-!
# Sync stopping-time decomposition (conditional formalization)

Abstract finite probability space interface for the both-sync
reduction of n-e8b8473f5b §1: for any horizon `T`,
`P(both) >= E[1{both synced by T} * Vlo(state_T)]`, where `Vlo` is a
lower hitting-probability bound from the state at synchronization.

Here `Ω` is a finite outcome space with weights `w`, `τ : Ω → ℕ` is
the synchronization (stopping) time, `stateτ ω` is the state at time
`τ ω`, `vlo` is the lower-bound function on states, and
`bothHit ω` says both contacts occur.  The strong-Markov input is the
explicit slice hypothesis `hMarkov`: on each event `{τ = t}` with
`t ≤ T`, the expected `vlo (stateτ)` is at most the probability of
`bothHit` on that slice.  No synchronization, Markov property, or
numerical bound is proved here; the theorem is the exact decomposition
of the expectation over the slices `{τ = t}`, `t ≤ T`, plus
monotonicity.  Neither row-314 callback is discharged.
-/

namespace SyncStoppingDecomposition

open Finset

/-- Expected `Vlo(state_τ)` on the event `{τ ≤ T}`, i.e.
`E[1{τ ≤ T} * Vlo(state_τ)]` for the finite weighted space. -/
def expectedIndicatorVlo {Ω S : Type*} [Fintype Ω]
    (w : Ω → ℝ) (τ : Ω → ℕ) (stateτ : Ω → S) (vlo : S → ℝ) (T : ℕ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => τ ω ≤ T), w ω * vlo (stateτ ω)

/-- Probability of the joint ("both") hitting event. -/
def probBoth {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (bothHit : Ω → Bool) : ℝ :=
  ∑ ω, w ω * (if bothHit ω then 1 else 0)

/-- Stopping-time decomposition: under the slice-wise strong-Markov
hypotheses `hMarkov`, the expected lower bound at the synchronization
time, restricted to `{τ ≤ T}`, is at most the true probability that
both contacts occur. -/
theorem expectation_indicator_le_probBoth {Ω S : Type*} [Fintype Ω]
    (w : Ω → ℝ) (τ : Ω → ℕ) (stateτ : Ω → S) (vlo : S → ℝ)
    (bothHit : Ω → Bool) (T : ℕ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hMarkov : ∀ t, t ≤ T →
      (∑ ω ∈ Finset.univ.filter (fun ω => τ ω = t), w ω * vlo (stateτ ω))
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => τ ω = t),
            w ω * (if bothHit ω then 1 else 0)) :
    expectedIndicatorVlo w τ stateτ vlo T ≤ probBoth w bothHit := by
  have hfiber : ∀ g : Ω → ℝ,
      (∑ t ∈ Finset.range (T + 1),
          ∑ ω ∈ Finset.univ.filter (fun ω => τ ω = t), g ω)
        = ∑ ω ∈ Finset.univ.filter (fun ω => τ ω ≤ T), g ω := by
    intro g
    have hmaps : ∀ ω ∈ Finset.univ.filter (fun ω => τ ω ≤ T),
        τ ω ∈ Finset.range (T + 1) := by
      intro ω hω
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_filter.mp hω).2)
    calc (∑ t ∈ Finset.range (T + 1),
            ∑ ω ∈ Finset.univ.filter (fun ω => τ ω = t), g ω)
        = ∑ t ∈ Finset.range (T + 1),
            ∑ ω ∈ (Finset.univ.filter (fun ω => τ ω ≤ T)).filter
              (fun ω => τ ω = t), g ω := by
          apply Finset.sum_congr rfl
          intro t ht
          have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hfilter :
              Finset.univ.filter (fun ω => τ ω = t)
                = (Finset.univ.filter (fun ω => τ ω ≤ T)).filter
                  (fun ω => τ ω = t) := by
            ext ω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
          rw [hfilter]
      _ = ∑ ω ∈ Finset.univ.filter (fun ω => τ ω ≤ T), g ω :=
          Finset.sum_fiberwise_of_maps_to hmaps g
  unfold expectedIndicatorVlo probBoth
  calc (∑ ω ∈ Finset.univ.filter (fun ω => τ ω ≤ T), w ω * vlo (stateτ ω))
      = ∑ t ∈ Finset.range (T + 1),
          ∑ ω ∈ Finset.univ.filter (fun ω => τ ω = t), w ω * vlo (stateτ ω) :=
        (hfiber _).symm
    _ ≤ ∑ t ∈ Finset.range (T + 1),
          ∑ ω ∈ Finset.univ.filter (fun ω => τ ω = t),
            w ω * (if bothHit ω then 1 else 0) :=
        Finset.sum_le_sum fun t ht =>
          hMarkov t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    _ = ∑ ω ∈ Finset.univ.filter (fun ω => τ ω ≤ T),
          w ω * (if bothHit ω then 1 else 0) := hfiber _
    _ ≤ ∑ ω, w ω * (if bothHit ω then 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ =>
          mul_nonneg (hw ω) (by split_ifs <;> norm_num)

/-- Uniform-bound corollary: if `vlo` is everywhere at least `c`, then
`c * P(τ ≤ T) ≤ E[1{τ ≤ T} * Vlo(stateτ)]`, and hence, under the
strong-Markov slices, `c * P(τ ≤ T) ≤ P(both)`. -/
theorem mul_prob_le_expectation_indicator_of_forall_le {Ω S : Type*} [Fintype Ω]
    (w : Ω → ℝ) (τ : Ω → ℕ) (stateτ : Ω → S) (vlo : S → ℝ) (T : ℕ) (c : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hlo : ∀ s, c ≤ vlo s) :
    c * (∑ ω ∈ Finset.univ.filter (fun ω => τ ω ≤ T), w ω)
      ≤ expectedIndicatorVlo w τ stateτ vlo T := by
  unfold expectedIndicatorVlo
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  rw [mul_comm c (w ω)]
  exact mul_le_mul_of_nonneg_left (hlo (stateτ ω)) (hw ω)

end SyncStoppingDecomposition
