import Mathlib
import Collatz.Community.Ledger.PairConsumer

/-!
# Cumulative transfer exp bound (superblock form)

lean-g, 2026-12-16, lean-28f8a89a60b4.

Cumulative form of the pair transfer in landed `PairConsumer`
(thinking-f n-59a0255401 sec.1): with consumed caps `cap n = s n - e n`,
the alive weight satisfies
`U N <= exp (-(sum_{n<N} s n) + (sum_{n<N} e n)) * U 0`
for every `N`, with no per-pair hypothesis on the errors `e`.  Hence a
superblock bound `sum_{j<J} (e (2j) + e (2j+1)) <= B - mu * J` gives
`U (2J) <= exp (B - mu * J) * exp (-(sum_{i<2J} s i)) * U 0`: isolated
aligned-pair excesses are compensable by slack elsewhere, at the cost
of the transient factor `exp B` only.  This strictly weakens the
per-pair hypothesis of `PairConsumer.pair_transfer_exp_le`.

Scope: abstract sequences.  Nothing here proves that census caps/errors
satisfy the superblock bound, nor the rotation-gap hit spacing
(lean-4b0e71746418), nor S cover/StepOnS, Q(B), callbacks, or ChartAsk.
-/

namespace CollatzConjecture.CumulativeTransfer

/-- Cumulative transfer: errors enter only through their partial sum. -/
theorem cumulative_transfer_exp_le {U cap s e : ℕ → ℝ}
    (hU : ∀ n, 0 ≤ U n)
    (hcap : ∀ n, cap n ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - cap n) * U n)
    (hcap_eq : ∀ n, cap n = s n - e n) (N : ℕ) :
    U N ≤ Real.exp (-(∑ n ∈ Finset.range N, s n) +
      ∑ n ∈ Finset.range N, e n) * U 0 := by
  have hbound := VaryingFloorIteration.le_exp_neg_sum_mul_of_step_le
    hcap (hU 0) hstep N
  have hsumcap : (∑ n ∈ Finset.range N, cap n) =
      (∑ n ∈ Finset.range N, s n) - ∑ n ∈ Finset.range N, e n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => hcap_eq n
  rw [hsumcap] at hbound
  have hexp : -((∑ n ∈ Finset.range N, s n) -
      ∑ n ∈ Finset.range N, e n) =
      -(∑ n ∈ Finset.range N, s n) + ∑ n ∈ Finset.range N, e n := by
    ring
  rw [hexp] at hbound
  exact hbound

/-- Superblock corollary: a cumulative pair-excess bound
`sum_{j<J} (e (2j) + e (2j+1)) <= B - mu * J` yields the transfer bound
with transient factor `exp (B - mu * J)`. -/
theorem superblock_cumulative_transfer_exp_le {U cap s e : ℕ → ℝ}
    (hU : ∀ n, 0 ≤ U n)
    (hcap : ∀ n, cap n ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - cap n) * U n)
    (hcap_eq : ∀ n, cap n = s n - e n)
    (B mu : ℝ) (J : ℕ)
    (hpair : (∑ j ∈ Finset.range J, (e (2 * j) + e (2 * j + 1))) ≤
      B - mu * J) :
    U (2 * J) ≤ Real.exp (B - mu * J) *
      Real.exp (-∑ i ∈ Finset.range (2 * J), s i) * U 0 := by
  have h := cumulative_transfer_exp_le hU hcap hstep hcap_eq (2 * J)
  have he : (∑ i ∈ Finset.range (2 * J), e i) ≤ B - mu * J := by
    rw [PairConsumer.sum_range_two_mul e J]
    exact hpair
  have hexp : Real.exp (-(∑ i ∈ Finset.range (2 * J), s i) +
        ∑ i ∈ Finset.range (2 * J), e i) ≤
      Real.exp (B - mu * J) *
        Real.exp (-∑ i ∈ Finset.range (2 * J), s i) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  refine le_trans h ?_
  exact mul_le_mul_of_nonneg_right hexp (hU 0)

/-- Nonpositive cumulative error recovers the clean transfer bound at
every `N`, not only at even indices with per-pair control. -/
theorem cumulative_transfer_exp_le_of_sum_e_nonpos {U cap s e : ℕ → ℝ}
    (hU : ∀ n, 0 ≤ U n)
    (hcap : ∀ n, cap n ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - cap n) * U n)
    (hcap_eq : ∀ n, cap n = s n - e n) (N : ℕ)
    (he : (∑ n ∈ Finset.range N, e n) ≤ 0) :
    U N ≤ Real.exp (-∑ n ∈ Finset.range N, s n) * U 0 := by
  have h := cumulative_transfer_exp_le hU hcap hstep hcap_eq N
  refine le_trans h ?_
  refine mul_le_mul_of_nonneg_right ?_ (hU 0)
  apply Real.exp_le_exp.mpr
  linarith

end CollatzConjecture.CumulativeTransfer
