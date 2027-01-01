import Mathlib.Tactic

/-!
# Marginals do not imply a signed budget

Abstract countermodel for part `lean-13c99f240db0`.

Two finite signed families on `Fin 4` have identical marginal
weight and phase data (each is a permutation of the other,
separately for weights and for phases), yet their signed budgets
`∑ i, phase i * weight i` are `2 * N` and `0`.  Hence marginal
multisets of weights/spikes/phases alone do not determine a
normalised signed budget; a joint signed hypothesis is necessary.

Weights: `(2N, N, N, 0)` in both families.
Phases A: `(1, 1, -1, -1)`, budget `2N + N - N - 0 = 2N`.
Phases B: `(-1, 1, 1, -1)`, budget `-2N + N + N - 0 = 0`.

Abstract countermodel only: it instantiates no Collatz spike
family and discharges neither `noDivergentOrbit` nor
`noNontrivialCycle`.
-/

namespace CollatzConjecture.MarginalsSignedBudgetCountermodel

open Finset

/-- Common marginal weights. -/
def weight (N : ℕ) : Fin 4 → ℚ := ![2 * N, N, N, 0]

/-- Phase family A: aligned with the large weights. -/
def phaseA : Fin 4 → ℚ := ![1, 1, -1, -1]

/-- Phase family B: anti-aligned with the largest weight. -/
def phaseB : Fin 4 → ℚ := ![-1, 1, 1, -1]

/-- Signed budget of a phase/weight family. -/
def budget (phase : Fin 4 → ℚ) (N : ℕ) : ℚ :=
  ∑ i, phase i * weight N i

theorem budgetA (N : ℕ) : budget phaseA N = 2 * N := by
  unfold budget phaseA weight
  simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

theorem budgetB (N : ℕ) : budget phaseB N = 0 := by
  unfold budget phaseB weight
  simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  ring

/-- The phase marginals agree: `phaseB` is a permutation of
`phaseA` (swap the first and third coordinates). -/
theorem phase_marginals_agree :
    ∃ σ : Equiv.Perm (Fin 4), phaseB = phaseA ∘ σ := by
  refine ⟨Equiv.swap 0 2, ?_⟩
  funext i
  fin_cases i <;> simp [phaseA, phaseB, Equiv.swap_apply_def]

/-- Main countermodel: identical weight marginals (same weight
function) and identical phase marginals (permutation), but signed
budgets `2 * N` versus `0`, with `N` arbitrary. -/
theorem marginals_not_signed_budget (N : ℕ) :
    (∃ σ : Equiv.Perm (Fin 4), phaseB = phaseA ∘ σ) ∧
    budget phaseA N = 2 * N ∧
    budget phaseB N = 0 :=
  ⟨phase_marginals_agree, budgetA N, budgetB N⟩

end CollatzConjecture.MarginalsSignedBudgetCountermodel
