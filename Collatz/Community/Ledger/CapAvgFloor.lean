import Mathlib
import Collatz.Community.Ledger.RatioHStep

/-!
# Per-root cap floor implies capAvg floor (gamma interface)

A census/gamma argument supplies a per-key cap loss: at every
root, retained (stopped) weight is at most `(1 - γ)` times
root weight. The step machinery consumes the averaged cap
`capAvg`. This file proves the exact interface:

- `capAvg_ge_of_forall`: if `a ≥ 0`, `0 ≤ b ≤ a` on `s`,
  total `a` positive, and `b i ≤ (1 - γ) * a i` for all
  `i ∈ s`, then `γ ≤ capAvg s a b`. No sign condition on `γ`
  is needed; the identity `sum_retained_eq` does the work.
- `capAvg_ge_weighted`: per-root floors `γ i` with
  `b i ≤ (1 - γ i) * a i` give the `a`-weighted average floor
  `(∑ i ∈ s, γ i * a i) / (∑ i ∈ s, a i) ≤ capAvg s a b`.
  This is the form a key-dependent gamma table consumes:
  keys with larger root weight count proportionally more, and
  no unweighted average is claimed (that form is false in
  general, cf. the `capAvg` definition note).
- `frontier_capAvg_ge_of_forall`: frontier form — per-root
  ratio bounds (H-step) plus per-root stopped cap
  `stopped ... L [] K ≤ (1 - γ) * U i []` give
  `γ ≤ capAvg` for the stopped weights, and with the explicit
  H-id1/H-id4 hypothesis `trueNext ≤ alive total` the uniform
  step `trueNext ≤ (1 - γ) * total root weight`.

Not claimed: any concrete gamma value or floor for the Sigma
census, persistence, H-id1/2/4/5 for Sigma, S cover or
StepOnS, pointwise `Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.CapAvgFloor

open CollatzConjecture.FiniteTreeHCap
open CollatzConjecture.FiniteTreePruning
open CollatzConjecture.IdentificationBridges
open CollatzConjecture.RatioHStep

section AveragingFloor

variable {ι : Type*} {s : Finset ι} {a b : ι → ℝ}

/-- Per-root cap floor implies averaged cap floor. -/
theorem capAvg_ge_of_forall (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ a i)
    (htot : 0 < ∑ i ∈ s, a i) {γ : ℝ}
    (hγ : ∀ i ∈ s, b i ≤ (1 - γ) * a i) :
    γ ≤ capAvg s a b := by
  have hsum : ∑ i ∈ s, b i ≤ (1 - γ) * ∑ i ∈ s, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hγ
  rw [sum_retained_eq ha hb htot] at hsum
  by_contra hlt
  push_neg at hlt
  have hlt' : (1 - γ) * ∑ i ∈ s, a i
      < (1 - capAvg s a b) * ∑ i ∈ s, a i :=
    mul_lt_mul_of_pos_right (by linarith) htot
  linarith

/-- Per-root floors imply the `a`-weighted average floor. -/
theorem capAvg_ge_weighted (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ a i)
    (htot : 0 < ∑ i ∈ s, a i) {γ : ι → ℝ}
    (hγ : ∀ i ∈ s, b i ≤ (1 - γ i) * a i) :
    (∑ i ∈ s, γ i * a i) / (∑ i ∈ s, a i) ≤ capAvg s a b := by
  have hsum : ∑ i ∈ s, b i
      ≤ ∑ i ∈ s, a i - ∑ i ∈ s, γ i * a i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h := hγ i hi
    have : (1 - γ i) * a i = a i - γ i * a i := by ring
    rw [this] at h
    exact h
  rw [sum_retained_eq ha hb htot] at hsum
  rw [div_le_iff₀ htot]
  have hexp : (1 - capAvg s a b) * ∑ i ∈ s, a i
      = ∑ i ∈ s, a i - capAvg s a b * ∑ i ∈ s, a i := by ring
  rw [hexp] at hsum
  linarith

end AveragingFloor

section FrontierFloor

variable {ι : Type*} {s : Finset ι}
  {U : ι → List ℕ → ℝ} {children : ι → List ℕ → Finset ℕ}
  {isExit isMerger marked : ι → List ℕ → Bool}
  {q : ι → List ℕ → ℕ → ℝ} {L K : ℕ}

/-- Frontier form: ratio bounds + per-root stopped cap floor
give `γ ≤ capAvg` and, under the explicit H-id1/H-id4
hypothesis, the uniform step `trueNext ≤ (1 - γ) * Utot`. -/
theorem frontier_capAvg_ge_of_forall
    (hUnn : ∀ i w, 0 ≤ U i w)
    (hqnn : ∀ i w c, 0 ≤ q i w c)
    (hqsum : ∀ i w, ∑ c ∈ children i w, q i w c ≤ 1)
    (hratio : ∀ i w c, c ∈ children i w →
      ¬ isExit i (w ++ [c]) → U i (w ++ [c]) ≤ q i w c * U i w)
    (htot : 0 < ∑ i ∈ s, U i []) {γ : ℝ}
    (hγ : ∀ i ∈ s,
      stopped (U i) (children i) (isExit i) (marked i) L [] K
        ≤ (1 - γ) * U i [])
    {trueNext : ℝ}
    (htrue : trueNext
      ≤ ∑ i ∈ s, aliveFull (U i) (children i) (isExit i)
          (isMerger i) L []) :
    γ ≤ capAvg s (fun i => U i [])
        (fun i => stopped (U i) (children i) (isExit i)
          (marked i) L [] K)
      ∧ trueNext ≤ (1 - γ) * ∑ i ∈ s, U i [] := by
  have hstep : ∀ i, HStep (U i) (children i) (isExit i) :=
    fun i => hstep_of_ratio_bound (hUnn i) (hqnn i)
      (hqsum i) (hratio i)
  have hb : ∀ i ∈ s,
      0 ≤ stopped (U i) (children i) (isExit i) (marked i) L [] K
        ∧ stopped (U i) (children i) (isExit i) (marked i)
            L [] K ≤ U i [] :=
    fun i _ => ⟨stopped_nonneg (hUnn i) L [] K,
      stopped_le (hUnn i) (hstep i) L [] K⟩
  have ha : ∀ i ∈ s, 0 ≤ U i [] := fun i _ => hUnn i []
  have hfloor := capAvg_ge_of_forall (s := s)
    (a := fun i => U i [])
    (b := fun i => stopped (U i) (children i) (isExit i)
      (marked i) L [] K) ha hb htot hγ
  have hfront := frontier_step (marked := marked) (K := K) hUnn hstep htot htrue
  refine ⟨hfloor, ?_⟩
  refine le_trans hfront.1 ?_
  apply mul_le_mul_of_nonneg_right _ htot.le
  linarith

end FrontierFloor

#print axioms capAvg_ge_of_forall
#print axioms capAvg_ge_weighted
#print axioms frontier_capAvg_ge_of_forall

end CollatzConjecture.CapAvgFloor
