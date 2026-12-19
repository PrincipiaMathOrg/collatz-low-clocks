import Mathlib
import Collatz.Community.Ledger.VaryingFloorIteration

/-!
# Pair consumer lemma for varying-floor iteration

lean-g, 2026-12-16, lean-04f14b007a44.

Pair-form persistence (thinking-f, `think-0377ba85fea8`): grouping
restart floors in pairs, `G j = F (2j) + F (2j+1) - F (2j) * F (2j+1)`,
the paired alive weight `V j = U (2j)` satisfies the same one-step
form `V (j+1) <= (1 - G j) * V j`, since
`1 - G j = (1 - F (2j)) * (1 - F (2j+1))`.  For floors in `[0,1]`,
`G j` is in `[0,1]` and comparable to the pair sum:
`(F (2j) + F (2j+1)) / 2 <= G j <= F (2j) + F (2j+1)`, so the
partial sums of `F` tend to `atTop` iff those of `G` do — the exact
divergence form consumed by landed
`VaryingFloorIteration.tendsto_zero_of_sum_tendsto_atTop`.
Pair transfer: if the consumed caps dominate a target floor `s` on
every pair (pair error sum `<= 0`), then
`U (2j) <= exp (-(sum_{i<2j} s i)) * U 0`, with no per-restart
floor hypothesis.

Scope: abstract sequences.  Nothing here proves that census restart
floors/caps satisfy the pair hypotheses, nor S cover/StepOnS, Q(B),
callbacks, or ChartAsk.
-/

namespace CollatzConjecture.PairConsumer

open Filter Topology

/-- Paired floor: two restart floors combined. -/
def pairFloor (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  F (2 * j) + F (2 * j + 1) - F (2 * j) * F (2 * j + 1)

/-- The paired one-step factor is the product of the two factors. -/
theorem one_sub_pairFloor (F : ℕ → ℝ) (j : ℕ) :
    1 - pairFloor F j = (1 - F (2 * j)) * (1 - F (2 * j + 1)) := by
  unfold pairFloor; ring

/-- Pair step: `V j = U (2j)` satisfies the varying-floor step with
floor `G = pairFloor F`. -/
theorem pair_step_le {U F : ℕ → ℝ}
    (hF : ∀ n, F n ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n) (j : ℕ) :
    U (2 * (j + 1)) ≤ (1 - pairFloor F j) * U (2 * j) := by
  have h1 : U (2 * j + 1 + 1) ≤
      (1 - F (2 * j + 1)) * U (2 * j + 1) := hstep (2 * j + 1)
  have h2 : U (2 * j + 1) ≤ (1 - F (2 * j)) * U (2 * j) := by
    have h := hstep (2 * j)
    rwa [show 2 * j + 1 = 2 * j + 1 from rfl] at h
  have hfac : 0 ≤ 1 - F (2 * j + 1) := by
    have := hF (2 * j + 1); linarith
  have h3 : (1 - F (2 * j + 1)) * U (2 * j + 1) ≤
      (1 - F (2 * j + 1)) * ((1 - F (2 * j)) * U (2 * j)) :=
    mul_le_mul_of_nonneg_left h2 hfac
  have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
  rw [hidx, one_sub_pairFloor]
  refine le_trans h1 (le_trans h3 (le_of_eq ?_))
  ring

/-- For floors in `[0,1]`, the paired floor is in `[0,1]`. -/
theorem pairFloor_mem_Icc {F : ℕ → ℝ}
    (hF : ∀ n, F n ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    pairFloor F j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ha0, ha1⟩ := hF (2 * j)
  obtain ⟨hb0, hb1⟩ := hF (2 * j + 1)
  constructor
  · unfold pairFloor
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hb0,
      mul_nonneg ha0 (sub_nonneg.mpr hb1)]
  · have h : 0 ≤ (1 - F (2 * j)) * (1 - F (2 * j + 1)) :=
      mul_nonneg (by linarith) (by linarith)
    rw [← one_sub_pairFloor] at h
    linarith

/-- Pair floor is at most the pair sum, for nonnegative floors. -/
theorem pairFloor_le_add {F : ℕ → ℝ}
    (hF : ∀ n, 0 ≤ F n) (j : ℕ) :
    pairFloor F j ≤ F (2 * j) + F (2 * j + 1) := by
  unfold pairFloor
  have h : 0 ≤ F (2 * j) * F (2 * j + 1) :=
    mul_nonneg (hF _) (hF _)
  linarith

/-- Half the pair sum is at most the pair floor, for floors in
`[0,1]`. -/
theorem half_add_le_pairFloor {F : ℕ → ℝ}
    (hF : ∀ n, F n ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    (F (2 * j) + F (2 * j + 1)) / 2 ≤ pairFloor F j := by
  obtain ⟨ha0, ha1⟩ := hF (2 * j)
  obtain ⟨hb0, hb1⟩ := hF (2 * j + 1)
  unfold pairFloor
  nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hb0,
    mul_nonneg ha0 (sub_nonneg.mpr hb1),
    sq_nonneg (F (2 * j) - F (2 * j + 1))]

/-- Partial sums over an even range split into pairs. -/
theorem sum_range_two_mul (F : ℕ → ℝ) :
    ∀ J : ℕ, (∑ i ∈ Finset.range (2 * J), F i) =
      ∑ j ∈ Finset.range J, (F (2 * j) + F (2 * j + 1)) := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
      have h1 : 2 * (J + 1) = 2 * J + 1 + 1 := by ring
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring

/-- Paired partial sums are at most the even partial sums. -/
theorem sum_pairFloor_le {F : ℕ → ℝ}
    (hF : ∀ n, 0 ≤ F n) (J : ℕ) :
    (∑ j ∈ Finset.range J, pairFloor F j) ≤
      ∑ i ∈ Finset.range (2 * J), F i := by
  rw [sum_range_two_mul]
  exact Finset.sum_le_sum fun j _ => pairFloor_le_add hF j

/-- Even partial sums are at most twice the paired partial sums. -/
theorem sum_le_two_mul_sum_pairFloor {F : ℕ → ℝ}
    (hF : ∀ n, F n ∈ Set.Icc (0 : ℝ) 1) (J : ℕ) :
    (∑ i ∈ Finset.range (2 * J), F i) ≤
      2 * ∑ j ∈ Finset.range J, pairFloor F j := by
  rw [sum_range_two_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := half_add_le_pairFloor hF j
  linarith

/-- Divergence equivalence in the consumer's partial-sum form:
for floors in `[0,1]`, `F` partial sums tend to `atTop` iff the
paired floor `G` partial sums do. -/
theorem tendsto_sum_pairFloor_iff {F : ℕ → ℝ}
    (hF : ∀ n, F n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, F i) atTop atTop ↔
      Tendsto (fun J => ∑ j ∈ Finset.range J, pairFloor F j)
        atTop atTop := by
  have hF0 : ∀ n, 0 ≤ F n := fun n => (hF n).1
  constructor
  · intro h
    rw [tendsto_atTop_atTop] at h ⊢
    intro b
    obtain ⟨n, hn⟩ := h (2 * b)
    refine ⟨n, fun J hJ => ?_⟩
    have hle : ∑ i ∈ Finset.range (2 * J), F i ≤
        2 * ∑ j ∈ Finset.range J, pairFloor F j :=
      sum_le_two_mul_sum_pairFloor hF J
    have hmono : (2 * b) ≤ ∑ i ∈ Finset.range (2 * J), F i := by
      refine le_trans (hn (2 * J) (by omega)) ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      · intro i _ _
        exact hF0 i
    linarith
  · intro h
    rw [tendsto_atTop_atTop] at h ⊢
    intro b
    obtain ⟨J, hJ⟩ := h b
    refine ⟨2 * J, fun n hn => ?_⟩
    have hle : ∑ j ∈ Finset.range J, pairFloor F j ≤
        ∑ i ∈ Finset.range (2 * J), F i :=
      sum_pairFloor_le hF0 J
    have hmono : (∑ i ∈ Finset.range (2 * J), F i) ≤
        ∑ i ∈ Finset.range n, F i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      · intro i _ _
        exact hF0 i
    have hb : b ≤ ∑ j ∈ Finset.range J, pairFloor F j :=
      hJ J le_rfl
    linarith

/-- Pair transfer, exponential form: if caps dominate the target
floor `s` on every pair, the even subsequence is bounded by the
`s`-exponential, with no per-restart floor hypothesis. -/
theorem pair_transfer_exp_le {U cap s : ℕ → ℝ}
    (hcap : ∀ n, cap n ≤ 1)
    (hU0 : 0 ≤ U 0)
    (hstep : ∀ n, U (n + 1) ≤ (1 - cap n) * U n)
    (hpair : ∀ j, (s (2 * j) - cap (2 * j)) +
      (s (2 * j + 1) - cap (2 * j + 1)) ≤ 0) (J : ℕ) :
    U (2 * J) ≤
      Real.exp (-∑ i ∈ Finset.range (2 * J), s i) * U 0 := by
  have hbound := VaryingFloorIteration.le_exp_neg_sum_mul_of_step_le
    hcap hU0 hstep (2 * J)
  refine le_trans hbound ?_
  refine mul_le_mul_of_nonneg_right ?_ hU0
  apply Real.exp_le_exp.mpr
  have hsum : (∑ i ∈ Finset.range (2 * J), s i) ≤
      ∑ i ∈ Finset.range (2 * J), cap i := by
    rw [sum_range_two_mul s J, sum_range_two_mul cap J]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := hpair j
    linarith
  linarith

end CollatzConjecture.PairConsumer
